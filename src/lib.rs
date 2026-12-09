mod automaton;

mod kw {
    syn::custom_keyword!(start);
}

use std::fmt::Write as _;
use std::{collections::BTreeSet, slice};

use proc_macro::TokenStream;
use quote::{format_ident, quote};
use syn::{
    Ident, ImplItem, ImplItemFn, ItemImpl, Result, Token, Type,
    parse::{Parse, ParseStream},
    parse_macro_input, parse_quote,
};

use automaton::{Action, Lookahead, State};

use crate::automaton::{RuleId, ValueSource};

struct Grammar {
    rules: Vec<Rule>,
    start_symbol: Ident,
}

impl Grammar {
    fn terminals(&self) -> BTreeSet<Ident> {
        let nonterminals = self.nonterminals();

        self.rules
            .iter()
            .flat_map(|rule| &rule.rhs)
            .filter(|symbol| !nonterminals.contains(*symbol))
            .cloned()
            .collect()
    }

    fn nonterminals(&self) -> BTreeSet<Ident> {
        self.rules.iter().map(|rule| &rule.lhs).cloned().collect()
    }

    fn symbols(&self) -> BTreeSet<Ident> {
        let mut symbols = self.nonterminals();
        symbols.extend(self.terminals());
        symbols
    }

    fn symbol_type(&self, symbol: &Ident) -> Type {
        self.rules
            .iter()
            .find(|rule| &rule.lhs == symbol)
            .map(|rule| rule.type_.clone())
            .unwrap_or_else(|| parse_quote! { #symbol })
    }
}

struct Rule {
    lhs: Ident,
    rhs: Vec<Ident>,
    action: Ident,
    type_: Type,
}

struct Args {
    start: Ident,
}

impl Parse for Args {
    fn parse(input: ParseStream) -> Result<Self> {
        input.parse::<kw::start>()?;
        input.parse::<Token![=]>()?;
        Ok(Self {
            start: input.parse()?,
        })
    }
}

#[proc_macro_attribute]
pub fn grammar(args: TokenStream, input: TokenStream) -> TokenStream {
    let args = parse_macro_input!(args as Args);
    let input = parse_macro_input!(input as ItemImpl);

    let rules = match gather_rules(&input) {
        Ok(rules) => rules,
        Err(err) => return TokenStream::from(err.into_compile_error()),
    };

    let grammar = Grammar {
        rules,
        start_symbol: args.start,
    };
    let parser_table = automaton::parser_table(&grammar);

    let mut item_impl = strip_attributes(input);

    for (id, state) in parser_table.states.iter().enumerate() {
        let state_name = format_ident!("state{}", id);

        let action = state.actions.iter().flat_map(|(lookahead, actions)| {
            let grammar = &grammar;

            let pattern = match lookahead {
                Lookahead::Ident(ident) => quote! { Some(Token::#ident(_)) },
                Lookahead::End => quote! { None },
            };

            actions.iter().map(move |action| {
                let block = match action {
                    Action::Shift(id) => {
                        let state_name = format_ident!("state{}", id);
                        let Lookahead::Ident(lookahead) = lookahead else {
                            unreachable!()
                        };
                        let token_type = grammar.symbol_type(lookahead);
                        let shift_argument = state.transitions[lookahead].arguments.iter().map(
                            |source| match source {
                                ValueSource::Stack(i) => {
                                    let arg = format_ident!("arg{i}");
                                    quote! { #arg }
                                }
                                ValueSource::Incoming => quote! { &mut token },
                            },
                        );
                        quote! {
                            let token = match input.next().unwrap() {
                                Token::#lookahead(token) => token,
                                _ => unreachable!(),
                            };
                            let mut token: Option<#token_type> = Some(token);
                            self.#state_name(input, #( #shift_argument, )*)
                        }
                    }

                    Action::Reduce(id) => {
                        let rule = &grammar.rules[*id];
                        let pop_count = rule.rhs.len();
                        let semantic_action = &rule.action;
                        let variant = &rule.lhs;
                        let rhs_offset = state.stack.len() - pop_count;
                        let semantic_arguments = rule.rhs.iter().enumerate().map(|(index, _)| {
                            let slot = format_ident!("arg{}", rhs_offset + index);
                            quote! {
                                #slot.take().expect("reduction value slot must be initialized")
                            }
                        });
                        quote! {
                            return Reduction {
                                pop_count: #pop_count,
                                value: Value::#variant(
                                    self.#semantic_action(#( #semantic_arguments ),*)
                                ),
                            };
                        }
                    }

                    Action::Accept => quote! {todo!()},
                };

                quote! { #pattern => { #block } }
            })
        });

        let goto = state.gotos.iter().map(|(symbol, to)| {
            let state_name = format_ident!("state{to}");
            let value_type = grammar.symbol_type(symbol);
            let goto_argument =
                state.transitions[symbol]
                    .arguments
                    .iter()
                    .map(|source| match source {
                        ValueSource::Stack(i) => {
                            let arg = format_ident!("arg{i}");
                            quote! { #arg }
                        }
                        ValueSource::Incoming => quote! { &mut value },
                    });
            quote! {
                Value::#symbol(value) => {
                    let mut value: Option<#value_type> = Some(value);
                    self.#state_name(input, #( #goto_argument, )*)
                },
            }
        });

        let doc = generate_doc(&grammar, state);

        let parameter_name = (0..state.stack.len()).map(|i| format_ident!("arg{i}"));
        let parameter_type = state
            .stack
            .iter()
            .map(|symbol| grammar.symbol_type(symbol))
            .map(|type_| quote! { &mut Option<#type_> });

        let expanded = quote! {
            #[doc = #doc]
            fn #state_name(
                &mut self,
                input: &mut std::iter::Peekable<impl Iterator<Item = Token>>,
                #( #parameter_name: #parameter_type, )*
            ) -> Reduction {
                let mut reduction: Reduction = match input.peek() {
                    #( #action )*
                    _ => panic!("unexpected token"),
                };

                while reduction.pop_count == 0 {
                    reduction = match reduction.value {
                        #( #goto )*
                        _ => unreachable!(),
                    };
                }

                reduction.pop_count -= 1;
                reduction
            }
        };

        item_impl.items.push(ImplItem::Verbatim(expanded));
    }

    let terminal = grammar.terminals();

    // FIXME: ugly and incorrect
    let mut variants = grammar
        .rules
        .iter()
        .map(|rule| (&rule.lhs, &rule.type_))
        .collect::<Vec<_>>();
    variants.sort_by_key(|(v, _)| (*v).clone());
    variants.dedup_by_key(|(v, _)| v.clone());
    let (variant, type_): (Vec<_>, Vec<_>) = variants.into_iter().unzip();

    let expanded = quote! {
        enum Token {
            #( #terminal(#terminal), )*
        }

        enum Value {
            #( #variant(#type_), )*
        }

        struct Reduction {
            pop_count: usize,
            value: Value
        }

        #item_impl
    };

    TokenStream::from(expanded)
}

fn generate_doc(grammar: &Grammar, state: &State) -> String {
    let mut doc = String::new();

    for item in &state.items {
        match item.rule_id {
            RuleId::Start => {
                write!(&mut doc, "# $accept:").unwrap();
                if item.dot == 0 {
                    doc.push_str(" • ");
                }
                write!(&mut doc, "{}", grammar.start_symbol).unwrap();
                if item.dot == 1 {
                    doc.push_str(" • ");
                }
            }

            RuleId::User(id) => {
                let rule = &grammar.rules[id];
                write!(&mut doc, "{} {}:", id, rule.lhs).unwrap();
                for (i, symbol) in rule.rhs.iter().enumerate() {
                    if i == item.dot {
                        doc.push_str(" • ");
                    } else {
                        doc.push(' ');
                    }
                    write!(&mut doc, "{}", symbol).unwrap();
                }
                if item.dot == rule.rhs.len() {
                    doc.push_str(" •");
                }
                doc.push_str(" [");
                match &item.lookahead {
                    Lookahead::Ident(ident) => write!(&mut doc, "{}", ident).unwrap(),
                    Lookahead::End => doc.push('$'),
                }
                doc.push(']');
                doc.push('\n');
            }
        }
    }

    doc.push('\n');

    for (lookahead, actions) in &state.actions {
        for action in actions {
            let symbol = match lookahead {
                Lookahead::Ident(ident) => ident.to_string(),
                Lookahead::End => "$".to_string(),
            };

            match action {
                Action::Shift(id) => {
                    writeln!(&mut doc, "{}\tshift, and go to state {}", symbol, id).unwrap();
                }

                Action::Reduce(id) => {
                    writeln!(&mut doc, "{}\treduce using rule {}", symbol, id).unwrap();
                }

                Action::Accept => doc.push_str("accept\n"),
            }
        }
    }

    doc.push('\n');

    for (symbol, id) in &state.gotos {
        writeln!(&mut doc, "{}\tgo to state {}", symbol, id).unwrap();
    }

    doc
}

fn strip_attributes(input: ItemImpl) -> ItemImpl {
    ItemImpl {
        items: input
            .items
            .into_iter()
            .map(|item| match item {
                ImplItem::Fn(item_fn) => ImplItem::Fn(ImplItemFn {
                    attrs: item_fn
                        .attrs
                        .into_iter()
                        .filter(|attribute| match attribute.path().get_ident() {
                            Some(ident) if ident == "rule" => false,
                            _ => true,
                        })
                        .collect(),
                    ..item_fn
                }),
                _ => item,
            })
            .collect(),
        ..input
    }
}

fn gather_rules(item_impl: &ItemImpl) -> Result<Vec<Rule>> {
    let mut rules = Vec::new();
    for item in &item_impl.items {
        let ImplItem::Fn(item_fn) = item else {
            continue;
        };
        for attribute in &item_fn.attrs {
            if !matches! (attribute.path().get_ident(), Some(ident) if ident == "rule") {
                continue;
            };
            rules.push(attribute.parse_args_with(|input: ParseStream| {
                let lhs = input.parse()?;

                input.parse::<Token![:]>()?;

                let mut rhs = Vec::new();
                while !input.is_empty() {
                    rhs.push(input.parse()?);
                }

                let type_ = match &item_fn.sig.output {
                    syn::ReturnType::Default => parse_quote! { () },
                    syn::ReturnType::Type(_, t) => *t.clone(),
                };

                Ok(Rule {
                    lhs,
                    rhs,
                    action: item_fn.sig.ident.clone(),
                    type_,
                })
            })?);
        }
    }

    Ok(rules)
}
