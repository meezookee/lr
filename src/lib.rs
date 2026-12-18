mod automaton;

mod kw {
    syn::custom_keyword!(start);
}

use std::collections::BTreeSet;

use proc_macro::TokenStream;
use proc_macro2::Span;
use quote::{format_ident, quote, quote_spanned};
use syn::{
    Ident, ImplItem, ImplItemFn, ItemImpl, Result, Token, Type,
    parse::{Parse, ParseStream},
    parse_macro_input, parse_quote,
};

use automaton::{Action, Conflict, Lookahead, RuleId, State, ValueSource};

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
    let parser_table = match automaton::parser_table(&grammar) {
        Ok(parser_table) => parser_table,
        Err(conflicts) => {
            return TokenStream::from(report_errors(&grammar, &conflicts));
        }
    };

    let item_fn = parser_table
        .states
        .iter()
        .enumerate()
        .map(|(id, state)| state_fn(&grammar, id, state));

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

    let parser_type = input.self_ty.clone();
    let accept_type = &grammar
        .rules
        .iter()
        .find(|rule| rule.lhs == grammar.start_symbol)
        .unwrap()
        .type_;

    let item_impl = strip_attributes(input);

    let expanded = quote! {
        #item_impl

        enum Token {
            #( #terminal(#terminal), )*
        }

        enum Value {
            __accept(#accept_type),
            #( #variant(#type_), )*
        }

        #[derive(Debug, PartialEq)]
        struct Error;

        impl #parser_type {
            fn parse(&mut self, input: impl Iterator<Item=Token>) -> Result<#accept_type, Error> {
                let mut input = input.peekable();
                let (pop_count, value) = self.state0(&mut input)?;
                assert_eq!(pop_count, 0);
                let Value::__accept(value) = value else {
                    panic!("unexpected internal value");
                };
                Ok(value)
            }

            #( #item_fn )*
        }
    };

    TokenStream::from(expanded)
}

fn report_errors(grammar: &Grammar, conflicts: &[Conflict]) -> proc_macro2::TokenStream {
    conflicts
        .into_iter()
        .flat_map(|conflict| {
            (conflict
                .rule_ids
                .iter()
                .copied()
                .map(|rule_id| match rule_id {
                    RuleId::Start => quote_spanned! {Span::call_site() => compile_error!("conflict detected on this rule");},
                    RuleId::User(rule_id) => quote_spanned! {grammar.rules[rule_id].lhs.span() => compile_error!("conflict detected on this rule");},
                })).chain([
            match &conflict.lookahead {
                Lookahead::Ident(ident) => {
                    quote_spanned! {ident.span() => compile_error!("conflict detected");}
                }
                Lookahead::End => {
                    quote_spanned! {Span::call_site() => compile_error!("conflict detected");}
                }
            }])
        })
        .collect()
}

fn state_fn(grammar: &Grammar, id: usize, state: &State) -> proc_macro2::TokenStream {
    let action = state.actions.iter().flat_map(|(lookahead, action)| {
        match action {
            Action::Shift(id) => {
                let state_name = format_ident!("state{}", id);
                let Lookahead::Ident(lookahead) = lookahead else {
                    unreachable!()
                };
                let shift_argument =
                    state.transitions[lookahead]
                        .arguments
                        .iter()
                        .map(|source| match source {
                            ValueSource::Stack(i) => {
                                let arg = format_ident!("arg{i}");
                                quote! { #arg }
                            }
                            ValueSource::Incoming => quote! { &mut token },
                        });

                quote! {
                    Some(Token::#lookahead(_)) => {
                        let Some(Token::#lookahead(token)) = input.next() else {
                            // Safety: it's already peeked
                            unsafe { std::hint::unreachable_unchecked() }
                        };
                        let mut token = Some(token);
                        self.#state_name(input, #( #shift_argument, )*)?
                    }
                }
            }

            Action::Reduce(id) => {
                let pattern = match lookahead {
                    Lookahead::Ident(ident) => quote! { Some(Token::#ident(_)) },
                    Lookahead::End => quote! { None },
                };
                let rule = &grammar.rules[*id];
                let pop_count = rule.rhs.len();
                let semantic_action = &rule.action;
                let variant = &rule.lhs;
                let rhs_offset = state.stack.len() - rule.rhs.len();
                let semantic_arguments = rule.rhs.iter().enumerate().map(|(index, _)| {
                    let slot = format_ident!("arg{}", rhs_offset + index);
                    quote! {
                        #slot.take().expect("reduction value slot must be initialized")
                    }
                });

                quote! {
                    #pattern => (
                        #pop_count,
                        Value::#variant(
                            self.#semantic_action(#( #semantic_arguments ),*)
                        ),
                    ),
                }
            }

            Action::Accept => {
                let pattern = match lookahead {
                    Lookahead::Ident(ident) => quote! { Some(Token::#ident(_)) },
                    Lookahead::End => quote! { None },
                };

                quote! { #pattern => return Ok((1, Value::__accept(arg0.take().unwrap()))), }
            }
        }
    });

    let goto = state.gotos.iter().map(|(symbol, to)| {
        let state_name = format_ident!("state{to}");
        let goto_argument = state.transitions[symbol]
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
                let mut value = Some(value);
                self.#state_name(input, #( #goto_argument, )*)?
            },
        }
    });

    let state_name = format_ident!("state{}", id);
    let parameter_name = (0..state.stack.len()).map(|i| format_ident!("arg{i}"));
    let parameter_type = state
        .stack
        .iter()
        .map(|symbol| grammar.symbol_type(symbol))
        .map(|type_| quote! { &mut Option<#type_> });

    quote! {
        fn #state_name(
            &mut self,
            input: &mut std::iter::Peekable<impl Iterator<Item=Token>>,
            #( #parameter_name: #parameter_type, )*
        ) -> Result<(usize, Value), Error> {
            #[deny(unreachable_patterns)]
            let mut reduction: (usize, Value) = match input.peek() {
                #( #action )*
                _ => return Err(Error),
            };

            #[allow(unreachable_code)]
            while reduction.0 == 0 {
                reduction = match reduction.1 {
                    #( #goto )*
                    _ => unreachable!(),
                };
            }

            reduction.0 -= 1;
            Ok(reduction)
        }
    }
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
