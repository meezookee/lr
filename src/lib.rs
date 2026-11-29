use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::slice;

use proc_macro::TokenStream;
use quote::{format_ident, quote};
use syn::{
    Ident, ImplItem, ImplItemFn, ItemImpl, Result, Token,
    parse::{Parse, ParseStream},
    parse_macro_input,
};
use syn::{Type, parse_quote};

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

    fn rhs(&self, rule_id: RuleId) -> &[Ident] {
        match rule_id {
            RuleId::Start => slice::from_ref(&self.start_symbol),
            RuleId::User(index) => &self.rules[index].rhs,
        }
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Item {
    rule_id: RuleId,
    dot: usize,
    lookahead: Lookahead,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum RuleId {
    Start,
    User(usize),
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Lookahead {
    Ident(Ident),
    End,
}

struct FirstSet {
    terminals: BTreeSet<Ident>,
    is_nullable: bool,
}

fn compute_first_sets(grammar: &Grammar) -> BTreeMap<Ident, FirstSet> {
    let mut first_sets = BTreeMap::new();

    for ident in grammar.terminals() {
        first_sets.insert(
            ident.clone(),
            FirstSet {
                terminals: BTreeSet::from_iter([ident]),
                is_nullable: false,
            },
        );
    }

    for ident in grammar.nonterminals() {
        first_sets.insert(
            ident,
            FirstSet {
                terminals: BTreeSet::new(),
                is_nullable: false,
            },
        );
    }

    loop {
        let mut changed = false;

        for rule in &grammar.rules {
            let mut additions = Vec::new();
            let mut all_nullable = true;

            for symbol in &rule.rhs {
                let symbol_first = first_sets.get(symbol).unwrap();
                additions.extend(symbol_first.terminals.iter().cloned());
                if !symbol_first.is_nullable {
                    all_nullable = false;
                    break;
                }
            }

            let lhs_first = first_sets.get_mut(&rule.lhs).unwrap();
            let old_len = lhs_first.terminals.len();
            let was_nullable = lhs_first.is_nullable;

            lhs_first.terminals.extend(additions);
            if all_nullable {
                lhs_first.is_nullable = true;
            }

            changed |= old_len < lhs_first.terminals.len() || (all_nullable && !was_nullable);
        }

        if !changed {
            break;
        }
    }

    first_sets
}

fn first_of_sequence(
    first_sets: &BTreeMap<Ident, FirstSet>,
    symbols: &[Ident],
    lookahead: Lookahead,
) -> BTreeSet<Lookahead> {
    let mut result = BTreeSet::new();

    let mut all_nullable = true;

    for symbol in symbols {
        let symbol_first = first_sets.get(symbol).unwrap();
        result.extend(symbol_first.terminals.iter().cloned().map(Lookahead::Ident));
        if !symbol_first.is_nullable {
            all_nullable = false;
            break;
        }
    }

    if all_nullable {
        result.insert(lookahead);
    }

    result
}

fn closure(
    grammar: &Grammar,
    first_sets: &BTreeMap<Ident, FirstSet>,
    item_set: &mut BTreeSet<Item>,
) {
    loop {
        let mut changed = false;
        let mut additions = BTreeSet::new();

        for item in item_set.iter() {
            let rhs = grammar.rhs(item.rule_id);
            let Some(lhs) = rhs.get(item.dot) else {
                continue;
            };

            for (rule_id, rule) in grammar.rules.iter().enumerate() {
                if &rule.lhs != lhs {
                    continue;
                }

                for lookahead in
                    first_of_sequence(first_sets, &rhs[item.dot + 1..], item.lookahead.clone())
                {
                    additions.insert(Item {
                        rule_id: RuleId::User(rule_id),
                        dot: 0,
                        lookahead,
                    });
                }
            }
        }

        let old_len = item_set.len();
        item_set.extend(additions);
        changed |= old_len != item_set.len();

        if !changed {
            break;
        }
    }
}

fn goto(
    grammar: &Grammar,
    first_sets: &BTreeMap<Ident, FirstSet>,
    from: &BTreeSet<Item>,
    symbol: &Ident,
) -> BTreeSet<Item> {
    let mut result = BTreeSet::new();

    for item in from {
        if grammar.rhs(item.rule_id).get(item.dot) != Some(symbol) {
            continue;
        }
        result.insert(Item {
            rule_id: item.rule_id,
            dot: item.dot + 1,
            lookahead: item.lookahead.clone(),
        });
    }

    closure(grammar, first_sets, &mut result);
    result
}

fn items(
    grammar: &Grammar,
    first_sets: &BTreeMap<Ident, FirstSet>,
) -> (
    BTreeMap<BTreeSet<Item>, usize>,
    BTreeMap<usize, BTreeMap<Ident, usize>>,
) {
    let mut initial = BTreeSet::from_iter([Item {
        rule_id: RuleId::Start,
        dot: 0,
        lookahead: Lookahead::End,
    }]);
    closure(grammar, first_sets, &mut initial);
    let mut closures = BTreeMap::from_iter([(initial, 0)]);

    let mut gotos = BTreeMap::<_, BTreeMap<_, _>>::new();
    let mut id = 1;

    loop {
        let mut additions = BTreeMap::new();

        for (from, from_id) in &closures {
            for symbol in grammar.symbols() {
                let to = goto(grammar, first_sets, from, &symbol);
                if to.is_empty() {
                    continue;
                }

                let to_id = match closures.get(&to).or_else(|| additions.get(&to)) {
                    Some(&known_id) => known_id,
                    None => {
                        let new_id = id;
                        id += 1;
                        additions.insert(to, new_id);
                        new_id
                    }
                };

                gotos.entry(*from_id).or_default().insert(symbol, to_id);
            }
        }

        let old_len = closures.len();
        closures.append(&mut additions);
        let changed = old_len < closures.len();

        if !changed {
            break;
        }
    }

    (closures, gotos)
}

mod kw {
    syn::custom_keyword!(start);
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

struct Rule {
    lhs: Ident,
    rhs: Vec<Ident>,
    action: Ident,
    type_: Type,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
enum Action {
    Shift(usize),
    Reduce(usize),
    Accept,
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
    let first_sets = compute_first_sets(&grammar);
    let (item_sets, gotos) = items(&grammar, &first_sets);
    let actions = action_table(&grammar, &item_sets, &gotos);

    let mut item_impl = strip_attributes(input);

    let parser_name = &item_impl.self_ty;

    for (id, state) in actions.iter().enumerate() {
        let state_name = format_ident!("state{}", id);

        let action = state.iter().flat_map(|(lookahead, actions)| {
            let grammar = &grammar;
            let pat = match lookahead {
                Lookahead::Ident(ident) => quote! { Some(Token::#ident(token)) },
                Lookahead::End => quote! { None },
            };

            actions.iter().map(move |action| {
                let block = match action {
                    Action::Shift(id) => {
                        let state_name = format_ident!("state{}", id);
                        quote! {
                            input.next();
                            #parser_name::#state_name(input)
                        }
                    }

                    Action::Reduce(id) => {
                        let rule = &grammar.rules[*id];
                        let pop_count = rule.rhs.len();
                        let semantic_action = &rule.action;
                        let variant = &rule.lhs;
                        quote! {
                            return Reduction {
                                pop_count: #pop_count,
                                value: Value::#variant(#parser_name::#semantic_action()),
                            };
                        }
                    }

                    Action::Accept => quote! {todo!()},
                };

                quote! { #pat => { #block } }
            })
        });

        let goto = match gotos.get(&id) {
            Some(goto) => goto
                .iter()
                .map(|(symbol, to)| {
                    let state_name = format_ident!("state{to}");
                    quote! {
                        Value::#symbol(value) => #parser_name::#state_name(input),
                    }
                })
                .collect(),
            None => Vec::new(),
        };

        let doc = generate_doc(state);

        let expanded = quote! {
            #[doc = #doc]
            fn #state_name(
                input: &mut std::iter::Peekable<impl Iterator<Item = Token>>,
            ) -> Reduction {
                let token = input.peek();
                let reduction = match token {
                    #( #action )*
                };

                // Goto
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

    // FIXME: ugly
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

fn generate_doc(state: &BTreeMap<Lookahead, BTreeSet<Action>>) -> String {
    let mut doc = String::new();

    for (lookahead, actions) in state {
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

    doc
}

fn action_table(
    grammar: &Grammar,
    item_sets: &BTreeMap<BTreeSet<Item>, usize>,
    goto: &BTreeMap<usize, BTreeMap<Ident, usize>>,
) -> Vec<BTreeMap<Lookahead, BTreeSet<Action>>> {
    let mut actions = Vec::from_fn(item_sets.len(), |_| BTreeMap::<_, BTreeSet<_>>::new());

    for (item_set, &state_id) in item_sets {
        for item in item_set {
            let symbol = grammar.rhs(item.rule_id).get(item.dot);

            match symbol {
                Some(symbol) if grammar.terminals().contains(&symbol) => {
                    actions[state_id]
                        .entry(Lookahead::Ident(symbol.clone()))
                        .or_default()
                        .insert(Action::Shift(goto[&state_id][symbol]));
                }

                None => match item.rule_id {
                    RuleId::User(rule_id) => {
                        actions[state_id]
                            .entry(item.lookahead.clone())
                            .or_default()
                            .insert(Action::Reduce(rule_id));
                    }

                    RuleId::Start => {
                        assert_eq!(item.lookahead, Lookahead::End);
                        actions[state_id]
                            .entry(Lookahead::End)
                            .or_default()
                            .insert(Action::Accept);
                    }
                },

                _ => {}
            }
        }
    }

    actions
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
