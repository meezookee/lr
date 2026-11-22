use std::collections::{BTreeMap, BTreeSet};
use std::convert::identity;

use proc_macro::TokenStream;
use quote::quote;
use syn::parse_macro_input;
use syn::{
    Ident, Result, Token, braced,
    parse::{Parse, ParseStream},
};

struct Grammar {
    rule_sets: BTreeMap<Ident, Vec<Variant>>,
}

impl Grammar {
    fn terminals(&self) -> BTreeSet<Ident> {
        let nonterminals = self.nonterminals();

        self.rule_sets
            .iter()
            .flat_map(|(_, variants)| variants)
            .flat_map(|variant| &variant.rhs)
            .filter(|symbol| !nonterminals.contains(*symbol))
            .cloned()
            .collect()
    }

    fn nonterminals(&self) -> BTreeSet<Ident> {
        self.rule_sets.keys().cloned().collect()
    }

    fn rules(&self) -> Vec<Rule> {
        self.rule_sets
            .iter()
            .flat_map(|(lhs, variants)| {
                variants.iter().map(|variant| Rule {
                    lhs: lhs.clone(),
                    rhs: variant.rhs.clone(),
                })
            })
            .collect()
    }
}

impl Parse for Grammar {
    fn parse(input: ParseStream) -> Result<Self> {
        let mut rule_sets = BTreeMap::new();

        while !input.is_empty() {
            let lhs = input.parse()?;

            let content;
            braced!(content in input);

            let mut variants = Vec::new();
            while !content.is_empty() {
                variants.push(content.parse()?);
            }

            rule_sets.insert(lhs, variants);
        }

        Ok(Self { rule_sets })
    }
}

struct Variant {
    ident: Ident,
    rhs: Vec<Ident>,
}

impl Parse for Variant {
    fn parse(input: ParseStream) -> Result<Self> {
        let ident = input.parse()?;

        input.parse::<Token![:]>()?;

        let mut rhs = Vec::new();
        while !input.peek(Token![,]) && !input.is_empty() {
            rhs.push(input.parse()?);
        }
        if input.peek(Token![,]) {
            input.parse::<Token![,]>()?;
        }

        Ok(Self { ident, rhs })
    }
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Rule {
    lhs: Ident,
    rhs: Vec<Ident>,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Item {
    rule: Rule,
    dot: usize,
    lookahead: Ident,
}

fn compute_first_sets(grammar: &Grammar) -> BTreeMap<Ident, BTreeSet<Option<Ident>>> {
    let mut first_sets = BTreeMap::new();

    for ident in grammar.terminals() {
        first_sets.insert(ident.clone(), BTreeSet::from_iter([Some(ident)]));
    }
    for ident in grammar.nonterminals() {
        first_sets.insert(ident, BTreeSet::new());
    }

    loop {
        let mut changed = false;

        for rule in grammar.rules() {
            let mut additions = BTreeSet::new();
            let mut all_nullable = true;

            for symbol in &rule.rhs {
                let symbol_first = first_sets.get(symbol).unwrap();
                additions.extend(symbol_first.iter().cloned().filter(Option::is_some));
                if !symbol_first.contains(&None) {
                    all_nullable = false;
                    break;
                }
            }

            if all_nullable {
                additions.insert(None);
            }

            let lhs_first = first_sets.get_mut(&rule.lhs).unwrap();
            let old_len = lhs_first.len();
            lhs_first.extend(additions);
            changed |= lhs_first.len() != old_len;
        }

        if !changed {
            break;
        }
    }

    first_sets
}

fn first_of_sequence(
    first_sets: &BTreeMap<Ident, BTreeSet<Option<Ident>>>,
    symbols: &[Ident],
    lookahead: Ident,
) -> BTreeSet<Ident> {
    let mut result = BTreeSet::new();

    let mut all_nullable = true;

    for x in symbols {
        let x_first = first_sets.get(x).unwrap();
        result.extend(x_first.iter().cloned().filter_map(identity));
        if !x_first.contains(&None) {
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
    first_sets: &BTreeMap<Ident, BTreeSet<Option<Ident>>>,
    item_set: &mut BTreeSet<Item>,
) {
    loop {
        let mut changed = false;
        let mut additions = BTreeSet::new();

        for item in item_set.iter() {
            let Some(B) = item.rule.rhs.get(item.dot) else {
                continue;
            };

            let Some(variants) = grammar.rule_sets.get(B) else {
                continue;
            };

            for rule in variants {
                let beta = &item.rule.rhs[item.dot + 1..];
                for b in first_of_sequence(first_sets, beta, item.lookahead.clone()) {
                    additions.insert(Item {
                        rule: Rule {
                            lhs: B.clone(),
                            rhs: rule.rhs.clone(),
                        },
                        dot: 0,
                        lookahead: b,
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

#[proc_macro]
pub fn grammar(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as Grammar);

    let output = quote! {};

    TokenStream::from(output)
}
