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
    start_symbol: Ident,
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
}

impl Parse for Grammar {
    fn parse(input: ParseStream) -> Result<Self> {
        let mut rule_sets: BTreeMap<Ident, Vec<Variant>> = BTreeMap::new();
        let start_symbol: Ident = input.parse()?;
        let mut lhs = start_symbol.clone();

        loop {
            let content;
            braced!(content in input);

            let mut variants = Vec::new();
            while !content.is_empty() {
                variants.push(content.parse()?);
            }

            rule_sets.entry(lhs).or_default().extend(variants);

            if input.is_empty() {
                break;
            }

            lhs = input.parse()?;
        }

        Ok(Self {
            rule_sets,
            start_symbol,
        })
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
struct Item {
    lhs: Ident,
    rhs: Vec<Ident>,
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

        for (lhs, variants) in &grammar.rule_sets {
            for variant in variants {
                let mut additions = BTreeSet::new();
                let mut all_nullable = true;

                for symbol in &variant.rhs {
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

                let lhs_first = first_sets.get_mut(&lhs).unwrap();
                let old_len = lhs_first.len();
                lhs_first.extend(additions);
                changed |= lhs_first.len() != old_len;
            }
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

    for symbol in symbols {
        let symbol_first = first_sets.get(symbol).unwrap();
        result.extend(symbol_first.iter().cloned().filter_map(identity));
        if !symbol_first.contains(&None) {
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
            let Some(lhs) = item.rhs.get(item.dot) else {
                continue;
            };

            let Some(variants) = grammar.rule_sets.get(lhs) else {
                continue;
            };

            for variant in variants {
                for lookahead in first_of_sequence(
                    first_sets,
                    &item.rhs[item.dot + 1..],
                    item.lookahead.clone(),
                ) {
                    additions.insert(Item {
                        lhs: lhs.clone(),
                        rhs: variant.rhs.clone(),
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

#[proc_macro]
pub fn grammar(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as Grammar);

    let output = quote! {};

    TokenStream::from(output)
}
