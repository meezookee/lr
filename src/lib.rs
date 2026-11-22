use std::collections::{BTreeMap, BTreeSet};

use proc_macro::TokenStream;
use quote::quote;
use syn::parse_macro_input;
use syn::{
    Ident, Result, Token, braced,
    parse::{Parse, ParseStream},
};

struct Grammar {
    rule_sets: Vec<RuleSet>,
}

impl Grammar {
    fn terminals(&self) -> BTreeSet<Ident> {
        let nonterminals = self.nonterminals();

        self.rule_sets
            .iter()
            .flat_map(|rule_set| &rule_set.variants)
            .flat_map(|variant| &variant.rhs)
            .filter(|symbol| !nonterminals.contains(*symbol))
            .cloned()
            .collect()
    }

    fn nonterminals(&self) -> BTreeSet<Ident> {
        self.rule_sets
            .iter()
            .map(|rule_set| rule_set.lhs.clone())
            .collect()
    }

    fn rules(&self) -> Vec<Rule> {
        self.rule_sets
            .iter()
            .flat_map(|rule_set| {
                rule_set.variants.iter().map(|variant| Rule {
                    lhs: rule_set.lhs.clone(),
                    rhs: variant.rhs.clone(),
                })
            })
            .collect()
    }
}

impl Parse for Grammar {
    fn parse(input: ParseStream) -> Result<Self> {
        let mut rule_sets = Vec::new();
        while !input.is_empty() {
            rule_sets.push(input.parse()?);
        }
        Ok(Self { rule_sets })
    }
}

struct RuleSet {
    lhs: Ident,
    variants: Vec<Variant>,
}

impl Parse for RuleSet {
    fn parse(input: ParseStream) -> Result<Self> {
        let lhs = input.parse()?;

        let content;
        braced!(content in input);

        let mut variants = Vec::new();
        while !content.is_empty() {
            variants.push(content.parse()?);
        }

        Ok(Self { lhs, variants })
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

struct Rule {
    lhs: Ident,
    rhs: Vec<Ident>,
}

type FirstSets = BTreeMap<Ident, BTreeSet<Option<Ident>>>;

fn compute_first_sets(grammar: &Grammar) -> FirstSets {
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

fn first_of_sequence(first_sets: &FirstSets, symbols: &[Ident]) -> BTreeSet<Option<Ident>> {
    let mut result = BTreeSet::new();

    let mut all_nullable = true;

    for x in symbols {
        let x_first = first_sets.get(x).unwrap();
        result.extend(x_first.iter().cloned().filter(Option::is_some));
        if !x_first.contains(&None) {
            all_nullable = false;
            break;
        }
    }

    if all_nullable {
        result.insert(None);
    }

    result
}

#[proc_macro]
pub fn grammar(input: TokenStream) -> TokenStream {
    let input = parse_macro_input!(input as Grammar);

    let output = quote! {};

    TokenStream::from(output)
}
