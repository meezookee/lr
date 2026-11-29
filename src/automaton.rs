use crate::{Grammar, RuleId};

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use syn::Ident;

struct FirstSet {
    terminals: BTreeSet<Ident>,
    is_nullable: bool,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
struct Item {
    rule_id: RuleId,
    dot: usize,
    lookahead: Lookahead,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Lookahead {
    Ident(Ident),
    End,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub enum Action {
    Shift(usize),
    Reduce(usize),
    Accept,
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

pub(crate) fn generate_doc(state: &BTreeMap<Lookahead, BTreeSet<Action>>) -> String {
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

pub(crate) fn build_automaton(
    grammar: &Grammar,
) -> (
    BTreeMap<usize, BTreeMap<Ident, usize>>,
    Vec<BTreeMap<Lookahead, BTreeSet<Action>>>,
) {
    let first_sets = compute_first_sets(grammar);
    let (item_sets, gotos) = items(grammar, &first_sets);
    let actions = action_table(grammar, &item_sets, &gotos);
    (gotos, actions)
}
