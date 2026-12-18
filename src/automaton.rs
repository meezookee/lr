use crate::Grammar;

use std::collections::{BTreeMap, BTreeSet};
use syn::Ident;

impl Grammar {
    fn rhs(&self, rule_id: RuleId) -> &[Ident] {
        match rule_id {
            RuleId::Start => std::slice::from_ref(&self.start_symbol),
            RuleId::User(index) => &self.rules[index].rhs,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum RuleId {
    Start,
    User(usize),
}

struct FirstSet {
    terminals: BTreeSet<Ident>,
    is_nullable: bool,
}

#[derive(PartialEq, Eq, PartialOrd, Ord)]
pub struct Item {
    pub rule_id: RuleId,
    pub dot: usize,
    pub lookahead: Lookahead,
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
) -> (BTreeMap<BTreeSet<Item>, usize>, Vec<BTreeMap<Ident, usize>>) {
    let mut initial = BTreeSet::from_iter([Item {
        rule_id: RuleId::Start,
        dot: 0,
        lookahead: Lookahead::End,
    }]);
    closure(grammar, first_sets, &mut initial);
    let mut closures = BTreeMap::from_iter([(initial, 0)]);

    let mut transitions = Vec::<BTreeMap<_, _>>::new();
    let mut id = 1;

    loop {
        let mut additions = BTreeMap::new();

        for (from, &from_id) in &closures {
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

                if transitions.len() <= from_id {
                    transitions.resize_with(from_id + 1, BTreeMap::new);
                }
                transitions[from_id].insert(symbol, to_id);
            }
        }

        let old_len = closures.len();
        closures.append(&mut additions);
        let changed = old_len < closures.len();

        if !changed {
            break;
        }
    }

    (closures, transitions)
}

fn states(
    grammar: &Grammar,
    item_sets: BTreeMap<BTreeSet<Item>, usize>,
    goto: &[BTreeMap<Ident, usize>],
) -> Result<Vec<State>, Vec<Conflict>> {
    let mut states = Vec::new();
    states.resize_with(item_sets.len(), State::default);

    let mut actions = Vec::<BTreeMap<Lookahead, BTreeSet<_>>>::new();
    actions.resize_with(item_sets.len(), BTreeMap::new);

    for (item_set, state_id) in item_sets {
        for item in &item_set {
            match grammar.rhs(item.rule_id).get(item.dot) {
                Some(symbol) => {
                    if grammar.terminals().contains(&symbol) {
                        actions[state_id]
                            .entry(Lookahead::Ident(symbol.clone()))
                            .or_default()
                            .insert(Action::Shift(goto[state_id][symbol]));
                    } else {
                        states[state_id]
                            .gotos
                            .insert(symbol.clone(), goto[state_id][symbol]);
                    }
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
            }
        }

        states[state_id].items = item_set;
    }

    let mut conflicts = Vec::new();
    for (id, (state, actions)) in states.iter_mut().zip(actions).enumerate() {
        for (lookahead, mut actions) in actions {
            if actions.len() == 1 {
                state
                    .actions
                    .insert(lookahead, actions.pop_first().unwrap());
            } else {
                conflicts.push(Conflict {
                    state_id: id,
                    lookahead,
                    actions,
                    rule_ids: state.items.iter().map(|item| item.rule_id).collect(),
                });
            }
        }
    }

    if conflicts.is_empty() {
        Ok(states)
    } else {
        Err(conflicts)
    }
}

fn stack_layout(grammar: &Grammar, items: &BTreeSet<Item>) -> Vec<Ident> {
    items
        .iter()
        .filter(|item| 0 < item.dot)
        .map(|item| &grammar.rhs(item.rule_id)[..item.dot])
        .max_by_key(|prefix| prefix.len())
        .map_or_else(Vec::new, <[_]>::to_vec)
}

fn propagate(transitions: &[BTreeMap<Ident, usize>], states: &mut [State]) {
    for (from, symbols) in transitions.iter().enumerate() {
        for (symbol, &to) in symbols {
            let source_len = states[from].stack.len();
            let destination = &states[to].stack;
            let combined_len = source_len + 1;

            let offset = combined_len - destination.len();

            let arguments = (offset..combined_len)
                .map(|source_index| {
                    if source_index < source_len {
                        ValueSource::Stack(source_index)
                    } else {
                        ValueSource::Incoming
                    }
                })
                .collect();

            states[from]
                .transitions
                .insert(symbol.clone(), Transition { arguments });
        }
    }
}

pub fn parser_table(grammar: &Grammar) -> Result<ParserTable, Vec<Conflict>> {
    let first_sets = compute_first_sets(grammar);
    let (item_sets, transitions) = items(grammar, &first_sets);
    let mut states = states(grammar, item_sets, &transitions)?;
    for state in &mut states {
        state.stack = stack_layout(grammar, &state.items);
    }
    propagate(&transitions, &mut states);
    Ok(ParserTable { states })
}

pub struct ParserTable {
    pub states: Vec<State>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ValueSource {
    Stack(usize),
    Incoming,
}

pub struct Transition {
    pub arguments: Vec<ValueSource>,
}

#[derive(Default)]
pub struct State {
    pub items: BTreeSet<Item>,
    pub actions: BTreeMap<Lookahead, Action>,
    pub gotos: BTreeMap<Ident, usize>,
    pub stack: Vec<Ident>,
    pub transitions: BTreeMap<Ident, Transition>,
}

pub struct Conflict {
    pub state_id: usize,
    pub lookahead: Lookahead,
    pub actions: BTreeSet<Action>,
    pub rule_ids: Vec<RuleId>,
}
