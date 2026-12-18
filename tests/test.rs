use recasc::grammar;

struct Parser;

struct Num(u32);
struct LParen;
struct RParen;
struct Plus;
struct Times;

#[grammar(start = Expr)]
impl Parser {
    #[rule(Expr:)]
    fn empty(&mut self) -> Option<u32> {
        None
    }

    #[rule(Expr: Sum)]
    fn expr_sum(&mut self, sum: u32) -> Option<u32> {
        Some(sum)
    }

    #[rule(Sum: Sum Plus Product)]
    fn sum(&mut self, lhs: u32, _plus: Plus, rhs: u32) -> u32 {
        lhs + rhs
    }

    #[rule(Sum: Product)]
    fn sum_product(&mut self, value: u32) -> u32 {
        value
    }

    #[rule(Product: Product Times Term)]
    fn product2(&mut self, lhs: u32, _times: Times, rhs: u32) -> u32 {
        lhs * rhs
    }

    #[rule(Product: Term)]
    fn product_term(&mut self, value: u32) -> u32 {
        value
    }

    #[rule(Term: Num)]
    fn u32(&mut self, Num(value): Num) -> u32 {
        value
    }

    #[rule(Term: LParen Sum RParen)]
    fn parenthesized(&mut self, _lp: LParen, value: u32, _rp: RParen) -> u32 {
        value
    }
}

#[test]
fn one_two_three_seven() {
    assert_eq!(
        Ok(Some(7)),
        Parser.parse(
            [
                Token::Num(Num(1)),
                Token::Plus(Plus),
                Token::Num(Num(2)),
                Token::Times(Times),
                Token::Num(Num(3))
            ]
            .into_iter()
        )
    );
}

#[test]
fn empty() {
    assert_eq!(Ok(None), Parser.parse([].into_iter()))
}
