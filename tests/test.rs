use recasc::grammar;

struct Parser;

#[grammar(start = Expr)]
impl Parser {
    #[rule(Expr: Expr Plus Expr)]
    fn expr(&mut self) {}
}

#[test]
fn it_works() {}
