fn foo(b: bool) -> impl Sized { if b { foo(false) + 1 } else { 0 } }
fn main() { let _ = foo(true); }
