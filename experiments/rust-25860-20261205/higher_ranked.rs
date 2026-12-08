static UNIT: &'static &'static () = &&();
fn foo<'a, 'b, T>(_: &'a &'b (), v: &'b T, _: &()) -> &'a T { v }
fn bad<'a, T>(x: &'a T) -> &'static T {
    let f: fn(_, &'a T, &()) -> &'static T = foo;
    f(UNIT, x, &())
}
fn main() {
    let r: &'static Vec<u64>;
    { let v = vec![1u64, 2, 3, 4]; r = bad(&v); }      // v is dropped here
    let w = vec![0xdead_beef_u64; 4];                    // reuse the freed memory
    println!("r = {:x?}  (w = {:x?})", r, w);
}
