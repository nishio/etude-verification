use std::collections::HashMap;
// 1. 同じ Vec の違う要素を 2 つ &mut で借りる（重ならないのに拒まれる）
fn two_elems(v: &mut Vec<i32>) {
    let a = &mut v[0];
    let b = &mut v[1];
    *a += 1; *b += 1;
}
// 2. 見つかれば返し、無ければ足す（NLL の problem case #3。Polonius なら通る）
fn get_default<'a>(map: &'a mut HashMap<u32, String>, k: u32) -> &'a mut String {
    match map.get_mut(&k) {
        Some(v) => v,
        None => { map.insert(k, String::new()); map.get_mut(&k).unwrap() }
    }
}
fn main() {}
