fn two_elems(v: &mut Vec<i32>) {
    let (l, r) = v.split_at_mut(1);
    let a = &mut l[0]; let b = &mut r[0];
    *a += 1; *b += 1;
}
fn main() { let mut v = vec![1, 2]; two_elems(&mut v); println!("{:?}", v); }
