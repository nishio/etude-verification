pub fn get(v: &[u8], i: usize) -> u8 { v[i] }

// i == 3 のときだけ壊れる関数
pub fn get_bug(v: &[u8], i: usize) -> u8 { if i == 3 { v[i + 10] } else { v[i] } }

pub fn double(x: u64) -> u64 { x.wrapping_mul(2) / 2 }

#[cfg(kani)]
mod proofs {
    use super::*;
    #[kani::proof]
    fn check_get() {
        let v: [u8; 4] = kani::any();
        let i: usize = kani::any();
        kani::assume(i < 4);
        let _ = get(&v, i);
    }
    #[kani::proof]
    fn check_get_no_assume() {
        let v: [u8; 4] = kani::any();
        let i: usize = kani::any();
        let _ = get(&v, i);
    }
    #[kani::proof]
    fn check_bug_narrow() {
        let v: [u8; 4] = kani::any();
        let i: usize = kani::any();
        kani::assume(i < 3); // 絞りすぎ
        let _ = get_bug(&v, i);
    }
    #[kani::proof]
    fn check_bug_right() {
        let v: [u8; 4] = kani::any();
        let i: usize = kani::any();
        kani::assume(i < 4);
        let _ = get_bug(&v, i);
    }
    #[kani::proof]
    fn check_vacuous() {
        let i: usize = kani::any();
        kani::assume(i < 4 && i > 10);
        kani::cover!(true, "assume の後に着けるか");
        assert!(i == 12345);
    }
    #[kani::proof]
    fn check_u64() {
        let x: u64 = kani::any();
        assert!(double(x) == x); // 2^63 以上で破れる
    }
}
