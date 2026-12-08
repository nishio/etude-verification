// 本物の関数: 2 倍して返す。u8 なので 128 以上で溢れる（わざと残した不具合）
pub fn double(x: u8) -> u8 { x * 2 }
pub fn caller(x: u8) -> u8 { double(x) / 2 }

// 同じ関数に契約を付けた版（契約の検証と、検証した契約での差し替えを見る）
#[cfg_attr(kani, kani::ensures(|r: &u8| *r % 2 == 0))]
pub fn double_c(x: u8) -> u8 { x * 2 }
pub fn caller_c(x: u8) -> u8 { double_c(x) / 2 }

#[cfg(kani)]
mod proofs {
    use super::*;
    fn double_stub(_x: u8) -> u8 { let r: u8 = kani::any(); kani::assume(r % 2 == 0); r }

    // 1. 本物のまま: double の溢れが見つかるはず
    #[kani::proof]
    fn caller_real() { let x: u8 = kani::any(); caller(x); }

    // 2. ふつうの stub に差し替え: double の中は調べないので、溢れは見えない
    #[kani::proof]
    #[kani::stub(double, double_stub)]
    fn caller_stubbed() { let x: u8 = kani::any(); caller(x); }

    // 3. 契約を本物が満たすかの証明: ここで溢れが見つかる
    #[kani::proof_for_contract(double_c)]
    fn double_contract() { let x: u8 = kani::any(); double_c(x); }

    // 4. 検証した契約で差し替え（3 が通らないと意味がない）
    #[kani::proof]
    #[kani::stub_verified(double_c)]
    fn caller_stub_verified() { let x: u8 = kani::any(); caller_c(x); }
}
