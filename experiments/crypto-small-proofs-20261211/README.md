# 暗号の小さな証明（2026-12-11）

西尾「簡単なものの証明を作ってどんなことをやるのか知ること」（2026-12-11）。Cosense の「暗号の検証のサーベイ」（https://scrapbox.io/etude-verification/%E6%9A%97%E5%8F%B7%E3%81%AE%E6%A4%9C%E8%A8%BC%E3%81%AE%E3%82%B5%E3%83%BC%E3%83%99%E3%82%A4 ）の層ごとに 1 つずつ、Mathlib なしの Lean（v4.36.0）で書いた。動かし方は `lean <file>`（Lean v4.36.0、Mathlib なし）。

| ファイル | 層 | 何を示したか | 時間 |
|---|---|---|---|
| KyberSlash.lean | 実装の正しさ | KyberSlash の直し（pq-crystals/kyber の dda29cc63a、2023-12-01）で、秘密の値の割り算を掛け算とシフトに替えた式が、元の式と同じ。前の関数 barrett_reduce の出力の範囲も示し、2 つをつないで「どの int16 の入力でも仕様（FIPS 203 の Compress_1）どおり」 | 約 27 秒 |
| Pad.lean | 設計（ゲーム） | 使い捨ての鍵の正しさ、完全秘匿（鍵がちょうど 1 つ）、鍵を 2 回使うと敵が必ず当てる、Diffie–Hellman の 2 人が同じ鍵に着く | 2 秒 |
| IsZero.lean | ZK 回路 | circomlib の IsZero の健全性と完全性（法 17）。制約を 1 本書き忘れると偽の証人が通る。法が素数でない（15）と正しい回路でも健全でない。仮定の矛盾した定理は書き忘れた回路でも「証明」できる | 4 秒 |

## 読む前に立てた予想と結果

- KyberSlash の直しでは、負の数を正に直す行（`t += ((int16_t)t >> 15) & KYBER_Q;`）も消えていた。前の関数 `barrett_reduce` は負の数を返す（{-(q-1)/2, …, (q-1)/2}）。予想「それでも仕様どおり」（7 割）→ 当たった（`centered_ok`）
  - ただし範囲を直す前のコードが受け付けた (-q, q) に広げると外れる。反例は v = 63039（int16 で -2497）。直した式の正しさは、前の関数の出力の範囲に頼っている。その範囲を `barrett_range` で示し、2 つをつないだのが `reduce_then_tomsg`
  - 前提 t < q を外した反例は t = 3020160833
- IsZero で法を 15 にしたら、正しい回路でも健全でなくなる、と予想 → 当たった。反例は in = 3, inv = 2, out = 10（3 × 10 = 30 ≡ 0）

## 信じているもの

- `bv_decide` を使った定理（`new_eq_old`、`centered_ok`、`barrett_range`、`reduce_then_tomsg`、`two_time_pad_leaks`）は、`#print axioms` に `…_native.bv_decide.ax_…` が出る。SAT ソルバの答え（LRAT の証明書）を、コンパイルしたコードで検査している。カーネルだけでなく Lean のコンパイラを信じる
- `decide +kernel` の `new_eq_old_nat` は公理なし（カーネルが 3329 通りを数えた）
- C から BitVec への写しは手で書いた。`uint32_t` の回り込み、`int16_t` から `uint32_t` への変換（符号拡張）、`>>` が符号つきの右シフトになること（`int32_t`）を写したつもりだが、この写しそのものは検査していない。LNSym や Kraken はここを命令セットのモデルで、SymCrypt は Aeneas で機械に任せている
- IsZero は法 17 の上で全部を数えた。本物の回路の 254 ビットの素数の体では数え上げはできず、「体には零因子が無い」という代数の性質で示すことになる（Mathlib が要る）
