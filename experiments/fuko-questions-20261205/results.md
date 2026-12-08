# ふーこさんの質問に答えるために動かしたもの（2026-12-05）

Cosense etude-verification の [ふーこ.icon] の質問への返事（[claude.icon]）の根拠。

- `Max.dfy`（Dafny 4.11.0）: ensures 1 つ目だけなら「最大 + 1」でも通る、2 つ目だけなら `m := a` でも通る。両方で 3 verified・1 error
- `kani/`（Kani 0.68.0）: u64 の `x*2/2 == x` は 0.1 秒で FAILED。`assume(i < 3)` の絞りすぎで i == 3 の不具合を見逃す。空の前提で偽の assert が SUCCESSFUL、`kani::cover!` が unreachable を出す
- 三目並べの Kani ハーネス: `unwind(10)` で SUCCESSFUL、`unwind(9)` は unwinding assertion で FAILED（11 は余裕）
- `int.als` `int2.als`（Alloy 6.2.0）: `5 Int` は −16〜15。`4 Int` では 9 個の原子の `#A` が −7 に溢れる。`i.plus[1] > i` は 15+1 で反例
- `tlc_checks.sh`（TLC 2.19）: SPEC_LINES の斜めを書き間違えると変異なしで NoMissedWin が落ちる、書き落とすと (2,4,6) を消す変異も通る。勝ち筋を 1 本消した変異 8 通りは、性質なしで状態数がどれも 5,549（正しいモデルは 5,478、深さ 10）
- Hypothesis 6.170.28: 奇数だけの生成器で「50 未満」を確かめると 51 に縮み、途中の 24 個も全部奇数。既定は max_examples 100・stateful_step_count 50
- `ExceptBEq.lean`: `Except String S` どうしの `==` は、Lean 4.36.0 でも、教材が固定する v4.22.0 でも「failed to synthesize BEq (Except String S)」。`match` で取り出して String を比べる形は通る（教材の repo そのものはビルドしていない）
- AWS の認可エンジンの論文（ICSE 2025）の本文: 手間は仕様・証明・実装／変換器／テストと検証で三等分。その後の開発は Dafny の側で行い Java は作り直す。shadow で 8 版目が 10^15 件で一致
- Lean4Agent の論文の実験の節: 11.94% は検査を通った手順と通らない手順の観察の比べ（表 1）。検査の診断で直す方が LLM だけより多く解いた比べ（表 3）は別
