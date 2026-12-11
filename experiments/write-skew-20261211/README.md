# write skew を Lean と Quint で書く（2026-12-11）

Berenson ら「A Critique of ANSI SQL Isolation Levels」（SIGMOD 1995、https://arxiv.org/abs/cs/0701157 ）の H5 を、同じ状態機械で Quint と Lean に書いた。

- 値は x と y、決まりは x + y > 0。トランザクションは始まった時点の写しで x と y を読み、受け持ちの値から amount を引いても和が正なら引いて書き、そうでなければ何も書かずに確定する
- H5: x = y = 50、T1 が y から 90、T2 が x から 90
- 確定のときの検査を 3 通り
  - `si`: 書く値を、写しの後に他の確定が書いていなければ確定（first-committer-wins）
  - `ser`: 読んだ値（x と y の両方）を、写しの後に他の確定が書いていなければ確定（楽観的な検査。直列化可能を保証する検査だが、このファイルでは直列化可能そのものは証明していない）
  - `promote`: SI のまま、受け持ちでない方の値も写しの値で書く（読みを書き込みに格上げ）
- 性質は 2 つ
  - `sumPositive`: x + y > 0（アプリの決まり。write skew で破れる）
  - `noLostUpdate`: 確定した値の和 = 初期値の和 − 書いて確定したトランザクションが引いた量の合計（更新の消失 P4 が起きない）

## ファイル

- `writeskew.qnt`: Quint。モジュール `si`・`ser`・`promote` は H5 の 2 トランザクション、`si3`・`ser3`・`promote3` は T1 と同じ y から 90 を引く T3 を足した 3 トランザクション
- `WriteSkew.lean`: Lean 4.36.0、Mathlib なし。トランザクションの型・受け持ち・引く量・初期値を任意にした
  - `no_lost_update`: 3 つの検査のどれでも、到達できる全部の状態で `sum store = sum v - withdrawn`
  - `ser_safe`・`promote_safe`: 初期値の和が正なら、到達できる全部の状態で x + y > 0
  - `si_write_skew`: SI で、H5 の 4 歩（T2 開始、T1 開始、T1 確定、T2 確定）で x + y = −80 に着く
  - `ser_can_write`: ser でも引いて書く確定が起きる（`ser_safe` が空でないことの確かめ）
  - `#print axioms` は 5 本とも `propext` と `Quot.sound` だけ
- `Serializable.lean`（2026-12-12）: `WriteSkew.lean` を import して、直列化可能性そのものを証明する
  - 定義 `Serializable`: 確定したトランザクションの列 order があって、(1) 確定したものがちょうど 1 回ずつ並び、(2) i 番目が読んだ写しは前の i 個を 1 つずつ実行した後の値と同じで、(3) 確定した値は order の全部を 1 つずつ実行した後の値と同じ。1 つずつ実行する 1 歩 `serialStep` は「今の値を読み、引いても正なら受け持ちから引く」
  - `serializable_reach`: 確定のときに全部の値を調べる検査なら、到達できる全部の状態が直列化可能（順は確定した順）。`ser_serializable`・`promote_serializable` はその場合
  - `si_not_serializable`: SI の H5 の 4 歩で着く状態は直列化可能でない（1 つずつ実行すれば x + y は正のままなので）
  - `ser_safe'`: 直列化可能から x + y > 0 が出る（`ser_safe` の別の証明）
  - `#print axioms` は 4 本とも `propext` と `Quot.sound` だけ
  - 動かし方: `lean -o WriteSkew.olean WriteSkew.lean && LEAN_PATH=. lean Serializable.lean`
- `Dsg.lean`（2026-12-12）: `WriteSkew.lean` を import して、直列化可能性を Adya の依存のグラフ（DSG）の形で証明する
  - 履歴の記録 `Ghost`（トランザクションごとに、読んだ版・書いた値・書いた版の番号・確定の順番）を足した `ReachH`。歩は元のモデルの `Step` そのもので、記録は `gnext` で足す。`reachH_reach`・`reach_reachH` で、元のモデルの実行と両向きに対応する
  - 依存の辺 `Dep`: 書き込みの依存（`WW`）・読みの依存（`WR`）・反依存（`RW`）。Adya は「すぐ次の版」の間だけに張るが、ここでは「後の版」全部に張る（輪があるかは変わらない）。辺は記録だけから決まり、確定の順番 `pos` は使わない
  - `ser_dsg_acyclic`・`promote_dsg_acyclic`: どの実行でも、確定したトランザクションの依存のグラフに輪が無い。どの辺も確定の順番を前に進めるから（`dep_pos`）
  - `si_dsg_cycle`: SI の H5 の 4 歩で、T1 → T2 → T1 の輪ができ、2 本とも反依存（Cerone・Gotsman の「SI の輪は隣り合う反依存 2 本を含む」の形）
  - `#print axioms` は全部 `propext` と `Quot.sound` まで
  - 動かし方: `lean -o WriteSkew.olean WriteSkew.lean && LEAN_PATH=. lean Dsg.lean`
- 2 つの定義の違い（run.py の変異で分かった）: 「写しで決まりを確かめずに引く」では `ser_serializable` が落ち（偽）、`ser_dsg_acyclic` は通る。`Serializable` は決まったトランザクションのプログラムを 1 つずつ実行した結果と比べ、Adya の形は履歴の読み書きだけを見るから
- `repaired/`: 変異で定理は真のまま落ちた 6 件の証明を直したもの（変異ごとに 1 ファイル、2026-12-11）
  - `WriteSkew_no_rule_check.lean`（写しで決まりを確かめずに引く）: `si_write_skew` に渡す証拠 `w3` を `trivial` にする 1 語の直し
  - `WriteSkew_promote_lastwrite.lean`（格上げした値の番号を進めず、受け持ちだけを調べる）: `inv_step` を受け持ちだけを書く検査についての形にして `ser_safe`、`promote_safe` は不変条件を使わず「書いた後の値は写しから引いたものそのもの」で示した
  - `WriteSkew_si_no_check.lean`（si で何も調べない）: `inv_step` が全部の検査に使っていた「書く値は確定のときに調べる」を前提 `hsub` にして `ser_safe`・`promote_safe`、`si_write_skew` は 2 行消した
  - 偽の定理だけが `sorry` のまま（`#print axioms` で `sorryAx` が出るのはそれだけ）
- `run.py`: 両方に同じ 4 つの変異を入れて、Quint（TLC で全部の状態）と Lean（sorry なしで通るか）を調べ、`results.md` に書く

## 動かし方

```
npm install                 # Quint 0.35.0
lean WriteSkew.lean         # 0.8 秒ほど
./node_modules/.bin/quint verify --backend=tlc --main=si --invariant=sumPositive writeskew.qnt
python3 run.py              # 5 通り × (Quint 12 + Lean 1)、8 分ほど。Lean は 3 つのファイルを 1 つにつないで調べる
```

## 結果の要点

- 変異なし: Quint の `si` は `sumPositive` で反例（H5 と同じ並び、和 −80）を出し、`ser`・`promote` は通る（H5 の世界で 14 状態、3 トランザクションの世界で 83 状態）。`noLostUpdate` は 3 つとも通る。Lean の 5 本も通る
- `noWrite`（書き込みのある確定が起きない）は 6 つのモジュールとも反例が出る。通った結果は「何も書けないから」ではない
- 変異の表は `results.md`。Lean の「通らない」11 件のうち、定理が偽になったのは 5 件（ser を SI と同じ検査にしたときの `ser_safe`、決まりを確かめずに引くときの `ser_safe`・`promote_safe`、格上げを壊したときと si で何も調べないときの `no_lost_update`）。残る 6 件は定理は真のまま、証明の筋道が切れたか、3 つの検査に共通の補題 `inv_step` に巻き込まれたもの。6 件とも証明を直して通した（`repaired/`）
- Quint の H5 の世界（`si`）は「si で何も調べない」の更新の消失を見逃した。T1 と T2 は別々の値を書くので、更新の消失が起きえない世界だった。T3 を足した `si3` では反例が出る
