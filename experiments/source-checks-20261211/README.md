# ingest した記事の点検（2026-12-11）

西尾「他のingestした記事にも同様に、何か新しい知識はあるかどうかと、誤りがないかを確認して」。7 本の記事を 1 本ずつ subagent に点検させ、主な指摘は Claude が手元で動かし直した。ここにあるのはそのとき動かしたもの。Lean は 4.36.0（この repo の `lean-toolchain`）、Quint は 0.34.0（`experiments/nominal-structural/node_modules/.bin/quint`）。

動かし方: `lean experiments/source-checks-20261211/<dir>/<file>.lean`（repo の根で。標準ライブラリだけを使う）。

わざとエラーを出して「拒まれること」を見せているファイルが多い。エラーの意味は下の表に書いた。

| ディレクトリ | ファイル | 何を見るか | 結果（2026-12-11） |
|---|---|---|---|
| `lean-misc/` | `anon_ctor.lean` | `⟨hp, hq⟩` と、半角の `<hp, hq>` | 3 行目だけ `unexpected token '<'; expected term` |
| | `partial_unsafe.lean` | `partial def` は通って `opaque` になる、`unfold` できない、型が空なら拒む、`termination_by`/`decreasing_by` | エラー 2 つ（`unfold` の失敗と、空の型の partial） |
| | `unsafe_use.lean` | `unsafe def` を safe な定義から使う、`theorem loop : False := loop` | `(kernel) invalid declaration, it uses unsafe declaration`、`fail to show termination` |
| | `exists.lean` | `∃` の中の値を取り出す、`obtain`、Subtype、`⟨0, trivial⟩ = ⟨1, trivial⟩`、`Classical.choose` | `h.1` と `match` は拒まれる。8 行目の `(n : Nat) × (n > 0 : Prop)` は Sigma が Type を求めるので書けない。rfl は通る。`def` の `Classical.choose` は noncomputable で拒まれる |
| | `defprop.lean` | `linter.defProp` の出る所と出ない所、`theorem t2 : Nat` | 警告は d1・d2・d5 だけ。`type of theorem t2 is not a proposition` |
| `mvcgen/` | `Expo1.lean` | スライドのとおりの繰り返し自乗法（補題なし） | `finish` が失敗する |
| | `Expo2.lean` | 補題 3 つを渡した版（`Std.WP.Id.of_run_eq_wp` と `vcgen`） | 通る。`#print axioms` は標準の 3 つ |
| | `Intrinsic.lean` | `ensures`・`while … invariant … decreasing` の契約の構文 | `binaryExpo.spec` が標準の 3 公理で通る |
| | `Rev.lean` | 手続き的 reverse を `vcgen` で、と契約の構文で | どちらも補題なしで通る |
| | `IdRun.lean` | 戻り値を `Nat` にして `Id.run do` で書いた関数に `ensures` を付ける | `failed to synthesize WP Nat Nat Prop` |
| `kernel-bypass/` | `B.lean` | `@[implemented_by]` で証明と実行がずれる、`partial_fixpoint` の関数についての証明 | `missing_nil` は公理なしで通り、`#eval` は `["本人確認"]` |
| | `guard.lean` | `#guard` は実行するコードを見る。`implemented_by` で実行時だけ `true` にした `flag` | `#guard flag` は通り、`decide` は「proved that the proposition flag = true is false」で落ちる |
| | `C.lean` | `addDeclWithoutChecking` で検査を飛ばした `False` の定理 | `'oops' does not depend on any axioms`（`leanchecker` は拒む、subagent が確かめた） |
| `knaster/` | `inductive_fixpoint.lean` | `inductive_fixpoint` の帰納法、`Reachable.rec` との公理の違い、厳密に正でない定義 | `ReachF.induct` は Classical.choice に依存、`Reachable.rec` は依存しない。`inductive NN` はカーネルが拒み、`inductive_fixpoint` の `NN2` は通る |
| | `A.lean`〜`H.lean` | subagent の点検ファイル（auto-bound の罠、依存版の rec、同値、負の出現、超限） | D.lean の 14 行目（`inferInstance` の確かめ）と 29 行目（`Bad` が単調でないと拒まれる）がエラー、E.lean は `NN` の拒み |
| | `I.lean` | recursor の情報を表示する | 10 行目は `import Lean` が無いのでエラー（`#print Reachable.rec` までは動く） |
| `beq-simp/` | `beq_simp.lean` | `BEq` と `DecidableEq` を両方 derive した型で `simp` が `!=` を閉じられない | 3 行目が unsolved goals、`#synth LawfulBEq S` が失敗。`decide`・`rfl` は通る。`DecidableEq` だけ、または `BEq, ReflBEq, LawfulBEq` なら通る |
| `lean4agent/` | `Compat.lean` | FormalAgentLib の定義を切り詰めて写し、ラベルの含意規則の反例と、評価した節からの `False` | エラーなし（警告のみ）。FormalAgentLib は MIT License（https://github.com/RickySkywalker/Lean4Agent ） |
| `quint/` | `stuck.qnt` | init の後に動けない仕様 | `quint verify` は `error: reached a deadlock`、`--backend=tlc` と `quint run` は ok |
| | `partial.qnt`、`partial_obs.qnt` | 一部の action が決して有効にならない仕様 | Apalache も ok。`--observation` で `Observation not reached` |

ここに無いもの: 三目並べの教材（Lean 4 + Python Differential Testing 入門）の repo を v4.22.0 でビルドした結果と、Python 側の mutation test（subagent が repo を clone して動かした。作業用の一時ディレクトリにあり、ここには写していない）。Rust 製 OSS の記事と、Quint と Lean の記事の点検は GitHub API と CHANGELOG を読んだもので、動かしたのは上の Quint の 3 つだけ。
