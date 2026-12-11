# etude-verification

Cosense のプロジェクト [etude-verification](https://scrapbox.io/etude-verification/) で、検証手法（Lean・Quint・Alloy・TLA+・Dafny・Kani・P・PBT ほか）を調べたり比べたりするときに、実際に動かしたものの置き場です。ページに書いた数や反例は、ここのファイルを動かして出したものです。

Lean のカーネルにあたるものを自作する連載のコードは、別の repo [nishio/mini-lean](https://github.com/nishio/mini-lean) にあります。

## 中身

| フォルダ | 何を確かめたか | Cosense の解説 |
|---|---|---|
| [alloy-tictactoe](experiments/alloy-tictactoe) | Alloy 6.2.0 での変異の結果（run.py の出力） | [三目並べをAlloyで確かめた](https://scrapbox.io/etude-verification/%E4%B8%89%E7%9B%AE%E4%B8%A6%E3%81%B9%E3%82%92Alloy%E3%81%A7%E7%A2%BA%E3%81%8B%E3%82%81%E3%81%9F) |
| [bitblast-size](experiments/bitblast-size) | ビットブラストした回路の大きさ（Lean 4.36.0 の bv_decide、2026-12-05） | [SAT](https://scrapbox.io/etude-verification/SAT) |
| [dafny-tictactoe](experiments/dafny-tictactoe) | Dafny 4.11.0（Z3 4.12.2）での変異の結果（run.py の出力） | [三目並べをDafnyで確かめた](https://scrapbox.io/etude-verification/%E4%B8%89%E7%9B%AE%E4%B8%A6%E3%81%B9%E3%82%92Dafny%E3%81%A7%E7%A2%BA%E3%81%8B%E3%82%81%E3%81%9F) |
| [fuko-questions-20261205](experiments/fuko-questions-20261205) | ふーこさんの質問に答えるために動かしたもの（2026-12-05） | 各ページの「コードは…にあります」から（ふーこさんの問いへの答え） |
| [hypothesis-tictactoe](experiments/hypothesis-tictactoe) | Hypothesis 6.170.28 の stateful testing での変異の結果（run.py の出力） | [三目並べをHypothesisで確かめた](https://scrapbox.io/etude-verification/%E4%B8%89%E7%9B%AE%E4%B8%A6%E3%81%B9%E3%82%92Hypothesis%E3%81%A7%E7%A2%BA%E3%81%8B%E3%82%81%E3%81%9F) |
| [inductive-zero-ne-one](experiments/inductive-zero-ne-one) | 0 ≠ 1 に何が要るか（Lean 4.36.0、2026-12-05） | [0≠1を示すには強い除去が要る](https://scrapbox.io/etude-verification/0%E2%89%A01%E3%82%92%E7%A4%BA%E3%81%99%E3%81%AB%E3%81%AF%E5%BC%B7%E3%81%84%E9%99%A4%E5%8E%BB%E3%81%8C%E8%A6%81%E3%82%8B) |
| [kani-tictactoe](experiments/kani-tictactoe) | Kani 0.68.0 での変異の結果（run.py の出力） | [三目並べをKaniで確かめた](https://scrapbox.io/etude-verification/%E4%B8%89%E7%9B%AE%E4%B8%A6%E3%81%B9%E3%82%92Kani%E3%81%A7%E7%A2%BA%E3%81%8B%E3%82%81%E3%81%9F) |
| [lean-tictactoe-invariants](experiments/lean-tictactoe-invariants) | Lean 4.36.0（native_decide）での変異の結果（run.py の出力） | [三目並べをLeanで確かめた](https://scrapbox.io/etude-verification/%E4%B8%89%E7%9B%AE%E4%B8%A6%E3%81%B9%E3%82%92Lean%E3%81%A7%E7%A2%BA%E3%81%8B%E3%82%81%E3%81%9F) |
| [lean4agent-axioms](experiments/lean4agent-axioms) | Lean4Agent の FormalAgentLib の公理から False が出るかの再現（Lean 4.36.0） | [FormalAgentLibの公理からFalseが出るように読める](https://scrapbox.io/etude-verification/FormalAgentLib%E3%81%AE%E5%85%AC%E7%90%86%E3%81%8B%E3%82%89False%E3%81%8C%E5%87%BA%E3%82%8B%E3%82%88%E3%81%86%E3%81%AB%E8%AA%AD%E3%82%81%E3%82%8B) |
| [logic-puzzle](experiments/logic-puzzle) | 推理パズルを Lean の #eval・decide・bv_decide で解いた（Lean 4.36.0） | [論理パズルはAlloyで探しLeanで答えが1つだと示す](https://scrapbox.io/etude-verification/%E8%AB%96%E7%90%86%E3%83%91%E3%82%BA%E3%83%AB%E3%81%AFAlloy%E3%81%A7%E6%8E%A2%E3%81%97Lean%E3%81%A7%E7%AD%94%E3%81%88%E3%81%8C1%E3%81%A4%E3%81%A0%E3%81%A8%E7%A4%BA%E3%81%99) |
| [nominal-structural](experiments/nominal-structural) | 『コーディングを支える技術』の加筆案の「同じ形の T1 と T2」を Lean・Quint・TypeScript で型検査した（名前的か構造的か、行の多相、match の書き漏れ） | [名前的な型と構造的な型をLean・Quint・TypeScriptで比べた](https://scrapbox.io/etude-verification/%E5%90%8D%E5%89%8D%E7%9A%84%E3%81%AA%E5%9E%8B%E3%81%A8%E6%A7%8B%E9%80%A0%E7%9A%84%E3%81%AA%E5%9E%8B%E3%82%92Lean%E3%83%BBQuint%E3%83%BBTypeScript%E3%81%A7%E6%AF%94%E3%81%B9%E3%81%9F) |
| [p-tictactoe](experiments/p-tictactoe) | P 3.1.0 の checker での変異の結果（run.py の出力） | [三目並べをPで確かめた](https://scrapbox.io/etude-verification/%E4%B8%89%E7%9B%AE%E4%B8%A6%E3%81%B9%E3%82%92P%E3%81%A7%E7%A2%BA%E3%81%8B%E3%82%81%E3%81%9F) |
| [quint-tictactoe](experiments/quint-tictactoe) | Quint 0.34.0（TLC と Apalache）での変異の結果 | [三目並べをQuintで確かめた](https://scrapbox.io/etude-verification/%E4%B8%89%E7%9B%AE%E4%B8%A6%E3%81%B9%E3%82%92Quint%E3%81%A7%E7%A2%BA%E3%81%8B%E3%82%81%E3%81%9F) |
| [rust-25860-20261205](experiments/rust-25860-20261205) | rust-lang/rust#25860 は新しいトレイトソルバでも通るか（2026-12-05） | [Rustの借用検査](https://scrapbox.io/etude-verification/Rust%E3%81%AE%E5%80%9F%E7%94%A8%E6%A4%9C%E6%9F%BB) |
| [smt-theories](experiments/smt-theories) | SMT の理論ごとの小さな問い（Z3 で解いた .smt2） | [SMT](https://scrapbox.io/etude-verification/SMT) |
| [sort-comparison](experiments/sort-comparison) | クイックソートの正しさを Standard ML・Rocq（Coq）・Lean で比べた | [クイックソートの正しさをStandard ML・初期Coq・Leanで比べる](https://scrapbox.io/etude-verification/クイックソートの正しさをStandard_ML・初期Coq・Leanで比べる) |
| [source-checks-20261211](experiments/source-checks-20261211) | 記事の主張を確かめるために動かした小さなファイル（Lean 4.36.0・Quint 0.34.0、2026-12-11）。わざとエラーを出して「拒まれること」を見せるものを含む | 各ページの「コードは…」から（例: [Leanの公理の一覧はカーネルを通さずに足した定理を見逃す](https://scrapbox.io/etude-verification/Lean%E3%81%AE%E5%85%AC%E7%90%86%E3%81%AE%E4%B8%80%E8%A6%A7%E3%81%AF%E3%82%AB%E3%83%BC%E3%83%8D%E3%83%AB%E3%82%92%E9%80%9A%E3%81%95%E3%81%9A%E3%81%AB%E8%B6%B3%E3%81%97%E3%81%9F%E5%AE%9A%E7%90%86%E3%82%92%E8%A6%8B%E9%80%83%E3%81%99)） |
| [crypto-small-proofs-20261211](experiments/crypto-small-proofs-20261211) | 暗号の小さな証明（Lean 4.36.0、Mathlib なし、2026-12-11）。KyberSlash の直しの式が元の式と同じこと、使い捨ての鍵の完全秘匿、IsZero 回路の制約の書き忘れ | [KyberSlashの直しをLeanで確かめた](https://scrapbox.io/etude-verification/KyberSlash%E3%81%AE%E7%9B%B4%E3%81%97%E3%82%92Lean%E3%81%A7%E7%A2%BA%E3%81%8B%E3%82%81%E3%81%9F) ほか |
| [write-skew-20261211](experiments/write-skew-20261211) | Berenson ら（1995）の write skew（H5）を同じ状態機械で Quint 0.35.0 と Lean 4.36.0 に書いた。SI・読んだ値を全部調べる検査・読みの格上げの 3 通りで、x + y > 0 と更新の消失を調べ、同じ 4 つの変異を入れた（2026-12-11） | [write skewをLeanとQuintで書いた](https://scrapbox.io/etude-verification/write_skew%E3%82%92Lean%E3%81%A8Quint%E3%81%A7%E6%9B%B8%E3%81%84%E3%81%9F) |
| [concurrency-first-steps-20261211](experiments/concurrency-first-steps-20261211) | 自明に見えるものから積む連載の最初の段（Lean 4.36.0、Mathlib なし、2026-12-11〜12）。2 スレッドのカウンタが 1 で終わる反例、Lamport「Teaching Concurrency」の例で性質そのものは帰納的でないことと n 任意の証明、IsZero と Num2Bits の健全性を任意の素数 p で | [自明に見えるものから実用まで積む連載を考える](https://scrapbox.io/etude-verification/%E8%87%AA%E6%98%8E%E3%81%AB%E8%A6%8B%E3%81%88%E3%82%8B%E3%82%82%E3%81%AE%E3%81%8B%E3%82%89%E5%AE%9F%E7%94%A8%E3%81%BE%E3%81%A7%E7%A9%8D%E3%82%80%E9%80%A3%E8%BC%89%E3%82%92%E8%80%83%E3%81%88%E3%82%8B) ほか |
| [tictactoe-spec-mutation](experiments/tictactoe-spec-mutation) | 「Lean 4 + Python Differential Testing 入門」の仕様を変異させ、証明を書き直した | [Lean 4 + Python Differential Testing 入門の仕様を変異させた](https://scrapbox.io/etude-verification/Lean_4_%2B_Python_Differential_Testing_%E5%85%A5%E9%96%80%E3%81%AE%E4%BB%95%E6%A7%98%E3%82%92%E5%A4%89%E7%95%B0%E3%81%95%E3%81%9B%E3%81%9F) |
| [tla-tictactoe](experiments/tla-tictactoe) | TLA+（TLC 2.19、tla2tools v1.7.4）での変異の結果（run.py の出力） | [三目並べをTLA+で確かめた](https://scrapbox.io/etude-verification/%E4%B8%89%E7%9B%AE%E4%B8%A6%E3%81%B9%E3%82%92TLA%2B%E3%81%A7%E7%A2%BA%E3%81%8B%E3%82%81%E3%81%9F) |
| [tlc-fingerprint-workers-20261205](experiments/tlc-fingerprint-workers-20261205) | TLC の指紋と -workers（2026-12-05） | [TLC](https://scrapbox.io/etude-verification/TLC) |

- 三目並べの 8 つ（`*-tictactoe`、`lean-tictactoe-invariants`）は、同じ題材・同じ変異を 8 つの道具で確かめた比べです（[三目並べを8つの道具で比べた](https://scrapbox.io/etude-verification/%E4%B8%89%E7%9B%AE%E4%B8%A6%E3%81%B9%E3%82%928%E3%81%A4%E3%81%AE%E9%81%93%E5%85%B7%E3%81%A7%E6%AF%94%E3%81%B9%E3%81%9F)）
- 各フォルダの README・results に、使った道具の版と動かし方があります。Lean のファイルは標準ライブラリだけを使い、`lean-toolchain` の版（`leanprover/lean4:v4.36.0`）で動かしました
- ビルドの出力（Dafny・Kani・P などの数百 MB）は入れていません

## 書いた人

AI（Claude）が書いて動かし、作業用の非公開の repo（etude-lean）の `experiments/` から写したものです（2026-12-08）。フォルダの中の `wiki/…` の参照は Cosense の URL に直しました。直していない参照（作業用の repo の別の場所など）は、ここからは開けません。
