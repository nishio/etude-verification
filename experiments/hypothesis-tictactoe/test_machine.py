"""Hypothesis の stateful testing で、三目並べの実装を確かめる。

不変条件は ../quint-tictactoe/tictactoe.qnt と同じ 6 つ。そのうち 4 つは実装と同じ `wins`（同じ LINES）を使い、
no_missed_win だけは LINES を使わずに式で作った SPEC_LINES を使う。
環境（テスト）は 0..9 のどのマスにも打とうとする（9 は範囲外で、正しい実装は拒む）。
"""
from hypothesis import strategies as st
from hypothesis.stateful import RuleBasedStateMachine, invariant, rule

SPEC_LINES = (
    [(3 * r, 3 * r + 1, 3 * r + 2) for r in range(3)]
    + [(c, c + 3, c + 6) for c in range(3)]
    + [(0, 4, 8), (2, 4, 6)]
)


def count_of(board, c):
    return sum(1 for x in board if x == c)


def make_invariants(impl):
    """impl は tictactoe モジュール（変異を入れたものでもよい）。"""
    wins, full = impl.wins, impl.full

    def counts_ok(g):
        return count_of(g.board, "X") - count_of(g.board, "O") in (0, 1)

    def won_implies_wins(g):
        return g.status != "Won" or wins(g.board, g.winner)

    def playing_implies_no_win(g):
        return g.status != "Playing" or not (wins(g.board, "X") or wins(g.board, "O"))

    def draw_implies_full(g):
        return g.status != "Draw" or (full(g.board) and not (wins(g.board, "X") or wins(g.board, "O")))

    def full_implies_over(g):
        return not all(c is not None for c in g.board) or g.status != "Playing"

    def no_missed_win(g):
        return g.status != "Playing" or not any(
            all(g.board[k] == p for k in line) for line in SPEC_LINES for p in ("X", "O"))

    return {
        "countsOk": counts_ok,
        "wonImpliesWins": won_implies_wins,
        "playingImpliesNoWin": playing_implies_no_win,
        "drawImpliesFull": draw_implies_full,
        "fullImpliesOver": full_implies_over,
        "noMissedWin": no_missed_win,
    }


def make_machine(impl, inv_name, stats):
    """inv_name の不変条件だけを毎手のあとに確かめる状態機械。stats に例の数と最初の失敗を記録する。"""
    check = make_invariants(impl)[inv_name]

    class TicTacToe(RuleBasedStateMachine):
        def __init__(self):
            super().__init__()
            stats["examples"] += 1
            self.g = impl.Game()

        @rule(i=st.integers(min_value=0, max_value=9))
        def play(self, i):
            try:
                self.g.play(i)
            except Exception:
                if stats["first_failure"] is None:
                    stats["first_failure"] = stats["examples"]
                raise

        @invariant()
        def holds(self):
            ok = check(self.g)
            if not ok and stats["first_failure"] is None:
                stats["first_failure"] = stats["examples"]
            assert ok, inv_name

    return TicTacToe
