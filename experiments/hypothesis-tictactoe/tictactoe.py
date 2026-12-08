"""三目並べの Python の実装（../quint-tictactoe/tictactoe.qnt と同じ振る舞い）。

run.py はこのファイルのテキストに変異を入れて読み込み、test_machine.py の stateful testing で確かめる。
盤のマスは 0..8（左上から行ごと）。play は打てない手（終局後、範囲外、埋まったマス）を拒んで False を返す。
"""

# 実装が勝ちの判定に使う勝ち筋。run.py はここを 1 本ずつ消して変異させる。
LINES = [
    (0, 1, 2), (3, 4, 5), (6, 7, 8),
    (0, 3, 6), (1, 4, 7), (2, 5, 8),
    (0, 4, 8), (2, 4, 6),
]


def other(p):
    return "O" if p == "X" else "X"


def full_of(board, line, p):
    return all(board[k] == p for k in line)


def wins(board, p):
    return any(full_of(board, line, p) for line in LINES)


def full(board):
    return all(c is not None for c in board)


class Game:
    def __init__(self):
        self.board = [None] * 9
        self.turn = "X"
        self.status = "Playing"  # "Playing" | "Won" | "Draw"
        self.winner = None

    def play(self, i):
        if self.status != "Playing":
            return False
        if not (0 <= i < 9):
            return False
        if self.board[i] is not None:
            return False
        self.board[i] = self.turn
        if wins(self.board, self.turn):
            self.status = "Won"
            self.winner = self.turn
        elif full(self.board):
            self.status = "Draw"
        self.turn = other(self.turn)
        return True
