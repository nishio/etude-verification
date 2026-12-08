//! 三目並べの Rust の実装（../hypothesis-tictactoe/tictactoe.py と同じ振る舞い・同じ書き方）。
//! 盤のマスは 0..8。play は打てない手（終局後、範囲外、埋まったマス）を拒んで false を返す。
//! 状態は変わるときだけ書き換える（Quint のモデルのように毎手すべてを書き直すのではない）。
//! run.py はこのファイルに変異を入れ、下の Kani のハーネスで確かめる。

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Player {
    X,
    O,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Status {
    Playing,
    Won(Player),
    Draw,
}

pub type Board = [Option<Player>; 9];

/// 実装が勝ちの判定に使う勝ち筋。run.py はここを 1 本ずつ消して変異させる。
pub const LINES: &[(usize, usize, usize)] = &[
    (0, 1, 2), (3, 4, 5), (6, 7, 8),
    (0, 3, 6), (1, 4, 7), (2, 5, 8),
    (0, 4, 8), (2, 4, 6),
];

pub fn other(p: Player) -> Player {
    match p {
        Player::X => Player::O,
        Player::O => Player::X,
    }
}

pub fn full_of(b: &Board, l: (usize, usize, usize), p: Player) -> bool {
    b[l.0] == Some(p) && b[l.1] == Some(p) && b[l.2] == Some(p)
}

pub fn wins(b: &Board, p: Player) -> bool {
    LINES.iter().any(|&l| full_of(b, l, p))
}

pub fn full(b: &Board) -> bool {
    b.iter().all(|c| c.is_some())
}

pub struct Game {
    pub board: Board,
    pub turn: Player,
    pub status: Status,
}

impl Game {
    pub fn new() -> Self {
        Game { board: [None; 9], turn: Player::X, status: Status::Playing }
    }

    pub fn play(&mut self, i: usize) -> bool {
        if self.status != Status::Playing {
            return false;
        }
        if i >= 9 {
            return false;
        }
        if self.board[i].is_some() {
            return false;
        }
        self.board[i] = Some(self.turn);
        if wins(&self.board, self.turn) {
            self.status = Status::Won(self.turn);
        } else if full(&self.board) {
            self.status = Status::Draw;
        }
        self.turn = other(self.turn);
        true
    }
}

#[cfg(kani)]
mod proofs {
    use super::*;

    fn count(b: &Board, p: Player) -> i32 {
        b.iter().filter(|c| **c == Some(p)).count() as i32
    }

    pub fn counts_ok(g: &Game) -> bool {
        let d = count(&g.board, Player::X) - count(&g.board, Player::O);
        d == 0 || d == 1
    }

    pub fn won_implies_wins(g: &Game) -> bool {
        match g.status {
            Status::Won(p) => wins(&g.board, p),
            _ => true,
        }
    }

    pub fn playing_implies_no_win(g: &Game) -> bool {
        g.status != Status::Playing || !(wins(&g.board, Player::X) || wins(&g.board, Player::O))
    }

    pub fn draw_implies_full(g: &Game) -> bool {
        g.status != Status::Draw
            || (full(&g.board) && !(wins(&g.board, Player::X) || wins(&g.board, Player::O)))
    }

    pub fn full_implies_over(g: &Game) -> bool {
        !g.board.iter().all(|c| c.is_some()) || g.status != Status::Playing
    }

    /// LINES を使わず、行・列・斜めを式で作った勝ち筋
    fn spec_win(b: &Board, p: Player) -> bool {
        let mut w = false;
        for r in 0..3 {
            w |= full_of(b, (3 * r, 3 * r + 1, 3 * r + 2), p);
        }
        for c in 0..3 {
            w |= full_of(b, (c, c + 3, c + 6), p);
        }
        w || full_of(b, (0, 4, 8), p) || full_of(b, (2, 4, 6), p)
    }

    pub fn no_missed_win(g: &Game) -> bool {
        g.status != Status::Playing || !(spec_win(&g.board, Player::X) || spec_win(&g.board, Player::O))
    }

    /// 初期状態から、0..=9 のどれかのマスに打とうとすることを MOVES 回。全部の並びについて、毎手のあとに check を確かめる。
    /// 正しい実装では有効な手は 9 回までなので、9 回で全部の対局を覆う。
    const MOVES: usize = 9;

    fn run(check: fn(&Game) -> bool) {
        let mut g = Game::new();
        assert!(check(&g));
        for _ in 0..MOVES {
            let i: usize = kani::any();
            kani::assume(i <= 9);
            g.play(i);
            assert!(check(&g));
        }
    }

    #[kani::proof]
    #[kani::unwind(11)]
    fn h_counts_ok() { run(counts_ok) }

    #[kani::proof]
    #[kani::unwind(11)]
    fn h_won_implies_wins() { run(won_implies_wins) }

    #[kani::proof]
    #[kani::unwind(11)]
    fn h_playing_implies_no_win() { run(playing_implies_no_win) }

    #[kani::proof]
    #[kani::unwind(11)]
    fn h_draw_implies_full() { run(draw_implies_full) }

    #[kani::proof]
    #[kani::unwind(11)]
    fn h_full_implies_over() { run(full_implies_over) }

    #[kani::proof]
    #[kani::unwind(11)]
    fn h_no_missed_win() { run(no_missed_win) }
}
