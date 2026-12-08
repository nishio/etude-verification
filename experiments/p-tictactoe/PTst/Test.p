// テスト役: 0..9 のどれかのマスに打とうとすることを MOVES 回（choose で選ぶ。P の checker がこの選びを探る）。
machine TestDriver {
  start state Init {
    entry {
      var g: machine;
      var n: int;
      g = new Game();
      while (n < 20) {
        send g, ePlay, choose(10);
        n = n + 1;
      }
    }
  }
}

test tcCountsOk [main=TestDriver]: assert CountsOk in { TestDriver, Game };
test tcWonImpliesWins [main=TestDriver]: assert WonImpliesWins in { TestDriver, Game };
test tcPlayingImpliesNoWin [main=TestDriver]: assert PlayingImpliesNoWin in { TestDriver, Game };
test tcDrawImpliesFull [main=TestDriver]: assert DrawImpliesFull in { TestDriver, Game };
test tcFullImpliesOver [main=TestDriver]: assert FullImpliesOver in { TestDriver, Game };
test tcNoMissedWin [main=TestDriver]: assert NoMissedWin in { TestDriver, Game };
