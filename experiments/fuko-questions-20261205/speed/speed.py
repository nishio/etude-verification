"""Hypothesis の 1,000 例 × 最大 50 手のうち、Python で三目並べを動かす分がどれだけかを測る。
同じ数の手を、Hypothesis を使わずに乱数で打って不変条件を確かめた時間と比べる。"""
import sys, time, random, os
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..", "hypothesis-tictactoe"))
import tictactoe as impl
from hypothesis import settings, HealthCheck
from hypothesis.stateful import RuleBasedStateMachine, rule, invariant, run_state_machine_as_test
from hypothesis import strategies as st

def inv(g):   # 不変条件の一例（X の数は O の数と同じか 1 多い）
    x = g.board.count("X"); o = g.board.count("O"); return o <= x <= o + 1

steps = 0
class M(RuleBasedStateMachine):
    def __init__(self):
        super().__init__(); self.g = impl.Game()
    @rule(i=st.integers(min_value=0, max_value=9))
    def play(self, i):
        global steps; steps += 1; self.g.play(i)
    @invariant()
    def holds(self): assert inv(self.g)

t = time.perf_counter()
run_state_machine_as_test(M, settings=settings(max_examples=1000, stateful_step_count=50, deadline=None,
                                               database=None, suppress_health_check=list(HealthCheck)))
th = time.perf_counter() - t
print(f"Hypothesis: {th:.2f} 秒、手の数 {steps}")

rng = random.Random(0); t = time.perf_counter(); n = 0
while n < steps:
    g = impl.Game()
    for _ in range(50):
        g.play(rng.randrange(10)); n += 1; assert inv(g)
        if n >= steps: break
tp = time.perf_counter() - t
print(f"同じ数の手を Python の乱数で: {tp:.3f} 秒（Hypothesis の {100*tp/th:.1f}%）")
