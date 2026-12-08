"""失敗した入力を残すと、次の実行で何が変わるかを見る（Hypothesis の例の database）。
使い方: python3 replay.py <database のディレクトリ>  を 2 回走らせる"""
import sys
from hypothesis import given, settings, strategies as st, Phase
from hypothesis.database import DirectoryBasedExampleDatabase

calls = 0
db = DirectoryBasedExampleDatabase(sys.argv[1])

@settings(database=db, max_examples=100000, phases=[Phase.reuse, Phase.generate])  # 縮めない
@given(st.lists(st.integers(0, 1000), min_size=5))
def prop(xs):
    global calls
    calls += 1
    # まれにしか起きない不具合: 5 つ以上の要素で、最初の 3 つがどれも 997 以上
    assert not all(x >= 997 for x in xs[:3])

try:
    prop()
    print("通った", calls, "回")
except AssertionError:
    print("落ちた", calls, "回目")
