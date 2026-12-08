"""決定的シミュレーションの小さな例。
送り手が 1..N を送り、受け手は届いた順に足す。ネットワークは乱数で「落とす」「遅らせる（順番が入れ替わる）」。
送り手は届かなかった分を再送するが、受け手が重複を捨て忘れている（わざと入れた不具合）。
乱数は全部 1 つのシードから作るので、同じシードなら毎回まったく同じ実行になる。"""
import random, sys

def run(seed, n=5):
    rng = random.Random(seed)          # ここ以外で乱数を使わない
    inflight, received, total = [], set(), 0
    acked = set()
    for t in range(100):
        for m in range(1, n + 1):      # まだ確認の来ていないものを送る（再送を含む）
            if m not in acked and rng.random() < 0.5:
                inflight.append(m)
        rng.shuffle(inflight)          # 遅れて順番が入れ替わる
        keep = []
        for m in inflight:
            r = rng.random()
            if r < 0.2: continue       # 落ちた
            if r < 0.4: keep.append(m); continue  # まだ届かない
            total += m                 # 不具合: 2 回届いたものも足してしまう
            received.add(m)
            if rng.random() < 0.995: acked.add(m)   # 確認がまれに落ちる
        inflight = keep
        if len(acked) == n and not inflight: break
    return total, sum(range(1, n + 1))

if __name__ == "__main__":
    bad = [s for s in range(1000) if run(s)[0] != run(s)[1]]
    print("失敗したシード（0〜999 のうち）:", len(bad), "個、最初は", bad[:5])
    s = bad[0]
    print(f"シード {s} を 3 回走らせる:", [run(s) for _ in range(3)])
    ok = [s for s in range(1000) if s not in bad][0]
    print(f"シード {ok}（通る）を 3 回:", [run(ok) for _ in range(3)])
