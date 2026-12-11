"""writeskew.qnt と WriteSkew.lean に同じ変異を入れ、Quint（TLC で全部の状態）と Lean（証明が通るか）で調べる。

使い方: python3 run.py   （npm install で Quint 0.35.0、Java 21、lean 4.36.0 が要る）
Lean は WriteSkew.lean の 5 本と、それを import する Serializable.lean の 3 本・Dsg.lean の 3 本（2026-12-12 に足した）を見る。
結果は results.md に書く。
"""
import subprocess
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
QNT = (HERE / "writeskew.qnt").read_text()
LEAN = (HERE / "WriteSkew.lean").read_text()
SER = (HERE / "Serializable.lean").read_text()  # WriteSkew を import する。変異は WriteSkew の側にだけ入れる
DSG = (HERE / "Dsg.lean").read_text()  # 同じく WriteSkew を import する
QUINT = HERE / "node_modules" / ".bin" / "quint"


def rep(src, old, new):
    assert src.count(old) == 1, old
    return src.replace(old, new, 1)


MUTANTS = [
    ("変異なし", QNT, LEAN),
    (
        "ser も書く値だけを調べる（SI と同じ検査）",
        rep(QNT, 'if (POLICY == "SER") KEYS else writeSet(t)', "writeSet(t)"),
        rep(LEAN, "  | .ser => true\n  | _ => writeSet p app t k", "  | _ => writeSet p app t k"),
    ),
    (
        "写しで決まりを確かめずに引く",
        rep(QNT, "val wants = sum(tx.snap) - AMOUNT > 0", "val wants = true"),
        rep(LEAN, "      (hw : sum (s.txs t).snap - app.amount t > 0) :\n      Step p app s\n        { store",
            "      (hw : True) :\n      Step p app s\n        { store"),
    ),
    (
        "格上げした値の番号を進めず、受け持ちだけを調べる",
        rep(rep(QNT, "lastWrite' = KEYS.mapBy(j => if (writeSet(t).contains(j))", "lastWrite' = KEYS.mapBy(j => if (j == k)"),
            'if (POLICY == "SER") KEYS else writeSet(t)', 'if (POLICY == "SER") KEYS else Set(target(t))'),
        rep(rep(LEAN, "lastWrite := fun j => if writeSet p app t j = true then", "lastWrite := fun j => if j = app.target t then"),
            "  | .ser => true\n  | _ => writeSet p app t k", "  | .ser => true\n  | _ => k == app.target t"),
    ),
    (
        "si で何も調べない",
        rep(QNT, 'if (POLICY == "SER") KEYS else writeSet(t)',
            'if (POLICY == "SER") KEYS else if (POLICY == "SI") Set() else writeSet(t)'),
        rep(LEAN, "  | .ser => true\n  | _ => writeSet p app t k", "  | .ser => true\n  | .si => false\n  | _ => writeSet p app t k"),
    ),
]

CHECKS = [(m, i) for m in ["si", "ser", "promote", "si3", "ser3", "promote3"] for i in ["sumPositive", "noLostUpdate"]]
LEAN_THMS = ["no_lost_update", "ser_safe", "promote_safe", "si_write_skew", "ser_can_write",
             "ser_serializable", "promote_serializable", "si_not_serializable",
             "ser_dsg_acyclic", "promote_dsg_acyclic", "si_dsg_cycle"]


def run_quint(src, main, inv):
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "writeskew.qnt"
        p.write_text(src)
        t = time.time()
        r = subprocess.run([str(QUINT), "verify", "--backend=tlc", f"--main={main}", f"--invariant={inv}", str(p)],
                           capture_output=True, text=True, timeout=600)
        out = r.stdout + r.stderr
        dt = time.time() - t
        if "[ok] No violation found" in out:
            return f"通る（{dt:.0f} 秒）"
        if "[violation]" in out:
            return f"反例（{dt:.0f} 秒）"
        return "エラー: " + out.strip().splitlines()[-1]


def run_lean(src):
    with tempfile.TemporaryDirectory() as d:
        p = Path(d) / "WriteSkew.lean"
        p.write_text(src)
        # 変異を入れた WriteSkew.lean は証明が通らず .olean ができないので、import をやめて 3 つを 1 つのファイルにつなぐ
        # （証明が通らない所は sorry 扱いで先に進むので、後ろのファイルの定理も調べられる）
        whole = src + "\n" + SER.replace("import WriteSkew\n", "") + "\n" + DSG.replace("import WriteSkew\n", "")
        p.write_text(whole)
        r = subprocess.run(["lean", str(p)], capture_output=True, text=True, timeout=600)
        out = r.stdout + r.stderr
        res = {}
        for th in LEAN_THMS:
            line = next((l for l in out.splitlines() if l.startswith(f"'{th}' depends on axioms")), None)
            if line is None:
                res[th] = "エラー"
            elif "sorryAx" in line:
                res[th] = "通らない"
            else:
                res[th] = "通る"
        errs = [l for l in out.splitlines() if ": error:" in l]
        return res, errs


rows = []
for name, q, l in MUTANTS:
    qres = [run_quint(q, m, i) for m, i in CHECKS]
    lres, errs = run_lean(l)
    rows.append((name, qres, lres, errs))
    print(name, qres, lres, errs[:2], flush=True)

with open(HERE / "results.md", "w") as f:
    f.write("# write skew の変異（run.py の出力）\n\n")
    f.write("Quint 0.35.0（quint verify --backend=tlc で全部の状態）と Lean 4.36.0（定理が sorry なしで通るか）。"
            "sumPositive は x + y > 0、noLostUpdate は引いた量が全部残ること\n\n")
    f.write("| 変異 | " + " | ".join(f"Quint {m} {i}" for m, i in CHECKS) + " | " + " | ".join(f"Lean {t}" for t in LEAN_THMS) + " |\n")
    f.write("|---" * (1 + len(CHECKS) + len(LEAN_THMS)) + "|\n")
    for name, qres, lres, _ in rows:
        f.write(f"| {name} | " + " | ".join(qres) + " | " + " | ".join(lres[t] for t in LEAN_THMS) + " |\n")
    f.write("\nLean のエラーの最初の行\n\n")
    for name, _, _, errs in rows:
        f.write(f"- {name}: " + ("（なし）" if not errs else errs[0].split(": error: ", 1)[1][:200].replace("\n", " ")) + "\n")
