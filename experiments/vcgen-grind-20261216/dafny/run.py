"""繰り返し自乗法を Dafny に掛け、出力を results.txt に残す。
使い方（repo の根で）: python3 experiments/vcgen-grind-20261216/dafny/run.py
Dafny と Z3 は experiments/dafny-tictactoe/ の .dotnet/・.tools/dafny・.venv/bin/z3 に入れたものを使う
（道具そのものは repo に入っていない）。そこに無ければ PATH の dafny を使う。"""
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
TTT = HERE.parents[1] / "dafny-tictactoe"
ENV = {**os.environ, "DOTNET_ROOT": str(TTT / ".dotnet"), "DOTNET_CLI_TELEMETRY_OPTOUT": "1"}
LOCAL = (TTT / ".tools" / "dafny").exists()
DAFNY = str(TTT / ".tools" / "dafny") if LOCAL else "dafny"
Z3 = ["--solver-path", str(TTT / ".venv" / "bin" / "z3")] if LOCAL else []


def run(cmd):
    p = subprocess.run(cmd, cwd=HERE, env=ENV, capture_output=True, text=True)
    body = "\n".join(l for l in (p.stdout + p.stderr).splitlines() if l.strip())
    return f"{body}\n（終了コード {p.returncode}）\n"


def main():
    names = sys.argv[1:] or sorted(p.stem for p in HERE.glob("*.dfy"))
    parts = [run([DAFNY, "--version"]).splitlines()[0] + "\n"]
    for name in names:
        parts.append(f"===== dafny verify {name}.dfy\n" + run([DAFNY, "verify", *Z3, f"{name}.dfy"]))
    out = "\n".join(parts)
    if not sys.argv[1:]:
        (HERE / "results.txt").write_text(out)
    print(out)


if __name__ == "__main__":
    main()
