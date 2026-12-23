"""Finite author checks. Use Python 3.10+ without -O. No Lean compilation here."""
from io import StringIO
from math import isqrt, isclose
import re

from check_review10 import root, require, run
from noise11.indexed import analyze


def digits():
    def unsigned(raw):
        return sum(1 << i for i, v in enumerate(raw.split(",")) if v == "true")
    values = {}
    pattern = r"^def (\w+) : Signed := \(\[([a-z,]*)\],\[([a-z,]*)\]\)$"
    for src in (root / "cert11").glob("*.lean"):
        for name, pos, neg in re.findall(pattern, src.read_text(), re.M):
            require(name not in values, name)
            values[name] = unsigned(pos) - unsigned(neg)
    s = 1 << 60
    ll = 1 << 50
    require(values["base"] == s and values["d50"] == ll, "scales")
    for seq, initial, upper, goal in (
        ("px", 3*s//4, 3*s//4, 259017164862312),
        ("bx", isqrt(7*(s//2)**2)-3*s//4, isqrt(7*(s//2)**2)-3*s//4+1, 344331476583604)):
        l, h = initial, upper
        signs = []
        for i in range(50, -1, -1):
            tag = f"{seq}{i}"
            require((l,h) == (values[tag+"L"], values[tag+"H"]), tag)
            if i:
                require(l>0 or h<0, "sign")
                signs.append(h<0)
                if h<0:
                    l,h = -h,-l
                l,h = (2*l*l)//s-s, -((-2*h*h)//s)-s
        a, b = 0, 1
        for i, negative in enumerate(reversed(signs), 1):
            if negative:
                a, b = (1<<i)-b, (1<<i)-a
            tag = f"{seq}{i}"
            if tag+"a" in values:
                require((values[tag+"a"],values[tag+"b"]) == (a,b), tag+" angle")
        require((a,b)==(goal,goal+1), seq)
    require(values["decimalScale"] == 10**12, "decimal scale")
    for lag, turn, low, high in ((100,23,29406154620,29406154621),(752,173,1592274292,1592274298)):
        require([values[f"{name}{lag}"] for name in ("w","lower","upper")] == [turn,low,high],lag)
        for key, add in (("lo",0),("hi",1)):
            require(values[f"{key}{lag}"] == lag*(259017164862312+add)-turn*ll, key)
    print("Two 50-step angular enclosures, turns, shifts and decimal endpoints checked",flush=True)


def indexed():
    def count(s):
        return analyze(StringIO("run,trial,A,B\n"+s))
    require(count("a,1,0,1\na,101,1,0\na,753,1,0\n")=={l:[1,1,1,1] for l in (100,752)}, "two gaps")
    require(count("a,1,0,1\nb,101,1,0\n")[100]==[0]*4, "run boundary")
    require(count("a,1,0,0\na,2,1,1\na,101,1,1\na,102,0,0\n")[100]==[2,1,1,0], "00 and 11")
    for wrong in ("", "a,1,0,1\na,1,1,0\n", "a,1,0,1\nb,2,1,0\na,101,0,0\n", "a,1,0,-1\n"):
        try:
            count(wrong)
        except ValueError:
            continue
        raise RuntimeError("invalid input accepted")
    raw=run("noise11/indexed.py","heralds/synthetic.csv",capture=True)
    require(raw == (root/"noise11/indexed.log").read_bytes(), "gapped analysis log")
    with (root/"heralds/synthetic.csv").open(newline="") as sample:
        data = analyze(sample)
    require([(r[0],r[3]) for r in data.values()]==[(5899,42),(5247,3)],"eligible")
    print("Known-index count and negative controls checked",flush=True)


def scenarios():
    result = run("noise11/sensitivity.py",capture=True).decode().split()
    reference = (root/"noise11/sensitivity.log").read_text().split()
    require(len(result)==len(reference), "scenario output length")
    for x,y in zip(result,reference):
        if x!=y:
            require(isclose(float(x),float(y),rel_tol=1e-10,abs_tol=1e-8),(x,y))
    print("Noise and clock scenarios checked",flush=True)


if __name__ == "__main__":
    digits()
    indexed()
    scenarios()
    run("check_review10.py")
