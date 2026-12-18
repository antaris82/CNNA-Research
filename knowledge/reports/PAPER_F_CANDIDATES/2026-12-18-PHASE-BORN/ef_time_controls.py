"""Numerische und rationale Kontrollen der Vergleichsmodelle E/F. Python 3, NumPy."""
from fractions import Fraction as Q
import math
import numpy as np


def exact_checks():
    n = 0
    for p in (2, 3, 5, 11, 64):
        lam = Q(p-1, p**3)
        c = 1 - 8*lam*(1-lam)
        d = 1 - c*c
        assert 0 < d <= Q(16, p*p)
        x, y = Q(1), Q(0)
        residue = Q(3, 17)
        count = 0
        total = Q(0)
        for j in range(90):
            assert x*x+d*y*y == 1
            X, Y = c*x-d*y, x+c*y
            change = d*(Y*Y-y*y)
            assert change == d*(2*c*x*y+x*x-d*y*y)
            assert change**2 <= d
            assert d*x*x*y*y + (x*x-Q(1, 2))**2 == Q(1, 4)
            assert (1-c**(2*j))+d*c**(2*j) == 1-c**(2*j+2)
            v = max(Q(0), change)*Q(p, 4)
            total += v
            residue += v
            step = int(residue)
            assert step in (0, 1)
            count += step
            residue -= step
            assert count+residue == total+Q(3, 17)
            assert abs(total-count) < 1
            x, y = X, Y
            n += 1
    print("Rationale Doppelschritte, Pythagoras, Uhr und Rest", n)
    x, y = Q(1), Q(0)
    spent = Q(0)
    for _ in range(8):
        X, Y = -3*x/4+7*y/32, -2*x-3*y/4
        assert X*X+7*Y*Y/64 == 1
        spent += max(Q(0),7*(y*y-Y*Y)/64)
        x, y = X, Y
    assert spent == Q(413245,262144)
    print("Kumulierte positive Abgabe einer zyklischen Reserve", spent)
    g = lambda v: v*v/(v*v+(1-v)**2)
    for transform in (lambda x: x, g):
        for row in ([1,Q(1,4),Q(1,4)], [0,Q(3,4),Q(3,4)]):
            r, s = Q(1,40), Q(39,40)
            counts = [0,0]
            for a in row*20:
                v = transform(Q(a))
                r, s = r+v, s+1-v
                i, j = int(r), int(s)
                assert i+j == 1
                r, s = r-i, s-j
                counts[0] += i
                counts[1] += j
            assert (r,s) == (Q(1,40),Q(39,40))
            expected = 30 if transform is not g else (24 if row[0] else 36)
            assert counts == [expected,60-expected]
            print("Dreiergruppe", row[0], counts)


def timing(p):
    h = 4*math.asin(math.sqrt((p-1)/p**3))
    n = math.floor(math.pi*p*p/8)
    j = np.arange(n, dtype=float)
    u = (2*j+1)*h
    d = np.maximum(0, np.sin((j+1)*h)**2-np.sin(j*h)**2)
    assert np.max(np.abs(d-np.maximum(0,math.sin(h)*np.sin(u)))) < 1e-10
    cumulative = np.cumsum(d)
    def clock(q, seed):
        k = np.diff(np.floor(cumulative/q+seed), prepend=0)
        assert np.all((k==0)|(k==1))
        assert abs(k.sum()-cumulative[-1]/q) < 1
        return k
    def a_rate(weight, beta):
        return float(weight[np.sin(u-beta)>0].sum()/weight.sum())
    fine = clock(4/p, 0.3)
    # Erst nach der Kontrastentscheidung getrennt zählen.
    selected = np.sin(u-math.pi/3)>0
    na, nb = (math.floor(d[mask].sum()+0.3) for mask in (selected, ~selected))
    if p == 1024:
        print("Zwei nachgeschaltete Einheitszähler",na,nb)
    slip = 4*(math.asin(1/p)-math.asin(math.sqrt(1-2/p)/p))
    values = (a_rate(d,math.pi/3), a_rate(fine,math.pi/3),
              a_rate(clock(1,0.3),math.pi/3), a_rate(clock(1,0.9),math.pi/3),
              a_rate(fine, 2*slip*j))
    if p == 1024:
        assert max(abs(value-target) for value,target in zip(values,(.75,.75,1,0,.5))) < 0.003
    print(f"{p:5d} {n:8d} {int(fine.sum()):8d}",*(f"{v:.8f}" for v in values))
    lam = (p-1)/p**3
    s = (1-8*lam*(1-lam))**2
    moment = lambda w: (1-s)/(1-s*np.exp(2j*w))
    return [(1+moment(w).imag)/2 for w in (-h,slip)]


def phase_laws():
    u = (np.arange(240000)+0.5)*math.pi/240000
    w = np.sin(u)
    step = lambda x: (x>0).astype(float)
    smooth = lambda x: np.maximum(x,0.)
    trials = [("Zuwachs und Stufe", w, step),
              ("Gleiche Takte und Stufe im Anstieg", np.ones_like(w), step),
              ("Zuwachs und Rampe", w, smooth),
              ("Gleiche Takte und Rampe im Anstieg", np.ones_like(w), smooth)]
    ref = []
    for name,g,k in trials:
        def rates(beta):
            s = np.sin(u-beta)
            return (np.mean(g*k(s)),np.mean(g*k(-s)))
        a,b = rates(math.pi/3)
        print(name, "A-Anteil %.9f, Gesamtrate relativ zur Achse %.9f" %
              (a/(a+b),(a+b)/sum(rates(0))))
        ref.append(a/(a+b))
        if g is w:
            x,y = rates(0)
            for beta in np.arange(25)*math.pi/12:
                l,r = rates(beta)
                assert abs(l-r-(x-y)*math.cos(beta)) < 1e-9
    assert np.allclose(ref, [.75, 2/3, .848191567, .75], rtol=0, atol=1e-8)
    for beta in np.arange(25)*math.pi/12:
        s = np.sin(u-beta)
        l = np.mean(w*step(s))/np.mean(w)
        assert abs(l-math.cos(beta/2)**2)<1e-9
    for f in (w, np.abs(np.cos(u))):
        print("Frühe Gesamtaktivität bei Balance", float(f[u<math.pi/4].sum()/f.sum()))
    print("Kontrast und Born-Kurve auf 25 Phasen geprüft")


if __name__ == "__main__":
    exact_checks()
    phase_laws()
    print("P, Doppeltakte, feine Auslösungen, anteilige Masse, feine Uhr, Einheit 0.3, Einheit 0.9, Achse mit Drift")
    for p in (16,64,256,1024):
        means = timing(p)
    print("CL-104, schnell und langsam bei P=1024", *means)
    assert abs(means[0]-.5)<.002 and abs(means[1]-.7)<.002
