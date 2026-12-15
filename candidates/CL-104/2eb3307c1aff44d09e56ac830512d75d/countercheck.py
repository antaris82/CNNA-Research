#!/usr/bin/env python3
"""CL-104 independent countercheck (Claude).

Independent finite model of the bridge outlet, built from the abstract transport arrows only
(not from the Lean proofs): orthonormal basis u (third-child bank, age 0), u2 (a second mode of
the same bank), v_0..v_M (outlet ladder), w_0..w_M (inlet ladder).  The lateral transport L is
the permutation w0->v0, v_j->v_{j+1}, w_{j+1}->w_j, fixing u and u2 (closed cyclically at the far
end, which no tested orbit reaches).  H0 flips v0, H1 reflects along s*u - c*v0, F = L H1 H0.
Scalar identities are checked exactly with sympy; vector identities in float64 (tol 1e-11).
"""
import sys
import numpy as np
import sympy as sp

TOL = 1e-11
fails = []
checks = 0


def ok(cond, msg):
    global checks
    checks += 1
    if not cond:
        fails.append(msg)


def scalar_checks(P):
    lam = sp.Rational(P - 1, P**3)
    c = 2 * lam - 1
    s = sp.sqrt(1 - c**2)
    a = sp.expand(c**2 - s**2)
    beta = sp.simplify(2 * s * c)
    ok(sp.simplify(a - (1 - 8 * lam * (1 - lam))) == 0, f"P={P}: a closed form")
    ok(sp.simplify(beta**2 - 16 * lam * (1 - lam) * (1 - 2 * lam)**2) == 0, f"P={P}: beta^2 closed form")
    ok(sp.simplify(beta**2 + a**2 - 1) == 0, f"P={P}: beta^2 + a^2 = 1")
    ok(lam <= sp.Rational(1, 4) and lam > 0, f"P={P}: 0 < lambda <= 1/4")
    ok(beta != 0, f"P={P}: beta != 0")
    ok(sp.simplify(1 - beta**2 - (1 - 8 * lam * (1 - lam))**2) == 0, f"P={P}: 1 - beta^2 = aQ^2")
    return float(c), float(s), float(a), float(beta), lam


def foil_chart_checks(P, c, s, a, beta):
    # Part A: actual two-tick on the (base, dark) chart is the rotation q^2.
    q = np.array([[c, -s], [s, c]])
    V2 = q @ q
    ok(np.allclose(V2, [[a, -beta], [beta, a]], atol=TOL), f"P={P}: V^2 = rot(a,beta)")
    Cb = np.diag([1.0, 0.0])
    ok(np.allclose(Cb @ V2 @ Cb, a * Cb, atol=TOL), f"P={P}: C V C = a C")
    ok(np.allclose(Cb @ V2 @ V2 @ Cb - (Cb @ V2 @ Cb) @ (Cb @ V2 @ Cb), -beta**2 * Cb, atol=TOL),
       f"P={P}: final-read contrast -beta^2")
    dark = np.array([0.0, 1.0])
    ok(np.allclose(Cb @ dark, 0) and abs((Cb @ V2 @ dark)[0] + beta) < TOL, f"P={P}: return witness")


def model(c, s, M):
    n = 2 + 2 * (M + 1)
    iu, iu2 = 0, 1
    iv = lambda j: 2 + j
    iw = lambda j: 2 + (M + 1) + j
    e = np.eye(n)
    Lm = np.zeros((n, n))
    Lm[iu, iu] = 1
    Lm[iu2, iu2] = 1
    Lm[iv(0), iw(0)] = 1
    for j in range(M):
        Lm[iv(j + 1), iv(j)] = 1
        Lm[iw(j), iw(j + 1)] = 1
    Lm[iw(M), iv(M)] = 1  # cyclic closure far away
    n0 = e[iv(0)]
    n1 = s * e[iu] - c * e[iv(0)]
    H0 = np.eye(n) - 2 * np.outer(n0, n0)
    H1 = np.eye(n) - 2 * np.outer(n1, n1)
    F = Lm @ H1 @ H0
    Finv = H0 @ H1 @ Lm.T
    Cut = np.zeros((n, n))
    Cut[iu, iu] = 1
    Cut[iu2, iu2] = 1
    return F, Finv, Cut, e, iu, iu2, iv, iw


def outlet_checks(P, c, s, a, beta, M=80, N=25):
    F, Finv, Cut, e, iu, iu2, iv, iw = model(c, s, M)
    u = e[iu]
    n = F.shape[0]
    ok(np.allclose(F.T @ F, np.eye(n), atol=TOL), f"P={P}: F orthogonal")
    ok(np.allclose(Finv @ F, np.eye(n), atol=TOL) and np.allclose(F @ Finv, np.eye(n), atol=TOL),
       f"P={P}: global inverse")
    ok(np.allclose(F @ u, a * u + beta * e[iv(1)], atol=TOL), f"P={P}: F u = a u + beta v1")
    ok(np.allclose(F @ e[iv(0)], -beta * u + a * e[iv(1)], atol=TOL), f"P={P}: F v0")
    for j in range(1, 10):
        ok(np.allclose(F @ e[iv(j)], e[iv(j + 1)], atol=TOL), f"P={P}: F v{j}")
    ok(np.allclose(F @ e[iw(0)], e[iv(0)], atol=TOL), f"P={P}: F w0 = v0")
    for j in range(0, 10):
        ok(np.allclose(F @ e[iw(j + 1)], e[iw(j)], atol=TOL), f"P={P}: F w{j+1}")
    x = u.copy()
    for k in range(N + 1):
        tail = sum((beta * a**(k - j) * e[iv(j)] for j in range(1, k + 1)), np.zeros(n))
        ok(np.allclose(x, a**k * u + tail, atol=TOL), f"P={P}: orbit n={k}")
        ok(abs(tail @ tail - (1 - a**(2 * k))) < TOL, f"P={P}: tail energy n={k}")
        ok(abs(u @ x - a**k) < TOL, f"P={P}: autocorr fwd n={k}")
        ok(np.allclose(Cut @ x, a**k * u, atol=TOL), f"P={P}: cut orbit n={k}")
        x = F @ x
    y = u.copy()
    for k in range(N + 1):
        ok(abs(u @ y - a**k) < TOL, f"P={P}: autocorr bwd n={k}")
        y = Finv @ y
    rng = np.random.default_rng(P)
    for _ in range(5):
        yv = sum(rng.normal() * e[iv(j)] for j in range(1, 15)) + rng.normal() * e[iu2]
        cy = Cut @ yv
        z = yv.copy()
        for m in range(30):
            ok(np.allclose(Cut @ z, cy, atol=TOL) and abs(u @ z) < TOL, f"P={P}: no-return m={m}")
            z = F @ z
    ok(np.allclose(Cut @ e[iv(0)], 0) and np.allclose(Cut @ F @ e[iv(0)], -beta * u, atol=TOL),
       f"P={P}: incoming counterexample")
    ok(np.allclose(Cut @ e[iw(0)], 0) and np.allclose(Cut @ F @ F @ e[iw(0)], -beta * u, atol=TOL),
       f"P={P}: inlet counterexample")
    ej = {}
    for j in range(-N - 1, N + 2):
        Mx = np.linalg.matrix_power(F if j >= 0 else Finv, abs(j))
        ej[j] = Mx @ e[iv(1)]
    G = np.array([[ej[i] @ ej[j] for j in range(-N - 1, N + 2)] for i in range(-N - 1, N + 2)])
    ok(np.allclose(G, np.eye(2 * N + 3), atol=TOL), f"P={P}: integer Gram")
    ok(np.allclose(beta * e[iv(1)], F @ u - a * u, atol=TOL), f"P={P}: v1 generated")
    for Nn in range(0, N):
        rem = a**Nn * (np.linalg.matrix_power(Finv, Nn) @ u)
        recon = sum((beta * a**m * ej[-(m + 1)] for m in range(Nn)), np.zeros(n))
        ok(np.allclose(u, recon + rem, atol=TOL), f"P={P}: reconstruction N={Nn}")
        ok(abs(rem @ rem - a**(2 * Nn)) < TOL, f"P={P}: remainder energy N={Nn}")
        ok(rem @ rem * (1 + Nn * beta**2) <= 1 + TOL, f"P={P}: Bernoulli N={Nn}")


def main():
    for P in (2, 3, 4, 5, 7, 11):
        c, s, a, beta, lam = scalar_checks(P)
        foil_chart_checks(P, c, s, a, beta)
        outlet_checks(P, c, s, a, beta)
    print(f"checks={checks} failures={len(fails)}")
    for f in fails[:20]:
        print("FAIL", f)
    return 1 if fails else 0


if __name__ == "__main__":
    sys.exit(main())
