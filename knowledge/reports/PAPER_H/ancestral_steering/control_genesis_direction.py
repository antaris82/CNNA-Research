import json
import math
import numpy as np


def matchings(xs, cyclic=False):
    if not xs:
        yield {}
        return
    n = xs[0]
    for m in xs[1:]:
        if abs(m - n) == 1 or (cyclic and abs(m - n) == cyclic - 1):
            remain = tuple(x for x in xs if x not in (n, m))
            for p in matchings(remain, cyclic):
                yield {**p, n: m, m: n}


counts = {}
for n in range(2, 19, 2):
    paths = list(matchings(tuple(range(n))))
    assert len(paths) == 1
    cycles = list(matchings(tuple(range(n)), n))
    assert len(cycles) == (1 if n == 2 else 2)
    if n > 2:
        for p in cycles:
            assert any(p[(k + 1) % n] != (p[k] + 1) % n for k in range(n))
    counts[n] = [len(paths), len(cycles)]

results = []
for n in [8, 16, 32, 64, 128, 256]:
    T = np.roll(np.eye(n), 1, axis=0)
    K = T - T.T
    z, U = np.linalg.eigh(1j * K)
    signs = np.where(np.abs(z) < 1e-10, 0, np.sign(z))
    J = ((U * (-1j * signs)) @ U.conj().T)
    Q = (U * (signs != 0)) @ U.conj().T
    H = (U * np.abs(z)) @ U.conj().T
    theta = 2 * np.pi * np.arange(n) / n
    s = np.where(np.abs(np.sin(theta)) < 1e-10, 0, np.sign(np.sin(theta)))
    forward = np.mean(s * np.sin(theta))
    errors = [
        np.max(np.abs(J.imag)),
        np.max(np.abs(J + J.T)),
        np.max(np.abs(J @ J + Q)),
        np.max(np.abs(J @ H - K)),
        np.max(np.abs(J @ T - T @ J)),
        abs(J[1, 0].real - forward),
        np.max(np.abs(np.diag(Q) - (1 - 2/n))),
    ]
    assert max(errors) < 1e-10
    results.append({"cycle": n, "zero_modes": int(np.sum(signs == 0)), "forward": float(forward),
                    "abs_error_to_2_over_pi": abs(forward - 2/math.pi),
                    "matrix_error": float(max(errors))})
assert all(a["abs_error_to_2_over_pi"] > b["abs_error_to_2_over_pi"] for a,b in zip(results, results[1:]))

J2 = np.array([[0, -1], [1, 0]])
J0 = np.kron(J2, np.eye(2))
Jbirth = np.kron(np.eye(2), J2)
assert np.array_equal(J0 @ Jbirth, Jbirth @ J0)
assert np.array_equal(J0 @ J0, -np.eye(4))
assert np.array_equal(Jbirth @ Jbirth, -np.eye(4))
assert J0[1,0] == 0 and Jbirth[1,0] == 1
P = J0 @ Jbirth
assert np.array_equal(P.T,P) and np.array_equal(P @ P,np.eye(4))
polar = []
for eta in [-1/7, 1/7]:
    B = np.array([[1+1/7, -1j*eta], [1j*eta, 1-1/7]])
    G = np.kron(np.eye(2), B)
    K = J0 @ G
    assert np.min(np.linalg.eigvalsh(G)) > 0
    assert np.max(np.abs(K.conj().T @ K - G @ G)) < 1e-12
    assert np.max(np.abs(K @ np.linalg.inv(G) - J0)) < 1e-12
    polar.append({"eta": eta, "min_rate": float(np.min(np.linalg.eigvalsh(G))),
                  "common_polar_error": float(np.max(np.abs(K @ np.linalg.inv(G) - J0)))})
print(json.dumps({"scope": "finite comparison checks only, no infinite limit or kernel certificate",
                  "matching_counts_path_cycle": counts, "cyclic_polar": results,
                  "distinct_tensor_orientations": "PASS", "same_polar_opposite_steering": polar}, indent=2))
