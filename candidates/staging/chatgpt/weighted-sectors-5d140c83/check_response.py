from fractions import Fraction as F
import json


def laplacian(n, m):
    size = 2 + n + m
    a = [[F(0) for _ in range(size)] for _ in range(size)]
    edges = [(0, 1)] + [(0, k) for k in range(2, n + 2)] + [(1, k) for k in range(2 + n, size)]
    assert len(set(edges)) == size - 1
    for i, j in edges:
        a[i][i] += 1
        a[j][j] += 1
        a[i][j] -= 1
        a[j][i] -= 1
    return a


def remove(a, k):
    assert a[k][k] > 0
    rest = [i for i in range(len(a)) if i != k]
    return [[a[i][j] - a[i][k] * a[k][j] / a[k][k] for j in rest] for i in rest]


def coordinate(a, u, i):
    return -sum(x * y for j, (x, y) in enumerate(zip(a[i], u)) if i != j) / a[i][i]


def current(a, u, i):
    return sum(x * y for x, y in zip(a[i], u))


def check():
    count = 0
    steps = 0
    columns = 0
    for n in range(1, 10):
        for m in range(2, 11):
            a = laplacian(n, m)
            s = remove(a, 1)
            t = remove(s, 0)
            assert t == remove(remove(a, 0), 0)
            assert a[-1][-2] == 0
            assert s[-1][-2] == s[0][-2] == s[0][-1] == -F(1, m + 1)
            assert all(sum(row) == 0 for row in t)
            det = n * m + n + m
            for i, row in enumerate(t):
                for j, x in enumerate(row):
                    w = n + 1 if min(i, j) >= n else m + 1 if max(i, j) < n else 1
                    assert x == int(i == j) - F(w, det)
                columns += 1
            q = F(1, (n + 1) * (m + 1))
            end = -t[-1][-2]
            cf = s[-1][-2] / s[-1][-1]
            cj = t[-1][-2] / t[-1][-1]
            assert -1 < cj < cf < 0
            assert t[-1][-1] - t[-1][-2] == s[-1][-1] - s[-1][-2] == 1
            u = [F(0)] * len(a)
            u[-1] = F(1)
            u[1] = coordinate(a, u, 1)
            assert u[1] == -s[-1][-2]
            assert current(a, u, -2) == -u[1]
            for _ in range(18):
                prev = u[1]
                u[0] = coordinate(a, u, 0)
                assert current(a, u, 0) == 0
                u[1] = coordinate(a, u, 1)
                assert current(a, u, 1) == 0
                assert current(a, u, 0) != 0
                assert prev < u[1] < end
                assert end - u[1] == q * (end - prev)
                assert cj < current(a, u, -2) / current(a, u, -1) < -prev / (1 - prev)
                steps += 1
            if (n, m) == (2, 2):
                assert (-s[-1][-2], end, cf, cj, q) == (F(1, 3), F(3, 8), -F(1, 2), -F(3, 5), F(1, 9))
            count += 1
    print(json.dumps(dict(cases=count, boundary_columns=columns, return_steps=steps, exact=True)))


if __name__ == "__main__":
    check()
