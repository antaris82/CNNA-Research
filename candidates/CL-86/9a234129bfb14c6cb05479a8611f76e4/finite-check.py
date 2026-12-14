from fractions import Fraction as Q


def clean(a):
    return {k: x for k, x in a.items() if x}


def shift(a, n):
    return {(k + n, j) if k >= 0 else (k, j): v for (k, j), v in a.items()}


def back(a, n):
    return {(k - n, j) if k >= 0 else (k, j): v
            for (k, j), v in a.items() if k < 0 or k >= n}


def add(a, b, m=1):
    return clean({k: a.get(k, 0) + m * b.get(k, 0) for k in a.keys() | b.keys()})


def defect(a, n):
    return add(a, shift(back(a, n), n), -1)


def dot(a, b):
    return sum(a[k] * b[k] for k in a.keys() & b.keys())


count = 0
for n in range(25):
    for p in range(12):
        u = clean({(k, j): Q(((p + 1) * (5*k + j + 2)) % 19 - 9, (k + 4)*(j + 1))
                   for k in range(-2, 35) for j in range(2)})
        terms = [shift(defect(back(u, k), 1), k) for k in range(n)]
        total = {}
        for term in terms:
            total = add(total, term)
        assert defect(u, n) == total
        assert all(dot(x, y) == 0 for i, x in enumerate(terms) for y in terms[i+1:])
        assert defect(defect(u, n), n) == defect(u, n)
        assert all(0 <= k < n for k, j in defect(u, n))
        count += 1
    for k in range(-2, 35):
        for j in range(2):
            e = {(k, j): Q(1)}
            assert defect(e, n) == (e if 0 <= k < n else {})
print(f'{count} exact Fraction fixtures (n=0 through 24); shift with two coordinates and fixed residual control; telescoping, term orthogonality, idempotence and unit supports verified. This is a comparator, not evidence for the native carrier identification.')
