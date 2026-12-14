from fractions import Fraction


def eliminate(n, edges, z, order):
    M = [[z if i == j else Fraction(0) for j in range(n)] for i in range(n)]
    for i, j in edges:
        M[i][i] += 1
        M[j][j] += 1
        M[i][j] -= 1
        M[j][i] -= 1
    retained = list(range(n))
    for k in order:
        retained.remove(k)
        assert M[k][k] > 0
        for i in retained:
            for j in retained:
                M[i][j] -= M[i][k] * M[k][j] / M[k][k]
    return [[M[i][j] for j in retained] for i in retained]


path = [(0, 2), (1, 2)]
pendant = path + [(2, 3)]
samples = sorted({Fraction(p, q) for p in range(65) for q in range(1, 33)})
for z in samples:
    A = eliminate(3, path, z, [2])
    B = eliminate(4, pendant, z, [2, 3])
    assert B == eliminate(4, pendant, z, [3, 2])
    d = 1 / (2 + z) - 1 / (2 + z + z / (1 + z))
    diff = [[B[i][j] - A[i][j] for j in range(2)] for i in range(2)]
    assert diff == [[d, d], [d, d]]
    assert (d > 0) == (z > 0)
print(f"{len(samples)} exact rational resolvents; 3 elimination runs per parameter")
