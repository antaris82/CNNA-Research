from fractions import Fraction as Q
import random


def solve(rows, rhs):
    matrix = [list(map(Q, row)) + [Q(value)] for row, value in zip(rows, rhs)]
    for i in range(len(matrix)):
        pivot_row = next(k for k in range(i, len(matrix)) if matrix[k][i])
        matrix[i], matrix[pivot_row] = matrix[pivot_row], matrix[i]
        pivot = matrix[i][i]
        matrix[i] = [value / pivot for value in matrix[i]]
        for k, row in enumerate(matrix):
            if k != i and row[i]:
                factor = row[i]
                matrix[k] = [a - factor * b for a, b in zip(row, matrix[i])]
    return [row[-1] for row in matrix]


def adjacency(edges):
    adj = {}
    for x, y in edges:
        adj.setdefault(x, set()).add(y)
        adj.setdefault(y, set()).add(x)
    return adj


def harmonic(adj, fixed):
    free = [x for x in adj if x not in fixed]
    laplacian = [
        [len(adj[x]) if y == x else -int(y in adj[x]) for y in free]
        for x in free
    ]
    rhs = [sum(fixed.get(y, 0) for y in adj[x]) for x in free]
    return {**fixed, **dict(zip(free, solve(laplacian, rhs)))}


def energy(edges, potential):
    return sum((potential[x] - potential[y]) ** 2 for x, y in edges)


def distances(adj, start):
    distance = {start: 0}
    queue = [start]
    for v in queue:
        for x in adj[v]:
            if x not in distance:
                distance[x] = 1 + distance[v]
                queue.append(x)
    return distance


def hull(adj, terminals, distance):
    anchor = min(terminals)
    return {
        z for z in adj
        if any(distance[anchor][z] + distance[z][b] == distance[anchor][b]
               for b in terminals)
    }


def resistance(adj, edges, terminals, gate):
    if gate in terminals:
        return Q(0)
    fixed = {v: Q(0) for v in terminals}
    fixed[gate] = Q(1)
    return 1 / energy(edges, harmonic(adj, fixed))


rng = random.Random(20261228)
trials = 256
same_gates = 0
for _ in range(trials):
    size = rng.randrange(5, 15)
    edges = [(rng.randrange(v), v) for v in range(1, size)]
    adj = adjacency(edges)
    distance = {x: distances(adj, x) for x in adj}
    left, right = rng.choice(edges)
    branch = {right}
    queue = [right]
    for x in queue:
        for y in adj[x]:
            if y != left and y not in branch:
                branch.add(y)
                queue.append(y)
    sides = [sorted(adj.keys() - branch), sorted(branch)]
    a, b = [set(rng.sample(side, rng.randrange(1, min(4, len(side)) + 1)))
            for side in sides]
    terminals = a | b
    values = {x: Q(rng.randrange(-7, 8), rng.randrange(1, 5))
              for x in terminals}
    u = harmonic(adj, {x: values[x] for x in a})
    v = harmonic(adj, {x: values[x] for x in b})
    w = harmonic(adj, values)
    hull_a, hull_b = (hull(adj, side, distance) for side in (a, b))
    assert not hull_a & hull_b
    d, p, q = min((distance[p][q], p, q) for p in hull_a for q in hull_b)
    series = resistance(adj, edges, a, p) + d + resistance(adj, edges, b, q)
    separate = energy(edges, u) + energy(edges, v)
    total = energy(edges, w)
    assert total == separate + (u[p] - v[q]) ** 2 / series
    assert (total == separate) == (u[p] == v[q])
    same_gates += int(u[p] == v[q])

    anchor = min(terminals)
    grounded = sorted(terminals - {anchor})
    green = [
        [Q(distance[anchor][x] + distance[anchor][y] - distance[x][y], 2)
         for y in grounded]
        for x in grounded
    ]
    for i, y in enumerate(grounded):
        column = harmonic(adj, {x: Q(int(x == y)) for x in terminals})
        currents = [sum(column[x] - column[z] for z in adj[x]) for x in grounded]
        product = [sum(entry * current for entry, current in zip(row, currents))
                   for row in green]
        assert product == [int(k == i) for k in range(len(grounded))]

# The worked example in Appendix A.3. The path is p--z--q.
p, z, q = 2, 3, 4
edges = [(0, p), (1, p), (p, z), (z, q), (q, 5), (q, 6)]
adj = adjacency(edges)
a, b = {0, 1}, {5, 6}
left, right = {v: Q(0) for v in a}, {v: Q(1) for v in b}
assert energy(edges, harmonic(adj, left)) == 0
assert energy(edges, harmonic(adj, right)) == 0
assert distances(adj, p)[q] == 2
assert resistance(adj, edges, a, p) == resistance(adj, edges, b, q) == Q(1, 2)
u = harmonic(adj, left | right)
assert (u[p], u[z], u[q]) == (Q(1, 6), Q(1, 2), Q(5, 6))
assert energy(edges, u) == Q(1, 3)

for n, exact in [(0, Q(1, 2)), (1, Q(14, 3)), (10, Q(131, 12)), (100, Q(1301, 102))]:
    fixed = dict(enumerate(map(Q, [0, 1] + [3] * n), start=1))
    edges = [(0, leaf) for leaf in fixed]
    u = harmonic(adjacency(edges), fixed)
    full_restriction = fixed | {0: Q(3)}
    error = {v: u[v] - full_restriction[v] for v in u}
    assert energy(edges, u) == exact
    assert energy(edges, full_restriction) == 13
    assert 13 - exact == energy(edges, error) == Q(25, n + 2)


def path_angle_from_resistance(q, r, k):
    a = Q(q, (q - 1)**2)
    for _ in range(1, k):
        a = 1 / (Q((q - 1)**2, q) + 1 / (1 + a))
    return (Q(1, q - 1) - Q(1, r - 1)) / (Q(q, q - 1) + a)

angle_trials = 0
for q in range(2, 9):
    for r in range(q + 1, 10):
        for k in range(1, 9):
            lam = path_angle_from_resistance(q, r, k)
            expected = Q(r - q, (q + 1)*(r - 1)) * (1 - Q(1, q**(2*k)))
            assert lam == expected and 0 < lam < 1
            angle_trials += 1
first = path_angle_from_resistance(2, 3, 1)
assert first == Q(1, 8)
assert -(1 - first) * first == -Q(7, 64)
assert path_angle_from_resistance(2, 3, 2) == Q(5, 32)

print(f"{trials} exact tree cases, including {same_gates} with equal separate gate values.")
print("Two-hull energy, equality criterion and grounded Green columns verified.")
print("Worked two-hull example: R_A = R_B = 1/2, d = 2, E = 1/3.")
print("4 finite stars: minimum energy and exact difference energy verified.")
print(f"{angle_trials} exact path angles verified, including the two binary-ternary examples.")
