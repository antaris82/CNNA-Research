from itertools import product
from fractions import Fraction as Q


def require(condition, label):
    if not condition:
        raise AssertionError(label)


def signature(matrix, word):
    return frozenset(k for k in range(3) if all(matrix[o * 3 + k] for o in word))


def main():
    words = [w for n in range(4) for w in product(range(3), repeat=n)]
    short = [w for w in words if len(w) <= 2]
    counts = dict(intersection=0, extension=0, persistence=0, quotient=0, pairwise_not_joint=0)
    for matrix in product((False, True), repeat=9):
        sig = {w: signature(matrix, w) for w in words}
        for u, v in product(short, repeat=2):
            target = signature(matrix, u + v)
            require(target == sig[u] & sig[v], 'intersection')
            counts['intersection'] += 1
            require(target <= sig[v], 'monotonic extension')
            counts['extension'] += 1
            if len(sig[v]) == 1 and target:
                require(target == sig[v], 'unique persistence conditional on compatibility')
                counts['persistence'] += 1
        classes = {}
        for w in words:
            classes.setdefault(sig[w], []).append(w)
        for group in classes.values():
            for o in range(3):
                expect = signature(matrix, (o,) + group[0])
                for w in group:
                    require(signature(matrix, (o,) + w) == expect, 'quotient extension')
                    counts['quotient'] += 1
        if all(sig[w] for w in ((0,1),(0,2),(1,2))) and not sig[(0,1,2)]:
            counts['pairwise_not_joint'] += 1
    neq = tuple(o != k for o in range(3) for k in range(3))
    require(signature(neq, (0,1)) == {2}, 'ab')
    require(signature(neq, (0,2)) == {1}, 'ac')
    require(signature(neq, (1,2)) == {0}, 'bc')
    require(not signature(neq, (0,1,2)), 'abc')
    rational_checks = 0
    values = [Q(n, d) for n in range(-3, 4) for d in range(1, 4)]
    for l, r in product(values, repeat=2):
        lanes = {k for k in (0, 1) if all(i == k or x == 0 for i, x in enumerate((l, r)))}
        require((len(lanes) == 1) == ((l != 0 and r == 0) or (r != 0 and l == 0)), 'unique lane')
        require((not lanes) == (l != 0 and r != 0), 'empty lane signature')
        rational_checks += 2
    for gain in (Q(0), Q(1), Q(3, 7), Q(2)):
        pure = gain, Q(0)
        mixed = gain * Q(3,5)**2, gain * Q(4,5)**2
        require(sum(pure) == sum(mixed), 'source energy equality')
        pure_signature = {k for k in (0,1) if pure[1-k] == 0}
        mixed_signature = {k for k in (0,1) if mixed[1-k] == 0}
        require((pure_signature, mixed_signature) == (({0}, set()) if gain else ({0,1}, {0,1})), 'source signature control')
        rational_checks += 2
    counts['rational_predicate_controls'] = rational_checks
    print('EXACT_FINITE_CONTROL', counts)
    print('PASS: 512 Boolean compatibility matrices, words through length 3, append pairs through length 2 each; not a kernel replay')


if __name__ == '__main__':
    main()
