from fractions import Fraction as F
from itertools import product

p = 3
compressed = tuple(tuple((1-F(1, p))*(int(i == j)-F(1, p)) for j in range(p)) for i in range(p))
assert all(sum(row) == 0 for row in compressed)
assert compressed[0][2] == compressed[1][2] == F(-2, 9)
assert compressed[2][2] == F(4, 9)

grid = [F(i, 9) for i in range(-12, 13)]
n = 0
for diagonal, tail1, tail2 in product(grid, repeat=3):
    residual = (compressed[0][2], compressed[1][2], compressed[2][2]-diagonal, -tail1, -tail2)
    energy = sum(x*x for x in residual)
    assert energy == F(8, 81) + sum(x*x for x in residual[2:])
    assert energy >= F(8, 81)
    n += 1
assert F(4, 81) < F(8, 81)
print(f"{n} exact finite controls of the two-coefficient bound")
print("One coefficient gives 4/81, two fixed coefficients give 8/81; no claim of attainability in the represented regional algebra.")
