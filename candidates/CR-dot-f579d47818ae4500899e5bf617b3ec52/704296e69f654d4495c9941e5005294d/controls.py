from fractions import Fraction as F
from itertools import combinations

words = ("L"*38, "R"*8, "RRL"+"R"*56, "LLR"+"L"*56)
green = [[0, 0, 0, 0], [0, 50, 40, 40], [0, 40, 93, 32], [0, 40, 32, 93]]
counts, response = [], []
for i, j in combinations(range(4), 2):
    a, b = words[i], words[j]
    lca = next((k for k, (x, y) in enumerate(zip(a, b)) if x != y), min(len(a), len(b)))
    counts.append(len(a)+len(b)-2*lca)
    response.append(green[i][i] + green[j][j] - green[i][j] - green[j][i])

assert counts == [46, 97, 93, 63, 67, 118]
assert response == [50, 93, 93, 63, 63, 122]
s = F(512, 305)
errors = [s*abs(a-b) for a, b in zip(counts, response)]
assert errors == [4*s, 4*s, 0, 0, 4*s, 4*s]
assert max(errors) == F(2048, 305)
print("Six exact path counts, six exact inverse-derived response values, six exact errors and attained maximum.")
