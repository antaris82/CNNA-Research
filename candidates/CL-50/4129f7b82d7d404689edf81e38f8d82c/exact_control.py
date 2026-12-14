from fractions import Fraction as F
from itertools import product

gain = F(4, 5)
out = F(3, 5)
held = ("shell", 0)
side = ("shell", 1)
upstream = ("upstream", 0)


def step(vector):
    image = {}
    for (lane, i), v in vector.items():
        if (lane, i) == held:
            terms = [(held, gain * v), (("bank", 0), out * v)]
        elif (lane, i) == upstream:
            terms = [(held, -out * v), (("bank", 0), gain * v)]
        elif (lane, i) == side:
            terms = [(("side-out", 0), -v)]
        else:
            assert lane in {"bank", "side-out"}
            terms = [((lane, i + 1), v)]
        for label, weight in terms:
            image[label] = image.get(label, F(0)) + weight
    return image


def energy(vector, exact_shell):
    return sum(v * v for (lane, _), v in vector.items() if (lane == "shell") == exact_shell)


count = 0
for h, s, d, d2 in product([F(-3, 2), F(-1, 3), F(0), F(2, 5), F(1)], repeat=4):
    vector = {held: h, side: s, ("bank", 0): d, ("side-out", 0): d2}
    total = h * h + s * s + d * d + d2 * d2
    for n in range(10):
        survival = h * h * (gain * gain) ** n if n else h * h + s * s
        assert energy(vector, True) == survival
        assert energy(vector, False) == total - survival
        count += 1
        vector = step(vector)
assert energy(step({upstream: F(1)}), True) == F(9, 25)
assert energy(step({side: F(1)}), True) == 0
assert energy(step({held: F(1)}), True) == F(16, 25)
print(f"{count} exact vector/horizon pairs and 3 endpoint countercontrols passed.")
