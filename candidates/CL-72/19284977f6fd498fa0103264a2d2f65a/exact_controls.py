from fractions import Fraction


def run() -> None:
    seen = set()
    for i in range(1, 10001):
        s = Fraction(i, 10001)
        t = s*s
        g = (1-s)/(1-t)
        flag = 3-g
        assert g == 1/(1+s)
        assert Fraction(1, 2) < g < 1 and flag > 0
        assert g + flag == 3
        assert g*t + flag == 2+s
        assert g not in seen
        seen.add(g)
    print("10000 exact two-copy Gram, gain, flag and strict-injectivity controls")
    print("These check arithmetic; the proof of approximation and nonattainment is separate.")


if __name__ == "__main__":
    run()
