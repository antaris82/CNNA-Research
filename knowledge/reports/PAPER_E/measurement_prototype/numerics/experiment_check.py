"""Recompute the aggregate checks for Guerreiro et al., arXiv:1204.1712v1.

Table I lists rounded counts and separately rounded probabilities. Use the
counts for the derived ratios. Combining runs requires comparable conditions.
Only the spacelike setting has a different-pair estimate in eq. (3).
No event sequence, detector recovery time or physical spacing follows.
"""
from fractions import Fraction as Q
from math import hypot

# Table I, p. 4. Figs. 5 and 7 each give 30 minutes for the triple run.
runs = [
    ("spacelike", 94800, 5570000, 63800, 5860000, 4, 17145000),
    ("timelike", 99000, 6130000, 62200, 6100000, 4, 18345000),
]

def main():
    print("setting    p_A       p_B       p_11         alpha      p_00      H/s       1/rate_us")
    for setting, ha, h_a, hb, h_b, hab, h_ab in runs:
        a, b, joint = Q(ha, h_a), Q(hb, h_b), Q(hab, h_ab)
        alpha, empty = joint / (a * b), 1 - a - b + joint
        rate = Q(h_ab, 1800)
        print(f"{setting:10} {float(a):.7f} {float(b):.7f} {float(joint):.6e} "
              f"{float(alpha):.8f} {float(empty):.7f} {float(rate):9.3f} {float(10**6/rate):9.4f}")

    # Reconstruct eq. (3) from the separately printed probability columns.
    a, b, noise = Q(1703, 10**5), Q(1090, 10**5), Q(9, 10**6)
    diff = noise * (a + b)
    print(f"Spacelike different pairs: central estimate {float(diff):.6e}, "
          f"equivalent to {float(diff * runs[0][-1]):.3f} triples.")
    print("As printed in eq. (3): (2.5 +/- 2.6)e-7; observed in Table I: (2.3 +/- 1.2)e-7.")
    # Diagnostic only. Hypothesize independent errors on the three inputs.
    # This cannot validate the source uncertainty or reconstruct its procedure.
    sigma = hypot(float(a+b) * 1.3e-6, float(noise) * hypot(6e-5, 4e-5))
    print(f"Illustrative first-order uncertainty with independent inputs: {sigma:.6e}.")

    # p. 2. Assume balanced splitting and take 0.35 as the conditional signal
    # coupling efficiency. Ignore all other losses. The herald was observed.
    per_arm = Q(1, 2) * Q(35, 100) * Q(10, 100)
    print(f"Nominal per-arm scale {float(per_arm):.5f}. This ignores the measured asymmetry.")
    print("TDC step 50 ps, gate 1 ns, signal/herald detector jitter 400 ps/1.2 ns.")
    print("Matched flight times agree within 1 ns. Reciprocal rates are not minimum gaps.")

if __name__ == "__main__":
    main()
