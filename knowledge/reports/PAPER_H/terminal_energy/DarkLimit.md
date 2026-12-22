# CL-285 · Vanishing terminal cost on the actual named carrier

This unsealed Lean study imports DarkCost and SixArmDecision. Write D(z) for squared bank norm. The positive and negative axis coordinates of z form a pair w with squared norm 2 D(z). The native rotor sends it to a pair v of exactly the same squared norm. The cost in DarkCost is the sum of the squares of the first component of v times a and the second component of w, where a² ≤ 1 follows from the native rotor identity. Thus

    0 ≤ cost(b,z) ≤ 4 D(z).

In particular, convergence of bank energy to zero implies convergence of the terminal cost to zero. The estimate is uniform even for a varying label in the cost function. That uniformity alone does not assert that a trajectory with a varying step parameter drains. For the actual fixed six-arm Ω step, omega_cost_drain applies the derived omega_active_drain for every initial named state and arbitrary fixed unit rotation. The cost is the quadratic expression defined for the native rotor, and any use as a cost-to-go in a Bellman identity requires that identity's own step and dark-channel hypotheses.

Lean 4.35.0 replayed the module with warnings as errors and leanchecker. Its five public statements were separately queried for axioms. The estimate is sufficient for taking the limit and carries no assertion that the factor 4 is optimal.
