# Exploratory test at two even lags

Use the ideal H6 protocol of the exact lag theorem in Paper E. Start at
$q_*=(1,-1)$ with empty balances and both thresholds equal to the block
weight. Omit startup block zero. Count B at $k$ followed by A at $k+\ell$
for $k\ge 1$. The statistic $R_\ell$ divides the limiting ordered pair
frequency by the product of the limiting single frequencies. Here
$R_\ell=4C_\ell$. The lag counts blocks, regardless of their durations.

## Exact formula near a return

Write $p=\varphi/\pi$, $b=\beta/\pi$, where
$\cos\varphi=3/4$ and $\cos\beta=(2\sqrt7-3)/4$, both angles acute.
Use turns for lengths on the circle. From the arc table of the lag theorem,
B is a union of two arcs at even indices and the complement of such a union
at odd indices. Either union has lengths $p,b$ and shorter centre separation
$1/2-p$. Its two gaps have lengths

$$
\gamma=(1-3p-b)/2,\qquad \Gamma=(1+p-b)/2.
$$

An even lag preserves parity and shifts phase by $\ell p$ turns.
Let $\delta=\operatorname{dist}(\ell p,\mathbb Z)$. For
$\delta<\min(p,b,\Gamma)$ one has

$$
 C_\ell=\delta+\min(\delta,\gamma).
$$

Indeed each parity samples the circle uniformly by the irrational rotation
argument in Paper E. Arc endpoints have zero limiting frequency. For a set
$E$ the measure exiting $E$ equals the measure entering it by translation
invariance. Complementing $E$ or reversing the shift thus leaves the exit
measure unchanged. For the union, exits across a gap of length $s$ have
measure $\min(\delta,s)$. The shift is shorter than each arc, so it
cannot cross two gaps. Summing proves the formula. Exclusivity makes the
exit exactly a B to A transition. The [Lean proof](../lag11/README.md) handles the two positive shifts used below, including their strict positions relative to the short gap. The extension to either direction here is an argument by translation.

## Selecting the lags

Search positive even lags in ascending order. The first return within one
percent of a turn is 100. The first within the shorter gap is 752.
The directed checks below certify both first occurrences, including the
strict inequalities, using $\gamma\simeq0.002005922394$.
The one-percent cutoff is a choice. These are exploratory predictions
selected from the model. A confirmatory analysis would fix the lag choices,
selection of trials and null model before inspecting ordered data.

| Lag | H6 limit | Independent trials with rotating weights | Fixed iid | B to A among 2,047 anchors | B to A among all eligible anchors in 5,999 active blocks |
|---:|---:|---:|---:|---:|---:|
| 1 | 0.928238 | 0.937500 | 1 | 474 | 1,391 / 5,998 |
| 2 | 1.832404 | 1.484375 | 1 | 939 | 2,749 / 5,997 |
| 100 | 0.029406 | 0.500282 | 1 | 14 | 42 / 5,899 |
| 752 | 0.001592 | 0.500000 | 1 | 1 | 3 / 5,247 |

The last columns give raw joint counts and denominators before losses.
The first two H6 limits use the original lag theorem.

For the varying comparison, draw one exclusive result independently per
block with probabilities $p_{A,B}(k)=(1\mp\sin(2k\varphi))/2$ in A,B
order. At positive lag multiply $p_B(k)p_A(k+\ell)$ before averaging.
The linear sine terms have zero mean, the product of sines has mean
$\cos(2\ell\varphi)/2$, and the marginal means are both $1/2$.
Thus $R_\ell=1-\cos(2\ell\varphi)/2$ for the limiting expected
frequencies. With fixed iid trials, positive marginal probabilities
suffice for $R_\ell=1$ at every positive lag. Both comparisons use an
explicit trial law. Single-block mean weights alone do not specify it.

## Scope and reproduction

Independent deletion of output marks with fixed positive arm efficiencies,
independent of phase and history, cancels in the ratio of limiting expected
frequencies. Missing heralds can mix source lags. Dead time, accidental
events and gate assignment can change the ratios. A comparison requires
one identified herald per active block and all empty trials in sequence.
Overlapping pairs need a sampling analysis. The table gives no laboratory
estimates or significance levels. Finite settled receiver schedules inherit
only the block labels verified for their horizon.

Run `python3 long_lags.py` with assertions enabled (Python 3.9+, standard
library). It imports Paper E's `check_lags.py`. Integer enclosures certify
the return tests. The exact port recurrence in $\mathbb Q(\sqrt7)$ and the
phase coding agree through block 2,799. The 5,999-block column uses the
phase coding with outward bounds. The varying comparison uses
$\exp(2i\varphi)=(1+3i\sqrt7)/8$ to enclose each limit by integer
arithmetic. The [Lean enclosures](../cert11/README.md) use a different angular certificate. The search for the first lag satisfying each selection rule and the independent comparison are separate calculations.
