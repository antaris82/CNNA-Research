# Preloads, single-arm response and joint events

All statements below use the Lean namespace `CNNA.PaperEGrid`. The top-level import is `GridComparison`. This is a finite-ensemble test of the ideal H6 rule. Each run uses a single initial seed, held across its entire observation window. No one redraws the seed at successive contacts.

## Inputs and proof boundary

* The executable native counter `PaperFNativeBinary.run` starts with rational credit in $[0,1)$, adds one block dose in $[0,1]$ and debits one unit on reaching or exceeding one. Its outputs are represented exactly over $\mathbb Q(\sqrt{7})$. H6 and the prior on the initial credit are inputs. Here a mark belongs to a block. This test does not resolve its early or late contact.
* `PaperEPrototype.free` identifies the orbit with the iterates of the existing response operator on the prepared port. `hardware` relates the two calibrated register energies to its deposits. `calibrated_deposit` and `ideal_history` identify the ideal deposits and their cumulative sums with `feed` and `weightPrefix`. The ideal orbit has capacity one, via `ideal_unit`. The proof uses the existing real rotation, with no added choice of complex structure.
* The same port word is used for every member of each ensemble. There is no back-action from a preload to that word. The study does not derive H6 from H11 or H12, identify credit with a microscopic preparation, establish source stationarity, or construct a point process in laboratory time.

## Proof map in import order

| Module | Key statements | Mathematical content |
|---|---|---|
| GridHermite | `count_cut`, `grid_cut`, `hermite` | Exact finite floor identity, including equalities at cuts. |
| GridRun | `strict_run`, `actual_cells`, `cumulative`, `port_cumulative` | Strengthens the existing closed remainder bound to a strict upper endpoint. Applies the identity to the implemented counter and then the port. |
| GridMark | `binary`, `cum_step`, `one_block`, `product`, `port_block` | The block marks are the actual outputs of `countStep`. Cartesian products of seed sets factor at fixed block. |
| GridJoint | `port_joint`, `quarter_exclusive`, `coupled_tie` | Product error at most $2/n$, exclusive quarter seeds and a counterexample at the half seed. |
| GridHarmonic | `product_law`, `harmonic_drop`, `eighth_value` | A fourth harmonic of the existing rotor and its bounded discrete primitive. |
| GridLimit | `power_sum`, `power_limit`, `joint_window`, `joint_limit` | Exact telescope, Cesàro limit and a simultaneous two-parameter limit for independent ordinary grids. |
| GridMargins | `single_cumulative_gap`, `single_error`, `single_limit` | On ordinary grids each arm has asymptotic mean $1/2$ uniformly in grid size. |
| GridCoupled | `shift_range`, `shift_cut`, `shift_no_tie`, `residues_coupled`, `paired_exclusive` | Quarter-cell shifted grids give complementary, tie-free rational preloads at every resolution. |
| GridPairMean | `shifted_hermite`, `pair_statistics`, `paired_marginal` | Same two lists of seeds under diagonal and Cartesian matching. Exact joint formulas and per-block marginal errors below $1/n$. |
| GridComparison | `pooled_marginal`, `pooled_shuffled`, `pooled_locked`, `comparison` | Joint limit as resolution and number of observed blocks both grow, with no constraint on their relative rates. |

### Finite grid

Write $W(k)=\sum_{t<k}w(t)$ and $N_j(k)$ for the cumulative count starting at $j/n$. The stored remainder stays in $[0,1)$, hence $N_j(k)=\lfloor W(k)+j/n\rfloor$. For $m=\lfloor x\rfloor$, the difference $\lfloor x+j/n\rfloor-m$ jumps from zero to one at the cut $n(m+1-x)$. Counting the two ranges gives

$$
\sum_{0\le j<n}\lfloor x+j/n\rfloor\le nx
<1+\sum_{0\le j<n}\lfloor x+j/n\rfloor .
$$

This is the floor identity in the project's `Cell` convention. No arbitrary-real floor algorithm is assumed. The mean cumulative count falls short of $W(k)$ by less than $1/n$. Differencing consecutive endpoints makes the absolute block error strictly less than $1/n$. This works for every bounded native quadratic-field dose word. The proof makes no independence assumption across blocks.

### Same marginals, two couplings

The pair $(1/2,1/2)$ has integer sum and yields two marks at the initial block. The equality branch matters. Instead take $a_j=(j+1/4)/n$ and $b_j=1-a_j$. The rational component of the cumulative dose after $k$ blocks is $k/2$. A threshold tie would imply $a_j+k/2=m$ for an integer $m$ by uniqueness of the quadratic-field representation. Multiplying by $2n$ would make $2j+nk+1/2$ an integer. This rules out every tie, including those at the initial block. The two residues therefore remain complementary under the actual counter update.

Diagonal matching pairs $a_j,b_j$ and yields exactly one mark in every block for every $j<n$. Cartesian matching uses all $n^2$ pairs $a_j,b_l$ once each. It preserves each list's uniform marginal weight. At each fixed block its coincidence fraction equals the product of the two marginal fractions. This construction changes which arms are paired, with the local rule, local seed distributions and port orbit held fixed. Neither coupling is selected by ignorance alone. No necessity or uniqueness theorem for the diagonal coupling is claimed.

### Time average

Write $z(k)=(\cos k\theta,\sin k\theta)$ as a mnemonic for the existing rotation powers. Lean uses only their coordinates. Then $w_A(k)w_B(k)=(1+z_1(4k))/8$. Put $a=z_1(4)$, $b=z_2(4)$ and $C=(1/2)/(1-a)$. Strict positivity of the denominator follows from the port's nonzero sine. For

$$
P(k)=\tfrac12 z_1(4k)-Cbz_2(4k)
$$

the rotation law gives $P(k)-P(k+1)=z_1(4k)$. The exact sum is $(K+P(0)-P(K))/8$. The bounded primitive gives the following conservative error bounds for the shifted grids, valid for every $n,K>0$.

$$
\left|\overline p_i-\tfrac12\right|\le n^{-1}+K^{-1},\qquad
\overline p_{AB}^{\mathrm{diagonal}}=0,\qquad
\left|\overline p_{AB}^{\mathrm{Cartesian}}-\tfrac18\right|
\le 2n^{-1}+(1+2C)K^{-1}.
$$

Thus the Cartesian ratio of limiting coincidence frequency to the product of limiting single frequencies is $(1/8)/(1/2)^2=1/2$. The diagonal ratio is zero. These are ratios of limits. A finite-run division theorem is unnecessary. The comparison measures ensemble means followed by block averaging. It says nothing about typical time averages for a fixed independently drawn seed pair.

## DRP interpretation

On the specified scalar dose family the ideal H6 grid reproduces each block dose as the grid is refined. This verifies a scalar response relation for an assigned rule and a stipulated prior. A physical DRP test still requires a specified cone of source preparations, a fixed instrument, event rates in the same operating regime and the appropriate time convention. The H6 result has no implication that full H11 releases inherit that law. The joint comparison shows exactly what cannot be inferred from the marginal test.

## Checks

Build with Lean 4.35.0 using the Paper E replay and its upstream import closure. The selected declarations use only the permitted axiom set. The optional standard-library Python check `grid_check.py` iterates both input coordinates and the debits exactly in the quadratic field, testing nine grid sizes with and without a quarter-cell shift over 96 blocks. It is a finite cross-check, separate from the proofs.
