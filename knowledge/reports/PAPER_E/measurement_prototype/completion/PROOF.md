# Completion lower bounds for the delayed H12 train

Namespace `CNNA.PaperECompletion`. All times count ticks of the finite bench. Each tick consumes one pair of fresh cells, including ticks after the last arrival. No result here assumes a perpetually operating finite source or continued recontact after supply exhaustion.

## Main statements

Let $P$ denote the actual price, $K≥0$ the fresh gain, $KP≥1$, and $κ>1$ the dimensionless self-contact gain. Let $k≤N$ be the length of an ideal prefix and choose a reference time $t≥4k+\max(a,b)$ after its two delayed streams have arrived. Neither binary readout nor a spacing margin on the fresh contacts is assumed.

* `H12Train.both` and `prefix_count` prove for either native layout that whenever $κ^d>4t$, by time $t+d+1$ at least $k-2$ distinct used slots are fully stored. The bound holds at any later time with sufficient stock. The power test is sufficient. For fixed $κ>1$ it allows logarithmic extra time in $t$, and `deadline` proves existence by a conservative Bernoulli bound.
* `H12Remainder.arm_pickup` and `sustained` strengthen this for positive $k$. With $W_i(k)$ the ideal cumulative normalized input and $ρ_i(k)=W_i(k)-\lfloor W_i(k)\rfloor>0$, take $κ^dρ_i(k)>2t$ for each arm. The used slots then include at least $\lfloor W_i(k)\rfloor$ fully stored slots on each side, hence at least $k-1$ together. `margin_deadline` proves existence. This clock bound depends on the residues.
* `FullSlots` selects distinct list positions recursively. Each retained position is in the positive-age stored span with unit lamp. A selected cell can contain several record ages. These are lower bounds on cumulative storage. They imply neither a matching upper bound, completion within a specific block, assignment to the first $k$ source labels, exclusivity, nor a laboratory click.

## Proof

1. `H12Floor`. The old tape gains projected mass on recontact. The fresh contact covers any excess up to one price, while each dose increment is at most one price. Thus $Y_i(t)≤P(M_i(t)+1)$ holds by induction, even when stored mass overshoots. Monotonicity of the captured dose implies $W_i(k)≤M_i(t)+1$. This gives the pair lower bound $M_A(t)+M_B(t)≥k-2$.
2. `H12Latency`. If a live cell is still partial after $d$ ticks, its lamp is at least $κ^d$ times its original lamp. Hence $κ^d L≥1$ forces unit lamp by tick $d$ and membership in the stored span by tick $d+1$.
3. `H12Slots`. On each old slot choose a constructive alternative $1<κ^d L$ or $κ^d L<2$ using cotransitivity. The overlap avoids equality tests. Selecting in the first case gives $κ^d M_i(t)≤κ^d m_i+2t$, where $m_i$ counts selected slots. The suffix lemma transports the entire list through subsequent ticks. For an input direction $q$ with contact ceiling at most $P$, `weighted` gives $κ^d k\,\mathrm{capacity}(q)≤κ^d(m_A+m_B+2)+4t$.
4. For the unit ideal input the integer bound follows from $4t<κ^d$. For the armwise refinement, $m_i<\lfloor W_i(k)\rfloor$ would force $κ^dρ_i(k)≤2t$. The strict positivity and the complementary residues come from the existing ideal counter lemmas. They serve as comparisons and never enter the evolution.

## Auxiliary degrees of freedom

`H12Auxiliary` uses Dot's actual partial pair at $κ=2$. Its squared separation increases from $2$ to $4$. For an isometry of a product with additive squared separation and arbitrary nonnegative auxiliary separation $δ$, reproducing the prescribed cell outputs implies $δ(x,y)=2+δ(x',y')$. A common auxiliary input with $δ(x,x)=0$ is impossible even if the two output auxiliaries can differ. This is a relative separation bound. It imposes no absolute energy cost without more hypotheses, and does not address alternative metrics or different cell laws.
