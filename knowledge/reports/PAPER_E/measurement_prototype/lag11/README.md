# The two ordered returns on the port orbit

[Paper, §§7 and 9.5–9.7](../CNNA_Two_Channel_Measurement_Prototype.pdf) · [Angle bounds](../cert11/README.md) · [Receiver time](../clock11/README.md) · [Sensitivity](../noise11/README.md) · [Review](../REVIEW11.md)

Import **Long11Test**, **Long11Faults** and **Cert11Values**. The principal namespace is **CNNA.PaperELag.Long**. The named lags count input updates. Observing them as herald lags requires a separate identification of trials.

## Observable

Start with the same rotating port, $q_*=(1,-1)$, empty balances and both H6 prices equal to the conserved block weight. The functions **pulse**, **weight**, **counterWeight**, **event** and **mark** come from the earlier [lag proof](../formal/LagLimits.lean). Write $A_i,B_i$ for the two increments on the $(i+1)$st active block with index $i$ starting at zero after startup. For $n>0$ define

$$
J_n(l)=\frac{1}{n}\sum_{i=0}^{n-1}B_i A_{i+l},
\qquad
M_n(l)=\left(\frac{1}{n}\sum_{i=0}^{n-1}B_i\right)
        \left(\frac{1}{n}\sum_{i=0}^{n-1}A_{i+l}\right).
$$

The limiting joint frequency is $C_l$. The observable ratio $J_n(l)/M_n(l)$ is defined when the two eligible margins are positive. Counting all output clicks in either margin instead would change the finite statistic.

## Derivation from the earlier phase and increment identities

1. [Long11Defs](Long11Defs.lean) fixes the two indices using addition. The shift is the existing orbit coordinate $D(l)$, with $p=D(1)=\arccos(3/4)/\pi$ and $b=\arccos((2\sqrt7-3)/4)/\pi$. Write $w=(1+p+b)/2$, $v=(1+p-b)/2$. The gaps are $\gamma=1-w-p$ and $\Gamma=1-w+p$.
2. [Long11Tail](Long11Tail.lean) represents an upper interval of width $a$ by a binary value with either convention allowed at its endpoint. This handles translation including wraparound. [Long11Exit](Long11Exit.lean) partitions an exit from the difference of two nested upper intervals plus a third, contained in the second. For widths $x>y>z$, a positive shift $d<z$ with $d+y<x$ gives contributions of widths $\min(d,y-z)$ and $\min(d,1-x)$ in the strict cases used here.
3. [Long11Mean](Long11Mean.lean) applies the proved phase averages to these contributions. Entering and leaving have the same mean by subtraction of the translated averages. No independence of trials is used. [Long11Masks](Long11Masks.lean) brings the two parities to one phase coordinate $D(2i+1)$. Their widths are $(w-p,v-p,p)$ and $(w+p,v+p,p)$. The two gaps exchange roles.
4. [Long11Orbit](Long11Orbit.lean), **origL** and **origR**, identify the masks with the actual even A and odd B pulses in zero-based indexing. Complementation and the previous mean identities yield **nearMean**. For even $l$ and $0<D(l)<\min(p,b,\Gamma)$ with $D(l)\ne\gamma$, it gives $C_l=D(l)+\min(D(l),\gamma)$. This version handles the positive returns needed here. It makes no claim to a decision procedure for all lags or boundary conventions.
5. The [orbit certificates](../cert11/Cert11Returns.lean) give $D(100)=100p-23$ and $D(752)=752p-173$, on opposite sides of $\gamma$. [Long11Result](Long11Result.lean) proves **exact_limits**, **marginals** and **transformed**. The Lorentz screen readings are compared with the observer transported along with the data. The empirical denominator tends to $1/4$. [Long11Ratio](Long11Ratio.lean), **empirical_limits**, proves eventual positivity, existence of the quotient and convergence of every solution of $zM_n=J_n$. Thus the limits are $4(100p-23+\gamma)$ and $8(752p-173)$. The [strict numerical bounds](../cert11/Cert11Values.lean) are certified independently of the Python ranking of lags.

## Faults and finite realizations

[Long11Sparse](Long11Sparse.lean), **finiteError**, bounds the absolute joint count error by the sum of fault counts in the two endpoint windows. [Long11Faults](Long11Faults.lean), **sparse_ratio**, allows arbitrary binary changes on a fixed set of indices with asymptotic density zero. The same marginal and ratio limits follow. A positive density of missing updates followed by renumbering falls outside this statement.

[Long11Together](Long11Together.lean) gives one sample bound for both returns. **cubic_both** transfers the counts to sufficiently fine finite cubic preparations for H6. Separately **common_run** transfers them to timed checkpoints for one prepared ideal H12 train, with both receivers, one supply and a sufficient common pause. Each argument fixes the sample length before choosing its refinement or padding. There is no exchange of these quantifiers and no use of the finite refinement theorem as an H12 perturbation bound.

[Long11Geometry](Long11Geometry.lean) constructs an admissible setup given the two sites, proves equality of the endpoint stations after moving the source and establishes the two causal signs at the first positive input under the stated H8 hypotheses. These are bank arrivals. [Long11Test](Long11Test.lean), **two_runs**, gives the two geometries a common sufficient pause and covers both lags under bounded timing errors in the same statement. **paced_checkpoints** allows arbitrary requested longer separations. The sample length $n$ uses $n+(100+752)+2$ blocks, a convenient upper bound. These statements control joint counts. The eligible margins are also recovered pointwise by the [gate theorem](../clock11/Clock11Gate.lean) at each individual rise. The limit of the empirical ratio is proved on the ideal sequence.

H12, finite supply, gain, regeneration and the prescribed spacing remain apparatus choices. No autonomous herald emitter, absolute clock in seconds or identification of an integrated record with an avalanche follows from these proofs.
