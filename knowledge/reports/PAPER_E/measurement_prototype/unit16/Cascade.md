# A reversible chain with one signal and a fixed reserve

Import `Unit16FCoherence`. All statements below are in `CNNA.PaperEUnit.Cascade`.

## Assumptions and operator

Position 0 carries one two-mode signal. Positions $1,\ldots,n$ start in a fixed Ready sector. The final target is one full H10 cell on the complexified Ω space. The additional positions use the two active states of such a cell. The choice of sectors, ordered controlled couplings and number of cells are apparatus assumptions.

* [Slot](Unit16FSlot.lean) constructs `pulse` from a reversed release round and a full contact. It preserves the Ω pairing on the entire real carrier and is its own inverse. For Ready $r$ and the age-one record $d$, `slot_flip` gives $s r+t d\mapsto t r+s d$. The actual aperture reads $t^2$ before this exchange.
* [Relay](Unit16FRelay.lean) uses the existing paired-sector bank. The first edge leaves sector 0 unchanged and exchanges the two next-position coefficients in sector 1. `local_edge` identifies the exchange with the above pulse on real coefficient slices. Recursively, $D_0$ is the existing one-control scan and $D_{n+1}=(I_2\otimes D_n)\,\mathrm{CNOT}_{0,1}$. The theorem `reversible` proves complex linearity, Hermitian pairing conservation and an explicit inverse for arbitrary bank inputs.
* [Input](Unit16FInput.lean) inserts $n$ Ready sectors into any two-sector input by a complex-linear isometric embedding (`linear_extension`). The preparation uses `supply p (R p g) a b u 𝟙` exactly once.

## What changes during the interaction

For arbitrary real $a,b$, [Output](Unit16FOutput.lean) proves `output` and `terminal`. The terminal lamp reads $b^2$ and the full evolution is

$$
(a|0\rangle+b|1\rangle)|0\rangle^{\otimes n}r
\longmapsto
a|0^{n+1}\rangle r+b|1^{n+1}\rangle d.
$$

[Marginal](Unit16FMarginal.lean) uses $W(x)=\operatorname{Re}\langle x,x\rangle/2$. Every one-sector projection returns exactly the same bright subvector (`one_branch`). Each weight, each pairwise joint weight and the terminal lamp after any such projection equal $b^2$ (`marginal`, `joint`, `coincident`). These are correlated readings of a single branch. They do not describe independent trials.

[Coherence](Unit16FCoherence.lean) proves `preserved`. The signal weights stay $a^2,b^2$ while the real reduced cross term $\operatorname{Re}\langle x_0,x_1\rangle/2$ goes from $ab$ to zero. Reversing the chain restores $ab$ and erases the records. The back-action is reversible.

## Cost and scope

[Aperture](Unit16FAperture.lean) splits the actual cell norm $2(s^2+t^2)$ into aperture weight $t^2$ and its orthogonal complement (`slot_cost`). The complementary weights are 2 on Ready and 1 on the record. We use these values to define the corresponding diagonal reserve observable on each extra factor and sum the local readings.

[Budget](Unit16FBudget.lean) proves `pure_debit` for every extended input. For $a^2+b^2=1$, `funded` and `combined` yield

$$
R_{\rm in}=2n,\qquad R_{\rm out}+n b^2=R_{\rm in},\qquad
L_{\rm extra}=n b^2,\qquad L_{\rm extra}+L_{\rm terminal}=(n+1)b^2.
$$

The reserve sum covers the $n$ extra factors only. The joint squared norm stays **2** for all $n$. Gain here means the sum of local responses made available by prepared cells. Each individual response remains quadratic. The model supplies neither an autonomous mechanism for the controlled couplings and timing nor a physical energy calibration, irreversible event selection or the nonlinear H12 law.
