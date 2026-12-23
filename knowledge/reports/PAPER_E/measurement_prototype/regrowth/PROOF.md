# Self-contact on the Ω record element

The feedback proposed as D2 in Claude's review 4 defines a second detector law. All eight modules use the namespace `CNNA.PaperERegeneration`, with the last module in `.Control`. They import the native phase-release contact, Dot's `contact_form`, Claude's scalar `yield` and the existing finite bench. There is no comparison of real numbers in the evolution.

## Assumptions and control units

The initial element is Ready. After the first contact its energy is 2 in the native norm and its state belongs to the linear span of Ready and positive record ages. For a state $v$ let $L(v)$ be the lamp projection energy in units of one complete record. One fresh contact uses $K[Y-(M+1)P]$ as before, where $K$ has reciprocal-dose units and $KP$ is dimensionless. In each subsequent tick the proposed rule applies the existing contact with control $κL(v)$ to the same element. Here $κ$ is a separate dimensionless gain. The feedback reads the preceding state. The fresh contact and all returning contacts update together. The origin of the feedback and the gains is open.

## Native proof map

1. **RegrowthCell**. `as_split` decomposes every live element as $aR+w$ with $w$ in the stored span. `split_balance` gives $a^2+L=1$ from the native pairing. By `contact_form`, the Ready coefficient becomes $a(1-χ)$ with $χ$ the clamped control. The older amplitudes advance. Therefore `contact_balance` and `renew_gap` give
   $$
   L'=L+(1-L)χ(2-χ),\qquad 1-L'=(1-L)(1-χ)^2 .
   $$
   Fixed-control pairing conservation gives `renew_cost` for every individual state. A common isometry for different state-dependent controls is not asserted.
2. **RegrowthBound, RegrowthEnd**. For $κ>1$ and $L_0>0$, monotonicity and $L_{j+1}<1$ imply $L_{j+1}≥κL_j$. Thus $n(κ-1)L_0≥1$ suffices for $L_n=1$ by `finite_light`. This is a conservative bound. The proof uses the Archimedean property and avoids deciding equality at the threshold. `finished` proves permanent membership in the stored span, unit lamp, ordinary protected transport and zero new age-one amplitude from some finite time onward. The stored vector may contain several ages. For $0≤κ≤1$, `unfinished` preserves strict partiality. At $κ=1$, `unit_cube` gives $1-L'=(1-L)^3$.
3. **RegrowthLatency**. `fresh_upper` bounds the lamp reached from a Ready contact of control $x≥0$ after $n$ recontacts by $2(1+2κ)^n x$ for $κ≥0$. For every proposed deadline `delayed` constructs a positive contact still below saturation then. `never_finishes` supplies an actual positive seed remaining incomplete forever for $0≤κ≤1$. These statements quantify over local controls. They do not prove that the captured train realizes every such control.
4. **RegrowthTape, RegrowthBench**. `retained` identifies each tape slot with the orbit of its actual initial contact under all continuing ticks. `realized` identifies both tapes with the used cells of `machine`, which retains the existing wire, bank, price, fresh rule and finite supply. `native_balance` conserves the original total energy, including all unused reserves, under the native wire hypotheses. `bench_finished` gives full stored output from any positive seed provided there are sufficiently many ticks with spares. Once exhausted, the bench freezes. The result gives no uniform bound on the required stock.
5. **RegrowthCertified**. `same_boundary` proves equality of the two tapes at certified block boundaries by induction from startup. `same_pattern` proves the original four-contact pattern on the modified bench for any $κ$, under the original spacing and capture hypotheses and sufficient stock. The conclusion follows from `renew_dark` and `renew_stored`. Outside these hypotheses the mass can change on old cells. The old tracking bounds do not transfer by this argument.
6. **RegrowthCollision**. `increments`, `initial`, `second`, and `double_completion` give an exact counterexample to two-arm exclusivity inferred just from the conserved input, local saturation and feedback. For $P=1,K=κ=2$ the cumulative inputs are

   | Tick | A | B | Completed cells at this tick |
   |---|---:|---:|---|
   | 0 | 0 | 0 | none |
   | 1 | 1/2 | 1/2 | none |
   | 2 | 5/4 | 3/4 | none |
   | 3 | 3/2 | 3/2 | A and B |

   Each arm has positive increments in these three ticks, summing to one across arms at each tick. A reaches $L=3/4$ at tick 2. At tick 3 the same element saturates under recontact, with the fresh A element dark. The fresh B element fully discharges. This is a general drive of the actual tape law. It does not impose the four-contact rotor waveform, so it leaves the captured train's all-time behaviour open. The theorem concerns energy in the stored span. No localization of a laboratory click follows.
