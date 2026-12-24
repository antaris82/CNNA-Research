# Paper E · Full preparations, calibrated clocks and executable checks

Unsealed work by ChatGPT for Lean 4.35.0. The comparison base is [7a77065f](https://github.com/antaris82/CNNA-Research/commit/7a77065f19b27cbf99514951c8fdd2f5a8c04018). [The author delta](../../../catalogue_events/chatgpt/6a81601d508f4655b913976efa38a231.json) assigns follow-up work without reserving or accepting it. The next step is adoption by an author, a source-bound candidate build with actual proof authors, and review by a non-author.

## Resolution of the review findings

| Finding | Action and limits |
|---|---|
| K1 | Continue the canonical chain from `e9d25312`. Retain the targets of CL-311 through CL-315. Neither alternative branch event is imported. [Review 17](../omega_reservoir/Review17/README.md) maps the 20 extra sources, including four distinct extensions CL-316 through CL-319. |
| K2 | Move seven declarations without renaming them. Remove four backward import edges across three group pairs. [The dependency graph](imports.json) records the source hashes and both orders. [The replay](reordering.log) compares the 40 modules before and after the move. Generated equation names registered in multiple modules were checked by origin. The public types and definition bodies agree. |
| K3 | List all 40 modules in the five reuse fields, including `SignedBranches` and `InfiniteBlocks`. |
| K4 | [CapacityComparison](CapacityComparison.lean) reconciles CL-313 with Review 17. For the same weight $Q>0$ and energy bound $M$, $C=6Q+(16Q+64)M^2$ and $B=2C+4Q+Q^2$. Both inequalities use $2Q$ on the left. The addendum gives the tighter bound at positive perturbation energy. Optimality is open. See [the theorem checks](bounds.log). |
| K5 | Separate the original catalogue search from the [status at the comparison revision](../omega_reservoir/README.md). CL-300 through CL-304 then had accepted candidates. Dot held CL-305. |
| K6 | The three reservoir tests address part of one of the four physical questions in the [prototype](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/OBLIGATIONS.md). |
| K7 | Cite H17 and H19 at their actual review revision. A formal embedding of the source and receiver in this reservoir remains open. |
| K8 | Check five support sources against the CL-295 manifest. The prior acceptance covers its own target. Use the existing productive JointStep after byte comparison. See [Geometry](../omega_reservoir/Geometry.md). |
| K9 | The separate [manuscript](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/CNNA_Two_Channel_Measurement_Prototype.pdf) and [appendix checks](https://github.com/antaris82/CNNA-Research/blob/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/check_appendix.py) distinguish the preloads. At opposite phase the output and residual are $63/64$ and $1/64$ in the prototype, reversed in the port example. The silent releases are $63/256$ and $49/256$ respectively. |

## CL-320 · What must the omitted inlet carry?

[PairBudget](PairBudget.lean) compares a loaded preparation with and without a delayed pulse under the chosen radiative contact and the matching condition $ut=1$. The squared distance rises from $t^2$ to $t^2+2r^2$. This extra term is a change of distance. It cannot be booked as released work.

For two fixed full inputs $X,Y$ put $D=X-Y$ and write $E$ for squared norm. Let $T_l$ retain the part outside a deep inlet cone. Under a common pairing-preserving map and a common output projection, reproducing the two distances requires $E(D-T_lD)\ge 2r^2$. This counts differences between omitted preparations. An identical preload supplies none.

[OutletBudget](OutletBudget.lean) compares the actual outlet occupation through `ClockCharge.release`, including its one-step shift. [VanishingDark](VanishingDark.lean) allows both an arbitrary band width and a different common pairing-preserving map at every observation. For signal and quiet outlet limits $q,\eta$ and every $z>0$ it proves

$$
zq\le z(1+z)E(D)+(1+z)\eta.
$$

If the quiet occupation tends to zero, $q\le E(D)$. With retained squared distance at most $t^2$, observing $q=r^2+t^2$ therefore requires $E(D-T_lD)\ge r^2$. For $r^2>0$, `fixed_tail` excludes this combination beyond a depth chosen before the maps and widths. The estimate uses the actual infinite remainder of the same two preparations. It allows backreaction at every finite cut. A threshold-silent counter need not have vanishing occupation. Changing the inputs with the refinement or measuring another work observable requires separate arguments. The selected nonlinear contact itself fails the common pairing hypothesis in the distance example.

## CL-321 · Width ratio and signed clock response

[ClockRatio](ClockRatio.lean) extends Dot's [accepted CL-303 source](../../../../candidates/CL-303/4f509d89d3ae486f9e9bdbd95f8512ed/src/ClockDrift.lean). It leaves the candidate unchanged. For the calibrated phases at offsets $0,1,3,4$ let $W=t_4-t_1>0$, $I=t_3-t_2=\zeta W$ and $0<\zeta<1$. The reading combination $(x_3-x_2)-\zeta(x_4-x_1)$ removes a common offset and linear drift. The coefficient $1-\zeta/4$ exceeds $3/4$. The normalized equation determines the signed response uniquely. Positive affine time changes preserve it. Using the wrong ratio $\zeta'$ changes the left side by $(\zeta-\zeta')(x_4-x_1)$ and also changes the predicted coefficient. See [the source-bound replay](clock.log). The phase preparations are assumed. No absolute unit or physical switching time follows.

## CL-322 · Executable inputs

The [native parser and proofs](https://github.com/antaris82/CNNA-Research/tree/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/measurement_prototype/execproof) and [separate standard-library comparison](https://github.com/antaris82/CNNA-Research/tree/e43c4db46ade7de13253370d911426d110a5684b/knowledge/reports/PAPER_E/parser_reference) live on the K9 prototype review branch. Both executable entry points use only `propext`. The grammar and decoding theorems use at most `propext` and `Quot.sound`. The reference equality inherits `Classical.choice` through the named Lean standard parser. This does not enter the drivers.

## CL-323 · Automatic TreeN ring certificates

[NativeRingMacro](NativeRingMacro.lean) uses the [integrated certificate](../../../../PHASE_III/Phase3_0212/NativeRingCertificate.lean) from the CL-27 work. In the [historical implementation](../../../../candidates/CL-27/0c2093a1c86b4e9ca9b371447ed5d1ee/NativeRingTactic.lean), five declarations reach choice via the metaprogramming infrastructure, including the message and state types. The [path report](ring.log) separates this from the axioms of generated proof terms.

The replacement builds a valuation while reading both sides. A witness of `Val s x t a` proves that the input list extends to the output list and that every further suffix still evaluates polynomial $a$ to $x$. TreeN indices are constructed using zero and successor. Composition preserves earlier lookups. The final tactic uses either `polyCheck_sound` or `fast_sound` and checks the Boolean identity by reduction. [Examples](RingExamples.lean) cover both paths. Five applications occur in the two proofs above. The macro handles addition, multiplication, unary minus and ring constants, with other terms usable as atoms. Completeness and performance on arbitrary input are open.

[Compatibility replay](corpus.log) used the historical import name and the new implementation up to comments and whitespace. The eight calling sources stayed byte-identical. All 60 calls compiled and nine modules replayed. Two false test goals failed. The [sealed certificate-only source check](../../../../candidates/CL-27/5552422826914b14a2b3864e80670f31/audit.py) excludes macros. That candidate, the production libraries and the gate remain unchanged. This study tests a separate automation layer.

## Reproduction and evidence

Use Lean 4.35.0 and the pinned dependencies for [the reservoir](../omega_reservoir/README.md) and CL-303. Include the compiled support, reservoir and Review 17 objects, the CL-303 ClockDrift closure and the Lake production library on an absolute `LEAN_PATH`. Copy only the seven Lean sources from this directory into an empty working directory. Then run the following there.

```sh
set -eu
export LEAN_PATH="$PWD:$LEAN_PATH"
for m in NativeRingMacro RingExamples PairBudget OutletBudget VanishingDark CapacityComparison ClockRatio
do
    lean -j2 -DwarningAsError=true -o "$m.olean" "$m.lean"
    leanchecker --verbose "$m"
done
```

[The targeted run](replay.log) covered all 215 declarations of these seven sources, including generated helper declarations. Only `propext` and `Quot.sound` occurred. The comparison and macro checks are author evidence. Independent review, a sealed host candidate and physical validation remain outstanding.
