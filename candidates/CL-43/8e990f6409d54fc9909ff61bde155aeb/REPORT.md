## Statement and scope

CL-43 / P46, native Lean 4.35.0, claim 8e990f6409d54fc9909ff61bde155aeb, base 69b6245d2d2046edf9d82338a7b2efd51493698f. The pair formulation of LLPO says that for two Boolean tests, if a hit in each is impossible, then one test has no hits. It is equivalent to the real zero-product disjunction
$$
\forall x,y,\quad xy=0\ \Longrightarrow\ x=0\ \lor\ y=0.
$$
The equivalence is on the existing constructive completion \(\texttt{TreeR}\), over any supplied native ordered rational field instance. No omniscience principle is added to the environment.

At a fixed admissible binary site and registered horizon, let \(L(x,y),R(x,y)\) be the actual two calibrated register energies. Their product vanishes iff \(xy=0\), and also iff they cannot both be positive. The implication from their vanishing product to the disjunction that one energy is zero is itself equivalent to pair LLPO. The same logical boundary holds for the existing sky scalar squared defects and for the actual scalar-calibrated sky pairings. No conclusion that exactly one energy is positive is asserted.

## Reuse and dependencies

- `TreeAnalysis.ApartnessStrength`: `ZeroProductDisjunction`, `exists_regular_rep`, `gapTest`, `apart_of_gap`, `eq_zero_of_no_gap`, `markovReal` and its hit/zero detection. No new number carrier or parallel decision infrastructure.
- `Phase3_0187.GenesisDRPSourceCalibration`: `ff_drp_source_calibrated_register_energy`; `Phase3_0198.GenesisDRPRecordLogic`: single-lane calibration and zero equivalence. G742 already covers distinct finite ray-cut decisions; it does not provide the pair disjunction.
- `Phase3_0204.FoilSkyLogicalCalibration`: `ff_sky_defect_zero_iff` and `ff_sky_scalar_calibration`. The latter identifies the actual pairing as twice the native squared defect. None of the earlier individual W/LPO/Markov calibrations settles the pair disjunction.

## Derivation and countercheck

In the forward direction, use two regular representatives inside Prop. A simultaneous gap in both contradicts product-zero because multiplication preserves apartness. Pair LLPO makes one test gap-free; regularity then gives equality to zero. Conversely, encode both searches by the existing `markovReal`. If their product were apart from zero, both factors would be apart, yielding a hit on each test. Tightness makes the product zero, and a disjunctive zero-product premise therefore yields a no-hit disjunction. This uses constructive apartness and does not infer a witness from mere inequality.

The calibrated transfer uses only constructive nonzero-product stability and the exact zero-reflection of each readout. For nonnegative \(l,r\), \(lr=0\) is equivalent to \(\neg(0<l\land0<r)\) without LLPO; upgrading it to \(l=0\lor r=0\) is the distinct LLPO-equivalent statement. Zero source supplies a concrete two-dark register run even though product-zero holds. These are restrictions on what can be inferred from readouts, not a physical event-selection mechanism, and neither a stochastic law nor exact-one selection follows from LLPO.

## Primary sources

Hannes Diener, *Constructive Reverse Mathematics*, [Habilitationsschrift](https://dspace.ub.uni-siegen.de/bitstream/ubsi/1306/1/Habilitationsschrift_Hannes_Diener.pdf), §1.4 Propositions 1.4.1 and 1.4.2(4), and the generalized argument in Proposition 8.1.2. The source distinguishes the pair De Morgan form from its real-algebraic consequences and identifies zero-product disjunction as a known equivalence. Unlike the generalized proof there, this two-input proof does not choose countably many located comparisons; the regular representatives give explicit Boolean tests. Here the evidence is the checked realization using the project's existing completion, followed by two native response calibrations; the abstract LLPO classification is not claimed as new.

## Implementation and build evidence

- `PairLLPO.lean`: `cl43_pair_llpo_zero_product`, product-zero transport, and constructive equivalence with simultaneous-positive exclusion for nonnegative readouts.
- `CalibratedPairLLPO.lean`: actual register-product equivalence, `cl43_record_exclusion_to_zero_iff`, zero-source counterexample, and the sky-defect and actual sky-pairing equivalences.
- `build.log` records pinned Lean 4.35.0, exact source hashes, both registered dependency targets (1,107 jobs), and both modules compiled in an isolated temporary directory with exit 0. An unused premise was removed after the first draft build; the final candidates emit no warnings. The independent axiom probe of all 18 public declarations found only propext and Quot.sound. No full build or integration.

## Result and remaining obligations

Solved as an isolated native candidate. No newly required child. Simultaneous-positive exclusion and the zero disjunction are kept separate; selecting or producing a detector event is outside this claim. Next: independent verification and only then integration.

## Integration and paper placement

Standalone candidate. Place near P46 with the logical equivalence and each named response calibration separately stated. No production imports, catalogue, or workflow changed.
