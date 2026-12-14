# CL-51 / P59: three-output phase instrument with reversible dilation

## Statement and scope

Claim `fd964c16419e4d93997dc6f9b1df2ba2`, source commit `27b10740c728f7f579891d056445d8de416205c6`, Lean 4.35.0. For every anchoring `p : OmegaNode TreeN.zero` and actual lateral site `g : FFLateralSite`, let $H$ be the native named energy completion, $P$ its `ffPhaseOutput g` cut projection, $Q=I-P$ the residual, and $U$ the existing forward `ffLateralLimit p g false`. On all of $H$, including inputs not fixed by $P$, the native branch vector is

$$
Vx=\big(Qx,\tfrac12(Px+UPx),\tfrac12(Px-UPx)\big).
$$

The three squared energies are nonnegative, sum to the complete input energy, and the two phase energies are the exact existing effects. The linear branch pairing is complete, not only the energy of each individual input. The embedding is the vacuum-column restriction of a two-sided invertible, pairing-preserving map on the enlarged native direct sum of three copies of $H$. There is no assumption $UP=PU$.

## Reuse and dependencies

`Phase3_0185.GenesisDRPDelayDilation` provides the prior two-copy map, its energy law, two-sided directional inverse construction and captured-vacuum phase comparison. `Phase3_0172.GenesisLateralNamed` provides the actual linear lateral step, including its additive, inverse and energy lemmas. `Phase3_0176.GenesisPersistentPhaseReadout` and `Phase3_0176.GenesisPhaseStationarity` provide actual effect values, dark phase input and the flat captured example; `Phase3_0105.Memory.cnnaMemory_residual_add` and the native projection geometry provide orthogonal splitting. The 0100 DetectorResponse effects use different factors: no identification is made. CL-50 concerns a different step and supplies no required lemma for this construction. Existing P59 evidence stops at the two-copy captured-input dilation; no existing source was found with this native three-copy routing, inverse and all-carrier branch identity.

## Derivation and countercheck

On the first two copies, route projections by $S(x,y)=(Qx+Py,Px+Qy)$. The identities $PQ=QP=0$, $P^2=P$, $Q^2=Q$ and orthogonality prove $S^2=I$ and pairing preservation. Leave its first output alone and apply the existing delay dilation to the second output and the third input. The inverse first applies the opposite-direction delay (not the same delay with the routing order unchanged), then reverses the router. For arbitrary pairs of triples, the pairing equality follows from the router identity and polarization of the additive delay's energy law. On $(x,0,0)$ this gives precisely $Vx$. The sum and difference of the two phase amplitudes recover $Px$ and $UPx$ without any outcome selection.

For actual dark input, both phase energies vanish and the residual carries all energy. For the actual sum of the dark inlet at parameter zero and the one-slot flat output, the three energies are exactly $(1,1/2,1/2)$, in residual/plus/minus order. These are simultaneous energies on the enlarged carrier, not three simultaneous detector events. The fixture refutes the stronger claim that the reversible split by itself makes all but one native branch vanish. The exact rational comparator covers noncommuting projection/rotation choices as well as trivial projections, both inverse directions, pairing and the three-output formula. It is not a substitute for the native source proof.

**Classical comparison.** In a compatible complex Hilbert realization with the same orthogonal $P$ and unitary $U$, write $K_0=Q$ and $K_\pm=(I\pm U)P/2$. Multiplying out gives $K_0^*K_0=Q$ and $K_+^*K_++K_-^*K_-=P$, since cross terms cancel and $U^*U=I$. Define $\mathcal I_i(\rho)=K_i\rho K_i^*$ for trace-class input. Complete positivity follows by conjugation by $K_i\otimes I$ at each finite matrix amplification, and trace cyclicity and the sum identity give trace preservation when all labels are included. Finite sums over subsets give the finite-label instrument. The direct-sum dilation has a unitary realization on the mathematical label space in this compatible model; that is not a tensor factorization of the native physical system. Conditioning on a given label with nonzero weight requires normalization; the construction does not choose a label or assign physical statistics.

## Primary sources

M. Ozawa, “Quantum Measurement, Information, and Completely Positive Maps,” [original preprint quant-ph/0107090](https://arxiv.org/pdf/quant-ph/0107090), §§4, 7–8: normalized operations, the indirect-measurement unitary formula (17), and complete positivity. The finite-label comparison specializes this framework; the native direct-sum construction and its exact underlying operators are not identified by that source. E. B. Davies and J. T. Lewis, “An operational approach to quantum probability,” *Commun. Math. Phys.* **17** (1970), 239–260, [DOI](https://doi.org/10.1007/BF01647093), is the historical instrument reference; the original endpoint was unavailable during this check, so the exact comparison above uses Ozawa's accessible original. No novelty inference is drawn from source availability.

## Implementation and build evidence

`PhaseInstrument.lean` imports only `Phase3_0185.GenesisDRPDelayDilation` and `Phase3_0105.Memory`. Its 19 public endpoints include `p59_route_involution`, `p59_inverse_forward`, `p59_forward_inverse`, `p59_dilation_pair`, `p59_branches_exact`, `p59_branches_pair_complete`, `p59_branches_energy_complete`, `p59_branches_initial_dark` and `p59_three_positive_branches_fixture`. All 19 were checked in `axioms.log`; only `propext` and `Quot.sound` appear. `build.log` lists exact targets, pinned compiler, exit status, and replay method in a detached baseline worktree. `exact_control.py` ran 8,748 rational test cases and one all-positive endpoint. No full production build or integrated host check was run.

## Result and remaining obligations

Candidate resolves the native full-carrier assembly and supplies a separate conditional CP and trace argument. No new blocking child was identified. A compatible complex realization remains a premise of this comparison, as already specified in P59. A physical implementation by a primitive word on one physical carrier, proof of a physical label register, or endogenous event selection are not asserted. Independent review, integration and integrated host validation are outstanding.

## Integration and paper placement

After independent review, place the native module after GenesisDRPDelayDilation in Paper E's phase-readout chain. Update P59 with the all-carrier three-copy dilation, native energy and pairing ledgers, native coexistence control, and the separately marked analytical CP comparison. Preserve the distinction from both the detector-response cut algebra of 0100 and exclusive event formation.
