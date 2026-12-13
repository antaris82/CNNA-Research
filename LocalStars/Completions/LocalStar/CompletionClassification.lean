module

public import LocalStar.GreenIdentify

@[expose] public section

/-!
# Part VI — duality on the existing energy completion (classification bundle)

This module adds **no new carrier**.  It records, as one checked statement, exactly which duality
facts are available on the existing tracked energy completion `HE b = Comp (energyForm b)`
(`EnergySpace`, `ModCompletion`), for `b ≥ 2` (`1 < b` in the intrinsic order `PathLT`).

* Carrier: modulated Cauchy data `MC (energyForm b)` modulo the energy-null relation `MRel`;
  convergence notion: explicit dyadic moduli; pairing `cpair` with values in `TreeRStar`.
* `V_fin^*` — finite source functionals `v ↦ srcPair φ v` on `F₀(b)` for a finitely supported
  charge `φ`.
* Representation in the completion (`completion_source_duality`):
  the functional `srcPair φ` is represented by the class `uphi φ` of the grounded Green potential
  (`weak_identity`), the representing class is unique (`weak_unique`), the completed pairing of two
  representers is the finite Green pairing (`cpair_uphi`), and point evaluation of the representer
  is the finite Green potential (`evalC_uphi`).
* `V_completed^*` / `V_completed'` — **not formalized**: no topology on functionals of `HE b` and
  no Riesz representation for arbitrary continuous functionals is constructed; only the source
  functionals above are represented.
* Finite-terminal compatibility: `klim_dual_inverse_projective` (existing) is the finite inverse
  of the duality and the Green kernel is its inverse (`klim_dual_surjective`).

Skew operators: no compatible family of finite skew operators with an energy bound has been
constructed, so no extension of a skew or complex structure to `HE b` is claimed (OPEN).
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT)

namespace LocalStar

namespace Green

open FTree Ground Shunt Energy

variable {b : TreeN}

/-- **Duality on the existing energy completion (b ≥ 2).**  For every finitely supported source
`φ`: (1) its source functional is represented in `HE b` by `uphi φ` against every finitely
supported test potential; (2) the representer is unique in `HE b`; (3) representers pair by the
finite Green pairing; (4) the representer's point values are the finite Green potential. -/
theorem completion_source_duality (hb : PathLT TreeN.one b) (φ : Charge b) :
    (∀ v : FinPot b, cpair (uphi hb φ) (Energy.embed (energyForm b) v) = ofQ (srcPair φ v.fn)) ∧
    (∀ z : HE b, (∀ v : FinPot b, cpair z (Energy.embed (energyForm b) v) = ofQ (srcPair φ v.fn))
      → z = uphi hb φ) ∧
    (∀ ψ : Charge b, cpair (uphi hb φ) (uphi hb ψ) = ofQ (pairG φ ψ)) ∧
    (∀ x : Word (Child b), evalC (energy_evalBound hb) (uphi hb φ) x = ofQ (Green φ x)) :=
  ⟨weak_identity hb φ, weak_unique hb φ, cpair_uphi hb φ, evalC_uphi hb φ⟩

/-- Two sources with the same functional on `F₀(b)` have the same representer. -/
theorem completion_rep_eq (hb : PathLT TreeN.one b) (φ ψ : Charge b)
    (h : ∀ v : FinPot b, srcPair φ v.fn = srcPair ψ v.fn) : uphi hb φ = uphi hb ψ :=
  weak_unique hb ψ (uphi hb φ) fun v => (weak_identity hb φ v).trans (congrArg ofQ (h v))

end Green

end LocalStar
end
