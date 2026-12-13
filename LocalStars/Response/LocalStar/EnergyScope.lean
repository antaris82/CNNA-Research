module

public import LocalStar.FinCoerciveB1
public import LocalStar.GreenIdentify
public import LocalStar.L2Match

@[expose] public section

/-!
# Task 06 — scope: the constructive energy completion of the derived Green operator

**Kernel-proved (no hypotheses beyond those displayed).**

* A1–A2 (`FinEnergy`): the carrier `FinPot b` of finitely supported potentials with witness-
  independent extensional equality; the global edge polarization `ebil0` (each parent→child edge
  counted **once**, unit conductance — the Task 03–05 convention), `energy0`, `pair0`; bilinearity,
  symmetry, nonnegativity, carrier and zero-extension invariance, agreement with `energyT`.
* A3 (`FinCoercive`, `FinCoerciveB1`): `c_b S₀ ≤ E₀ ≤ C_b S₀` with `c_b = (b−1)²/(2(b+1))`,
  `C_b = 2(b+1)` for `b ≥ 2`; positive definiteness for every `b ≥ 1`; for `b = 1` no positive
  constant works (explicit ball indicators: `E₀ = 1`, `S₀ = k+1`).
* B4–B6 (`GreenCross`): zero-extended grounded solutions `ugr`, their energies `= Egr`, the finite
  Green identity, nested orthogonality `𝓔₀(u_j,u_k) = Egr_k` (`k ≤ j`), the Pythagorean identity
  `E₀(u_j − u_k) = Egr_j − Egr_k`, and the explicit energy-Cauchy modulus `gmod`.
* C7–C9 (`ModCompletion`, `EnergySpace`): the tracked completion `Comp Q` of `F₀(b)` for any
  proved finite positive form, energy-null quotient, well-defined operations, faithful embedding,
  completed pairing `cpair` in `TreeRStar` with explicit moduli, density, tracked-tower
  completeness; the energy completion `HE b` and continuous point evaluation (`b ≥ 2`).
* D10–D12 (`GreenIdentify`): the canonical class `uphi φ` (independent of carrier and cutoff),
  `𝓔(u_φ,u_ψ) = ⟨φ,ψ⟩_G`, `evalC (u_φ) x = Green φ x`, pointwise convergence of `ugr` to `Green φ`,
  the weak identity and uniqueness in `HE b`.
* D13 (`L2Match`): the tracked `ℓ²` completion `L2C b`, the energy as a bounded (`≤ C_b`) form on
  it, identification of the form-norm completion with `L2C b` (tracked closedness / closability),
  and for `b ≥ 2` the matched norms `c_b ‖z‖² ≤ 𝓔(z) ≤ C_b ‖z‖²` and `HE b ≅ L2C b`.

**Completeness notion.** Every completeness statement is the *tracked* one (`Tower`: explicitly
given representatives and modulus).  Completeness for arbitrary sequences of quotient classes would
need a representative-selection principle (`TreeAnalysis.SequenceLifting`), which is **not** used
and **not** proved: the unrestricted closed-form / Hilbert-space status remains OPEN.  No
self-adjoint operator, spectrum or Markov/Dirichlet-form property is claimed.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ)

namespace LocalStar

namespace Energy

open FTree Ground Green

variable {b : TreeN}

/-- **Task 06, A3 bundled**: rational coercivity for `b ≥ 2`; for `b = 1`, definiteness without a
uniform constant. -/
theorem task06_A3 :
    (∀ {b : TreeN}, PathLT TreeN.one b → 𝟘 < cLow b ∧
        ∀ u : FinPot b, cLow b * pair0 u u ≤ energy0 u ∧ energy0 u ≤ cUp b * pair0 u u) ∧
      (∀ u : FinPot TreeN.one, energy0 u = 𝟘 → ∀ x, u.fn x = 𝟘) ∧
      ¬ ∃ c : QStar, 𝟘 < c ∧ ∀ u : FinPot TreeN.one, c * pair0 u u ≤ energy0 u :=
  ⟨fun hb => coercive_bounds hb, fun _ h => energy0_pos_def_b1 h, not_coercive_b1⟩

/-- **Task 06, B bundled**: cross energy, Pythagoras and the explicit energy-Cauchy modulus for the
actual zero-extended grounded solutions. -/
theorem task06_cross (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (φ : Charge b) (hs : ∀ z, InL z φ.supp → InL z B.list) :
    (∀ j k : TreeN, PathLE k j → ebil0 (ugr N j B φ) (ugr N k B φ) = Egr N k B φ.fn ∧
        energy0 ((ugr N j B φ).sub (ugr N k B φ)) = Egr N j B φ.fn + -Egr N k B φ.fn) ∧
      (∀ p i j : TreeN, PathLE (gmod N B φ p) i → PathLE (gmod N B φ p) j →
        energy0 ((ugr N i B φ).sub (ugr N j B φ)) ≤ eps p * eps p) :=
  ⟨fun _ _ h => ⟨ugr_cross_nested hb hN φ hs h, ugr_pythagoras hb hN φ hs h⟩,
    fun p i j hi hj => ugr_cauchy hb hN φ hs p i j hi hj⟩

/-- **Task 06, D bundled** (`b ≥ 2`): the canonical energy class of the Green potential has
completed energy pairing `⟨φ,ψ⟩_G`, point values `Green φ x`, satisfies the weak identity, and is
the unique energy class doing so. -/
theorem task06_green (hb : PathLT TreeN.one b) :
    (∀ φ ψ : Charge b, cpair (uphi hb φ) (uphi hb ψ) = ofQ (pairG φ ψ)) ∧
      (∀ (φ : Charge b) (x : Word (Child b)),
        evalC (energy_evalBound hb) (uphi hb φ) x = ofQ (Green φ x)) ∧
      (∀ (φ : Charge b) (v : FinPot b),
        cpair (uphi hb φ) (embed (energyForm b) v) = ofQ (srcPair φ v.fn)) ∧
      (∀ (φ : Charge b) (z : HE b),
        (∀ v : FinPot b, cpair z (embed (energyForm b) v) = ofQ (srcPair φ v.fn)) → z = uphi hb φ) :=
  ⟨cpair_uphi hb, evalC_uphi hb, weak_identity hb, weak_unique hb⟩

/-- **Task 06, D13 bundled (tracked)**: on the tracked `ℓ²` completion the completed energy is
bounded for every `b`, the form-norm completion is identified with it (closability), and for
`b ≥ 2` the energy norm and the `ℓ²` norm are equivalent with the constants `c_b`, `C_b`. -/
theorem task06_closed :
    (∀ (b : TreeN) (z : L2C b), l2Energy z ≤ ofQ (cUp b) * cnorm2 z) ∧
      (∀ (b : TreeN) (x y : FD b), fdToL2 b x = fdToL2 b y → x = y) ∧
      (∀ (b : TreeN) (z : L2C b), fdToL2 b (l2ToFD b z) = z) ∧
      (∀ (b : TreeN) (x : FD b), cnorm2 x = cnorm2 (fdToL2 b x) + l2Energy (fdToL2 b x)) ∧
      (∀ {b : TreeN} (hb : PathLT TreeN.one b) (z : L2C b),
        ofQ (cLow b) * cnorm2 z ≤ l2Energy z ∧ heToL2 hb (l2ToHE b z) = z) :=
  ⟨fun _ z => l2Energy_le z, fun _ _ _ h => form_closable h, fun _ z => fd_l2_right z,
    fun _ x => fdNorm_split x, fun hb z => ⟨l2Energy_ge hb z, he_l2_right hb z⟩⟩

end Energy

end LocalStar
end
