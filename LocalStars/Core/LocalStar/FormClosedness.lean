module

public import LocalStar.CompletionLifting
public import LocalStar.FinCoerciveB1
public import LocalStar.GreenIdentify
public import LocalStar.L2Match

@[expose] public section

/-!
# Task 07 — §5. Transfer to `L2C b`, `FD b`, `HE b`, and closedness of the energy form

* `cdist2_transfer_le`, `cauchyMod_transfer`: the Task 06 transfer maps `Comp.transfer` of a proved
  domination `Q₁ ≤ 2^r Q₂` are Lipschitz for the completed squared distance (explicit moduli).
* `complete_transfer`: unrestricted completeness passes along two opposite dominations.
* `fd_complete_iff_l2` (**every `b`**) and `he_complete_iff_l2` (**`b ≥ 2`**, through the existing
  coercivity `dom_l2_energy`): the unrestricted completeness statements of the three spaces coincide.
* `FormClosed b := CompComplete (formForm b)` — **unrestricted closedness of the energy form**: the
  form domain (the same Task 06 energy plus the vertex pairing) is complete for the form norm
  `‖u‖₂² + 𝓔(u)`.  Proved: `FormClosed b ↔ CompComplete (l2Form b)`; `FinPotChoice b → FormClosed b`;
  `FormClosed b → TreeR.UnrestrictedCompleteness QStar`.  `FormClosed b` itself is **OPEN**.
* `task07_*` bundle the results; `task07_preserved` restates the Task 06 interfaces verbatim.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ maxN)

namespace LocalStar

namespace Energy

open FTree Ground Green

variable {b : TreeN}

/-! ## Transfer of distances, Cauchy sequences and completeness -/

section Transfer

variable {Q₁ Q₂ : PosForm b} {r s : TreeN}

theorem transfer_sub (h : Q₁.Dom Q₂ r) (x y : Comp Q₂) :
    Comp.sub (Comp.transfer h x) (Comp.transfer h y) = Comp.transfer h (Comp.sub x y) := by
  unfold Comp.sub
  rw [transfer_add, transfer_neg]

/-- **The transfer map is Lipschitz** for the completed squared distance. -/
theorem cdist2_transfer_le (h : Q₁.Dom Q₂ r) (x y : Comp Q₂) {e : QStar} (hxy : cdist2 x y ≤ ofQ e) :
    cdist2 (Comp.transfer h x) (Comp.transfer h y) ≤ ofQ (natCast (twoPow r) * e) := by
  unfold cdist2
  rw [transfer_sub]
  refine TreeR.le_trans (cnorm2_transfer_le h h (Comp.sub x y)) ?_
  rw [ofQ_mul]
  have h0 : (𝟘 : TreeRStar) ≤ ofQ (natCast (twoPow r)) := by
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (natCast_nonneg _)
  exact TreeR.mul_le_mul_of_nonneg_left h0 hxy

theorem cdist2_transfer_eps (h : Q₁.Dom Q₂ r) {x y : Comp Q₂} {k : TreeN}
    (hxy : cdist2 x y ≤ ofQ (eps (r + k) * eps (r + k))) :
    cdist2 (Comp.transfer h x) (Comp.transfer h y) ≤ ofQ (eps k * eps k) :=
  TreeR.le_trans (cdist2_transfer_le h x y hxy) (ofQ_le_ofQ (twoPow_epsq_le r k))

/-- Quotient-class Cauchy sequences are transferred, with modulus `k ↦ ν (r + k)`. -/
theorem cauchyMod_transfer (h : Q₁.Dom Q₂ r) {f : TreeN → Comp Q₂} {ν : TreeN → TreeN}
    (hc : CompCauchyMod Q₂ f ν) :
    CompCauchyMod Q₁ (fun i => Comp.transfer h (f i)) (fun k => ν (r + k)) :=
  fun k i j hi hj => cdist2_transfer_eps h (hc (r + k) i j hi hj)

/-- **Unrestricted completeness transfers along two opposite dominations.** -/
theorem complete_transfer (h : Q₁.Dom Q₂ r) (h' : Q₂.Dom Q₁ s) (hc : CompComplete Q₂) :
    CompComplete Q₁ := by
  intro f ν hf
  obtain ⟨L, hL⟩ := hc _ _ (cauchyMod_transfer h' hf)
  refine ⟨Comp.transfer h L, fun k => ?_⟩
  obtain ⟨N, hN⟩ := hL (r + k)
  refine ⟨N, fun i hi => ?_⟩
  have h1 := cdist2_transfer_eps h (hN i hi)
  rw [transfer_transfer h' h] at h1
  exact h1

end Transfer

/-! ## The three spaces -/

/-- **Form domain ↔ `ℓ²`** (every `b`): the unrestricted completeness statements coincide. -/
theorem fd_complete_iff_l2 (b : TreeN) :
    (CompComplete (formForm b) → CompComplete (l2Form b)) ∧
      (CompComplete (l2Form b) → CompComplete (formForm b)) :=
  ⟨complete_transfer (dom_l2_form b) (dom_form_l2 b),
    complete_transfer (dom_form_l2 b) (dom_l2_form b)⟩

/-- **Energy space ↔ `ℓ²`** (`b ≥ 2`, existing coercivity). -/
theorem he_complete_iff_l2 {b : TreeN} (hb : PathLT TreeN.one b) :
    (CompComplete (energyForm b) → CompComplete (l2Form b)) ∧
      (CompComplete (l2Form b) → CompComplete (energyForm b)) :=
  ⟨complete_transfer (dom_l2_energy hb) (dom_energy_l2 b),
    complete_transfer (dom_energy_l2 b) (dom_l2_energy hb)⟩

/-- **Unrestricted closedness of the (Task 06) energy form**: completeness of the form domain for
the form norm `‖u‖₂² + 𝓔(u)`.  A proposition; it is not asserted. -/
def FormClosed (b : TreeN) : Prop := CompComplete (formForm b)

theorem formClosed_iff_l2 (b : TreeN) :
    (FormClosed b → CompComplete (l2Form b)) ∧ (CompComplete (l2Form b) → FormClosed b) :=
  fd_complete_iff_l2 b

/-! ## Point-value control and the root unit potential -/

theorem l2_evalBound (b : TreeN) : (l2Form b).EvalBound TreeN.zero := fun u x => by
  refine le_trans (sq_le_pair0 u x) ?_
  have h := mul_le_mul_of_nonneg_right (pair0_nonneg u) one_le_twoPow_zero
  rw [one_mul] at h
  exact h

theorem form_evalBound (b : TreeN) : (formForm b).EvalBound TreeN.zero := fun u x => by
  refine le_trans (l2_evalBound b u x) (mul_le_mul_of_nonneg_left (natCast_nonneg _) ?_)
  show pair0 u u ≤ energy0 u + pair0 u u
  have h := add_le_add_right (pair0 u u) (energy0_nonneg u)
  rw [zero_add] at h
  exact h

theorem rootPot_root (b : TreeN) : (ballPot b TreeN.zero).fn [] = 𝟙 :=
  ballPot_in (x := []) (TreeN.zero_le _)

/-! ## Necessity of the scalar principle for each space -/

theorem l2_scalar (b : TreeN) (h : CompComplete (l2Form b)) : TreeR.UnrestrictedCompleteness QStar :=
  scalarComplete_of_compComplete (l2_evalBound b) _ (rootPot_root b) h

theorem formClosed_scalar (b : TreeN) (h : FormClosed b) : TreeR.UnrestrictedCompleteness QStar :=
  scalarComplete_of_compComplete (form_evalBound b) _ (rootPot_root b) h

theorem he_scalar {b : TreeN} (hb : PathLT TreeN.one b) (h : CompComplete (energyForm b)) :
    TreeR.UnrestrictedCompleteness QStar :=
  scalarComplete_of_compComplete (energy_evalBound hb) _ (rootPot_root b) h

/-! ## Bundled Task 07 statements -/

/-- **Task 07, A–C (generic, every finite positive form `Q`)**: exact characterization of
unrestricted completeness of `Comp Q`, equivalence of the two output forms, and the proved
sufficient premises. -/
theorem task07_generic (Q : PosForm b) :
    ((CompComplete Q → CompCauchyApprox Q) ∧ (CompCauchyApprox Q → CompComplete Q)) ∧
      ((CompCompleteMod Q → CompComplete Q) ∧ (CompComplete Q → CompCompleteMod Q)) ∧
      (CompCauchyLifting Q → CompCompleteMod Q) ∧
      (CompSeqLifting Q → CompCompleteMod Q) ∧
      (FinPotChoice b → CompCompleteMod Q) ∧
      (ChoiceNN → CompComplete Q → CompModFreeComplete Q) ∧
      (∀ (f : TreeN → Comp Q) (ν : TreeN → TreeN), CompCauchyMod Q f ν →
        (∃ r : TreeN → MC Q, ∀ i, cls (r i) = f i) →
          ∃ (L : Comp Q) (μ : TreeN → TreeN), CompConvMod f L μ) :=
  ⟨complete_iff_approx, completeMod_iff_complete, complete_of_cauchyLifting,
    fun h => complete_of_cauchyLifting (cauchyLifting_of_seqLifting h), complete_of_finPotChoice,
    modFree_of_choiceNN, fun _ _ hc h => complete_of_exists_lift hc h⟩

/-- **Task 07, E (the three spaces)**: the form domain and `ℓ²` statements coincide for every `b`;
the energy and `ℓ²` statements coincide for `b ≥ 2`; each implies the Foundation's open scalar
completeness; `FinPotChoice b` suffices for all three. -/
theorem task07_spaces :
    (∀ b : TreeN, (FormClosed b → CompComplete (l2Form b)) ∧ (CompComplete (l2Form b) → FormClosed b)) ∧
      (∀ {b : TreeN}, PathLT TreeN.one b →
        (CompComplete (energyForm b) → CompComplete (l2Form b)) ∧
          (CompComplete (l2Form b) → CompComplete (energyForm b))) ∧
      (∀ b : TreeN, CompComplete (l2Form b) → TreeR.UnrestrictedCompleteness QStar) ∧
      (∀ b : TreeN, FormClosed b → TreeR.UnrestrictedCompleteness QStar) ∧
      (∀ {b : TreeN}, PathLT TreeN.one b →
        CompComplete (energyForm b) → TreeR.UnrestrictedCompleteness QStar) ∧
      (∀ b : TreeN, FinPotChoice b →
        FormClosed b ∧ CompComplete (l2Form b) ∧ CompComplete (energyForm b)) :=
  ⟨formClosed_iff_l2, fun hb => he_complete_iff_l2 hb, l2_scalar, formClosed_scalar,
    fun hb => he_scalar hb, fun _ hc =>
      ⟨completeMod_iff_complete.1 (complete_of_finPotChoice hc),
        completeMod_iff_complete.1 (complete_of_finPotChoice hc),
        completeMod_iff_complete.1 (complete_of_finPotChoice hc)⟩⟩

/-- **Task 07, F (regression)**: the Task 06 interfaces, restated with their exact statements. -/
theorem task07_preserved :
    (∀ {Q : PosForm b} (T : Tower Q) (k i : TreeN), PathLE (T.ν (succ (succ (succ k)))) i →
        cdist2 (cls (T.r i)) T.limit ≤ ofQ (eps k * eps k)) ∧
      (∀ {Q : PosForm b} (X : MC Q) (k n : TreeN), PathLE (X.mod k) n →
        cdist2 (cls X) (embed Q (X.seq n)) ≤ ofQ (eps k * eps k)) ∧
      (∀ {Q : PosForm b} (X : MC Q), cnorm2 (cls X) = 𝟘 ↔ cls X = Comp.zero Q) ∧
      (∀ x : FD b, l2ToFD b (fdToL2 b x) = x) ∧
      (∀ z : L2C b, fdToL2 b (l2ToFD b z) = z) ∧
      (∀ x y : FD b, fdToL2 b x = fdToL2 b y → x = y) ∧
      (∀ x : FD b, cnorm2 x = cnorm2 (fdToL2 b x) + l2Energy (fdToL2 b x)) ∧
      (∀ hb : PathLT TreeN.one b, ∀ x : HE b, l2ToHE b (heToL2 hb x) = x) ∧
      (∀ hb : PathLT TreeN.one b, ∀ z : L2C b, heToL2 hb (l2ToHE b z) = z) ∧
      (PathLT TreeN.one b → ∀ z : L2C b,
        ofQ (cLow b) * cnorm2 z ≤ l2Energy z ∧ l2Energy z ≤ ofQ (cUp b) * cnorm2 z) ∧
      (∀ (hb : PathLT TreeN.one b) (φ : Charge b) (x : Word (Child b)),
        evalC (energy_evalBound hb) (uphi hb φ) x = ofQ (Green φ x)) ∧
      (∀ (hb : PathLT TreeN.one b) (φ ψ : Charge b), cpair (uphi hb φ) (uphi hb ψ) = ofQ (pairG φ ψ)) ∧
      (∀ (hb : PathLT TreeN.one b) (φ : Charge b) (v : FinPot b),
        cpair (uphi hb φ) (embed (energyForm b) v) = ofQ (srcPair φ v.fn)) ∧
      (∀ (hb : PathLT TreeN.one b) (φ : Charge b) (z : HE b),
        (∀ v : FinPot b, cpair z (embed (energyForm b) v) = ofQ (srcPair φ v.fn)) → z = uphi hb φ) :=
  ⟨fun T k i hi => T.converges k i hi, fun X k n hn => density X k n hn,
    fun X => cpair_self_eq_zero X, fd_l2_left, fd_l2_right, fun _ _ h => form_closable h,
    fdNorm_split, fun hb x => he_l2_left hb x, fun hb z => he_l2_right hb z,
    fun hb z => l2Energy_bounds hb z, fun hb => evalC_uphi hb, fun hb => cpair_uphi hb,
    fun hb => weak_identity hb, fun hb => weak_unique hb⟩

end Energy

end LocalStar
end
