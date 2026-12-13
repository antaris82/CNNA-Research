module

public import LocalStar.HistoryInterface
public import LocalStar.Tests

@[expose] public section

/-!
# Task 13 — regression controls (`b = 1, 2, 4`)

These are instances of the universal theorems of `HistoryStarComposition` and
`HistoryInterface`, not substitutes for them.

* two composition histories of the same two-star network (`b = 1, 2, 4`): same final operator,
  opposite second-order observables `±1`;
* interface retained-then-eliminated versus direct elimination (`b = 1, 2, 4`): the stepwise
  history has `Ω = 1 + 1/(b+1)` at `(e_{c::c::v}, e_v)`, the direct one has `Ω = 0`;
* Schur/commutator incompatibility at `b = 1` (where `[Schur K₁, Schur K₀]` has entry `0`) and
  at `b = 4`;
* the exceptional commuting pair `C₁₂ = 0` at `b = 1`;
* degeneracy of the composed alternating forms, absence of complex structures on `UV b`, and
  failure of descent of the local complex structure through interface elimination (`b = 4`).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.Task13Tests

open LocalStar LocalStar.Tests

/-! ## Two composition histories of the same final network -/

/-- `b = 1`: both histories end in `K₁ = L_left + L_right`; their first steps differ. -/
theorem b1_same_final : (∀ x y, K1 c1 x y = Lleft c1 x y + Lright c1 x y) ∧
    Lleft c1 UV.left UV.left ≠ Lright c1 UV.left UV.left :=
  starHist_same_final c1

theorem b1_omega : uOmega (uIncs (K1 c1) (starHistL c1)) (UV.right c1) UV.left = 𝟙 ∧
    uOmega (uIncs (K1 c1) (starHistR c1)) (UV.right c1) UV.left = -𝟙 :=
  ⟨(starHist_omega_differ c1).2.1, (starHist_omega_differ c1).2.2.1⟩

theorem b2_omega_differ : uOmega (uIncs (K1 c2a) (starHistL c2a)) (UV.right c2a) UV.left ≠
    uOmega (uIncs (K1 c2a) (starHistR c2a)) (UV.right c2a) UV.left :=
  (starHist_omega_differ c2a).2.2.2

theorem b4_omega_differ : uOmega (uIncs (K1 c4a) (starHistL c4a)) (UV.right c4a) UV.left ≠
    uOmega (uIncs (K1 c4a) (starHistR c4a)) (UV.right c4a) UV.left :=
  (starHist_omega_differ c4a).2.2.2

/-- `b = 4`: the composition cross term is not a transport of a local operator. -/
theorem b4_cross_new : ¬ ∃ X : Op four, ∀ x y,
    ucomm (uSumL (uIncs (K1 c4a) [Lleft c4a])) (uSumL (uIncs (Lleft c4a) [uZero])) x y =
      tr X x y :=
  (starHistL_cross_new c4a).2

/-- `b = 2`: disjoint primitive edge sets, yet noncommuting star Laplacians. -/
theorem b2_edge_disjoint_noncomm : ucomm (Lright c2a) (Lleft c2a) (UV.right c2a) UV.left = 𝟙 :=
  (edge_disjoint_not_commuting c2a).2.2.2

/-! ## Interface retained then eliminated versus direct elimination -/

theorem b1_ifHist : uOmega (uIncs (K2 c1) (ifHistElim c1)) (UV.right c1) UV.left =
    𝟙 + inv (natCast (TreeN.succ TreeN.one)) ∧
    uOmega (uIncs (K2 c1) ifHistDirect) (UV.right c1) UV.left = 𝟘 :=
  ⟨ifHistElim_omega_entry c1, ifHistDirect_omega c1 _ _⟩

theorem b2_ifHist_ne : uOmega (uIncs (K2 c2a) (ifHistElim c2a)) (UV.right c2a) UV.left ≠ 𝟘 :=
  ifHistElim_omega_ne c2a

/-- `b = 4`: `Ω = 1 + 1/5` for the stepwise history; `Σ_C` differs from the direct history. -/
theorem b4_ifHist : uOmega (uIncs (K2 c4a) (ifHistElim c4a)) (UV.right c4a) UV.left =
    𝟙 + inv (natCast (TreeN.succ four)) ∧
    uSigma (K2 c4a) (ifHistElim c4a) (UV.right c4a) UV.left ≠
      uSigma (K2 c4a) ifHistDirect (UV.right c4a) UV.left :=
  ⟨ifHistElim_omega_entry c4a, ifHist_sigma_ne c4a⟩

/-! ## Schur reduction versus commutators -/

/-- `b = 1`: the restricted commutator has entry `1`, the commutator of Schur complements `0`. -/
theorem b1_schur_comm : dropW c1 (C10 c1) (UV.right c1) UV.left = 𝟙 ∧
    ucomm (uschurAt c1 (K1 c1)) (uschurAt c1 K0) (UV.right c1) UV.left = 𝟘 := by
  refine ⟨(schur_comm_incompatible c1).1, ?_⟩
  rw [(schur_comm_incompatible c1).2.1]
  show -inv (natCast (TreeN.succ TreeN.one)) * (natCast TreeN.one + -𝟙) = 𝟘
  rw [natCast_one, add_neg_cancel, mul_zero]

theorem b4_schur_comm : dropW c4a (C10 c4a) (UV.right c4a) UV.left ≠
    ucomm (uschurAt c4a (K1 c4a)) (uschurAt c4a K0) (UV.right c4a) UV.left :=
  (schur_comm_incompatible c4a).2.2

theorem b4_pivots_zero : C10 c4a (shared c4a) (shared c4a) = 𝟘 ∧
    C20 c4a (shared c4a) (shared c4a) = 𝟘 ∧ C12 c4a (shared c4a) (shared c4a) = 𝟘 :=
  ⟨(historical_pivots_zero c4a).1, (historical_pivots_zero c4a).2.1,
    (historical_pivots_zero c4a).2.2.1⟩

/-- `b = 1`: the exceptional commuting pair. -/
theorem b1_C12_zero : UIsZero (C12 c1) := C12_zero_one c1

/-! ## Forms and complex structures -/

theorem b4_forms_degenerate (U : UV four → QStar) :
    uform (C10 c4a) U (fun _ => 𝟙) = 𝟘 ∧ uform (C20 c4a) U (fun _ => 𝟙) = 𝟘 ∧
      uform (C12 c4a) U (fun _ => 𝟙) = 𝟘 :=
  composed_forms_degenerate c4a U

theorem b4_form_history : uform (uOmega (uIncs (K1 c4a) (starHistL c4a))) (indR c4a) indL = 𝟙 ∧
    uform (uOmega (uIncs (K1 c4a) (starHistR c4a))) (indR c4a) indL = -𝟙 :=
  ⟨(starHist_form_opposite c4a).2.1, (starHist_form_opposite c4a).2.2⟩

theorem b2_no_complex : ¬ ∀ (U : UV TreeN.two → QStar) x, uact (C10 c2a) (uact (C10 c2a) U) x = -U x :=
  (composed_no_complex c2a).1

theorem b4_histJ_no_descent : histJ c4a c4b c4a c4a = 𝟘 ∧
    ¬ ∀ l, cact (dropC c4a (histJ c4a c4b)) (cact (dropC c4a (histJ c4a c4b)) (delta c4a 𝟙)) l =
      -delta c4a 𝟙 l :=
  ⟨(histJ_interface_no_descent (fun e => c4_ne e.symm)).2.1,
    (histJ_interface_no_descent (fun e => c4_ne e.symm)).2.2⟩

end LocalStar.Task13Tests
