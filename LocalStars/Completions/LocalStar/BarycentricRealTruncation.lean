module

public import LocalStar.BarycentricRealCoordinates
public import LocalStar.BarycentricRealFlow

@[expose] public section

/-!
# Task 32C — finite real barycentric truncations of a real flow

For an independent real flow `F : RealFlow b` (module `LocalStar.BarycentricRealFlow`) and a depth
`N`, `truncR F N : BaryPtR b` is the finite real barycentric point with coefficients `w_F v` below
depth `N`, `F v` at depth `N` and `0` beyond (for `N = 0` the root carries mass one).  Proved here:

* T1–T3 finite support `ballL b N`, nonnegativity and total mass one (structure fields);
* T4 `realizeR_truncR_le` — exact realization of every edge up to depth `N`;
* T5 `realizeR_truncR_deep` — vanishing realization beyond depth `N`;
* T6 `realDist_truncR` — `realDist (t_N F) (t_{j+N} F) = Σ_{N < depth e ≤ j+N} F e`, with the
  symmetric form `realDist_symm` and the Cauchy corollary `realDist_truncR_le_of_mod`;
* S3 `baryPtR_rat_dense` — every finite real barycentric point is within `eps k` (real `L¹` edge
  distance) of an embedded rational barycentric point, for every precision `k`.

Nothing here refers to the completion `BaryComplete b`.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ)
open Word (depth)

namespace LocalStar

namespace SComplex

open FTree Ground Energy

variable {b : TreeN}

/-! ## The truncation as a finite real barycentric point -/

/-- **The depth-`N` finite real truncation** of a real flow. -/
def truncR (F : RealFlow b) (N : TreeN) : BaryPtR b where
  coef := truncCoefR F.fn N
  supp := ballL b N
  vanish := truncCoefR_vanish F.fn N
  nonneg := truncCoefR_nonneg F N
  total_one := by
    rw [sumRL_perm (nodup_dedupL _) (nodup_ballL N) (mem_dedupL _)]
    exact truncCoefR_total F.fn N

theorem truncR_coef (F : RealFlow b) (N : TreeN) (v : Word (Child b)) :
    (truncR F N).coef v = truncCoefR F.fn N v := rfl

/-- **T1.** Finite support: coefficients vanish beyond depth `N`. -/
theorem truncR_support (F : RealFlow b) (N : TreeN) {v : Word (Child b)} (hv : PathLT N (depth v)) :
    (truncR F N).coef v = 𝟘 :=
  truncCoefR_vanish F.fn N v fun h => TreeN.not_lt_of_le ((mem_ballL N v).mp h) hv

/-- **T2.** Nonnegative coefficients. -/
theorem truncR_nonneg (F : RealFlow b) (N : TreeN) (v : Word (Child b)) : 𝟘 ≤ (truncR F N).coef v :=
  truncCoefR_nonneg F N v

/-- **T3.** Total mass one (over the explicit support `ballL b N`). -/
theorem truncR_total (F : RealFlow b) (N : TreeN) : sumRL (ballL b N) (truncR F N).coef = 𝟙 :=
  truncCoefR_total F.fn N

/-- For `N = 0` the root carries mass one. -/
theorem truncR_zero_root (F : RealFlow b) : (truncR F TreeN.zero).coef [] = 𝟙 :=
  truncCoefR_zero_root F.fn

/-- The real realization of the truncation is the truncation realization. -/
theorem realizeR_truncR (F : RealFlow b) (N : TreeN) (e : Word (Child b)) :
    realizeR (truncR F N) e = truncRealize F.fn N e :=
  sumRL_perm (nodup_dedupL _) (nodup_ballL N) (mem_dedupL _) _

/-- **T4.** Exact realization of every edge up to depth `N` (the root included). -/
theorem realizeR_truncR_le (F : RealFlow b) {N : TreeN} {e : Word (Child b)} (h : PathLE (depth e) N) :
    realizeR (truncR F N) e = F.fn e := by
  rw [realizeR_truncR]
  cases e with
  | nil => rw [truncRealize_root, F.root_zero]
  | cons c w => exact truncRealize_le F.fn (fun h' => nomatch h') h

/-- **T5.** Vanishing realization beyond depth `N`. -/
theorem realizeR_truncR_deep (F : RealFlow b) {N : TreeN} {e : Word (Child b)} (h : PathLT N (depth e)) :
    realizeR (truncR F N) e = 𝟘 := by
  rw [realizeR_truncR]
  exact truncRealize_deep F.fn h

/-! ## The real `L¹` distance of truncations -/

theorem mem_appL_comm {α : Type} (l m : List α) (x : α) : InL x (appL l m) ↔ InL x (appL m l) :=
  ⟨fun h => match inL_appL_cases l m h with
    | Or.inl h' => inL_appL_right m h'
    | Or.inr h' => inL_appL_left l h',
   fun h => match inL_appL_cases m l h with
    | Or.inl h' => inL_appL_right l h'
    | Or.inr h' => inL_appL_left m h'⟩

/-- Symmetry of the real `L¹` edge distance. -/
theorem realDist_symm (p q : BaryPtR b) : realDist p q = realDist q p := by
  unfold realDist realCarrier
  refine (sumRL_perm (Green.nodup_nubL (appL (bindL sufs p.supp) (bindL sufs q.supp)))
    (Green.nodup_nubL (appL (bindL sufs q.supp) (bindL sufs p.supp))) (fun x => by
      rw [Green.mem_nubL, Green.mem_nubL]
      exact mem_appL_comm _ _ x) _).trans ?_
  exact sumRL_congr _ fun e _ => absR_sub_comm _ _

/-- **T6. The exact real truncation distance**:
`realDist (t_N F) (t_{j+N} F) = Σ_{N < depth e ≤ j+N} F e`. -/
theorem realDist_truncR (F : RealFlow b) (N j : TreeN) :
    realDist (truncR F N) (truncR F (j + N)) = realShell F.fn N j := by
  have hNJ : PathLE N (j + N) := TreeN.le_add_left N j
  have hsub : ∀ e, InL e (shellL b N j) → InL e (realCarrier (truncR F N) (truncR F (j + N))) :=
    fun e he => by
      obtain ⟨h1, h2⟩ := (mem_shellL N j).mp he
      have hne : e ≠ [] := fun h => by
        rw [h] at h1
        exact TreeN.not_lt_zero N h1
      exact (Green.mem_nubL e _).mpr (inL_appL_right _ ((inL_bindL_iff sufs _ e).mpr
        ⟨e, (mem_ballL (j + N) e).mpr h2, (mem_sufs e e).mpr ⟨hne, [], rfl⟩⟩))
  unfold realDist realShell
  refine (sumRL_sub_carrier (nodup_shellL N j) (Green.nodup_nubL _) hsub (fun e _ hn => ?_)).symm.trans
    (sumRL_congr _ fun e he => ?_)
  · cases TreeN.le_or_lt (depth e) N with
    | inl h =>
      rw [realizeR_truncR_le F h, realizeR_truncR_le F (TreeN.le_trans h hNJ), add_neg_cancel]
      exact absR_zero
    | inr h =>
      cases TreeN.le_or_lt (depth e) (j + N) with
      | inl h2 => exact absurd ((mem_shellL N j).mpr ⟨h, h2⟩) hn
      | inr h2 =>
        rw [realizeR_truncR_deep F h, realizeR_truncR_deep F h2, add_neg_cancel]
        exact absR_zero
  · obtain ⟨h1, h2⟩ := (mem_shellL N j).mp he
    rw [realizeR_truncR_deep F h1, realizeR_truncR_le F h2, zero_add, absR_neg,
      absR_of_nonneg (F.nonneg e)]

/-- **Cauchy corollary**: with a tracked real tail modulus, truncations beyond `μ k` are within
`eps k` of each other. -/
theorem realDist_truncR_le_of_mod (F : RealFlow b) {μ : TreeN → TreeN} (h : RealTailMod F.fn μ)
    (k m n : TreeN) (hm : PathLE (μ k) m) (hn : PathLE (μ k) n) :
    realDist (truncR F m) (truncR F n) ≤ TreeR.ofQ (eps k) := by
  cases TreeN.le_or_lt m n with
  | inl hmn =>
    obtain ⟨j, hj⟩ := TreeN.exists_of_le hmn
    rw [hj, TreeN.add_comm, realDist_truncR]
    exact h k m j hm
  | inr hnm =>
    obtain ⟨j, hj⟩ := TreeN.exists_of_le (TreeN.le_of_lt hnm)
    rw [realDist_symm, hj, TreeN.add_comm, realDist_truncR]
    exact h k n j hn

/-! ## S3. Rational density of finite real barycentric points -/

/-- **S3. Finite real-simplex rational density**: for every finite real barycentric point and every
precision `k` there is a rational barycentric point within real `L¹` edge distance `eps k`.  (For
each precision separately; no selection function is asserted.) -/
theorem baryPtR_rat_dense (p : BaryPtR b) (k : TreeN) :
    ∃ q : BaryPt b, realDist (toReal q) p ≤ TreeR.ofQ (eps k) := by
  let G : RealFlow b := coefFlow (nodup_dedupL p.supp) p.coef p.nonneg p.total_one
  have hT : RealTailCond G.fn := realTailCond_of_mod G (coefRealize_tailMod _ _)
  obtain ⟨q, hq⟩ := realFlow_rat_dense G hT k
  refine ⟨q, ?_⟩
  unfold realDist
  rw [sumRL_congr (g := fun e => absR (G.fn e + -TreeR.ofQ (realize q e))) _ (fun e _ => by
    rw [realizeR_toReal, absR_sub_comm]; rfl)]
  exact hq _ (Green.nodup_nubL _)

/-! ## Tests -/

namespace Task32CTruncTests

/-- The zero-depth truncation has its full mass at the root, for every real flow. -/
theorem test_trunc_zero_mass (F : RealFlow b) :
    (truncR F TreeN.zero).coef [] = 𝟙 ∧ ∀ v : Word (Child b), v ≠ [] → (truncR F TreeN.zero).coef v = 𝟘 :=
  ⟨truncR_zero_root F, fun v hv => truncR_support F TreeN.zero (match v, hv with
    | _ :: _, _ => TreeN.zero_lt_succ _)⟩

/-- A truncation is at real distance `0` from itself (T6 with the empty shell). -/
theorem test_trunc_self (F : RealFlow b) (N : TreeN) : realDist (truncR F N) (truncR F N) = 𝟘 :=
  realDist_truncR F N TreeN.zero

/-- One-level truncation distance: the flow through the next level. -/
theorem test_trunc_step (F : RealFlow b) (N : TreeN) :
    realDist (truncR F N) (truncR F (succ N)) = levelR F.fn (succ N) :=
  realDist_truncR F N (succ TreeN.zero)

end Task32CTruncTests

end SComplex

end LocalStar

end
