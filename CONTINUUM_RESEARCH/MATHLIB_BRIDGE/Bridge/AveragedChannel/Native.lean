import Bridge.AveragedChannel.Selected
-- CL-89 (claim 04ad5a11a1c24b89a1db082949c8a68c): accepted candidate CL89/Native.lean, body verbatim; integrated as comparison module Bridge.AveragedChannel.Native.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open LocalStar LocalStar.Rootless CNNAComparison CNNAComparison.IndexPort
open scoped BigOperators ENNReal
namespace CNNA.CL89

private theorem native_mem_iff {α : Type} (x : α) (l : List α) :
    x ∈ l ↔ ListOps.InL x l := by
  induction l with
  | nil => exact ⟨List.not_mem_nil, False.elim⟩
  | cons a l ih =>
    rw [List.mem_cons]
    exact ⟨fun h => h.elim Or.inl (fun h => Or.inr (ih.mp h)),
      fun h => h.elim Or.inl (fun h => Or.inr (ih.mpr h))⟩

private theorem native_nodup {α : Type} {l : List α} (h : l.Nodup) : ListOps.NodupL l := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp h
    exact ⟨fun hm => hn ((native_mem_iff _ _).mpr hm), ih ht⟩

private theorem eval_native_sum {α : Type} (l : List α) (f : α → TreeR QStar) :
    realValue (SComplex.sumRL l f) = (l.map (fun x => realValue (f x))).sum := by
  induction l with
  | nil => exact real_zero
  | cons a l ih => rw [SComplex.sumRL_cons, real_add, ih, List.map_cons, List.sum_cons]

noncomputable def nativeCoord (p : OmegaNode TreeN.zero) (b : TreeN)
    (X : OmegaHaarNamedEnergyCompletion p) (e : Selected b) : ℂ :=
  (realValue (r164EdgeCoord p X e.val) : ℂ)

theorem nativeCoord_lp (p : OmegaNode TreeN.zero) (b : TreeN)
    (X : OmegaHaarNamedEnergyCompletion p) : Memℓp (nativeCoord p b X) 2 := by
  apply memℓp_gen' (C := realValue (omegaHaarCompletion_energy p X))
  intro s
  let l := s.toList.map (fun e : Selected b => e.val)
  have hl : ListOps.NodupL l :=
    native_nodup (s.nodup_toList.map Subtype.val_injective)
  let V := (omegaHaarNamedEnergyCompletion_pinned p X).potential
  have h := (omegaHaarCompletion_energy_exact p X).1 _ ⟨l,hl,rfl⟩
  have hR := (real_le _ _).mp h
  have hcost (e : Selected b) : ‖nativeCoord p b X e‖ ^ (2 : ℝ≥0∞).toReal =
      realValue (omegaRealEdgeCost V e.val) := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    unfold nativeCoord omegaRealEdgeCost
    rw [← r164EdgeCoord_drop, real_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [sq_abs, pow_two]
  calc
    _ = ∑ e ∈ s, realValue (omegaRealEdgeCost V e.val) := Finset.sum_congr rfl fun e _ => hcost e
    _ = (l.map (fun e => realValue (omegaRealEdgeCost V e))).sum := by
      unfold l
      rw [List.map_map, Finset.sum_map_toList]
      rfl
    _ = realValue (omegaRealEnergyOn V l) := (eval_native_sum l _).symm
    _ ≤ _ := hR

noncomputable def nativeSelected (p : OmegaNode TreeN.zero) (b : TreeN)
    (X : OmegaHaarNamedEnergyCompletion p) : selectedH b :=
  ⟨nativeCoord p b X, nativeCoord_lp p b X⟩

theorem eval_selected_sum (b : TreeN) (f : TreeN → TreeR QStar) :
    realValue (SComplex.sumRL (omegaSelectedChildIndices (TreeN.succ b)) f) =
      ∑ i : Fin (degree b), realValue (f (decode i).idx) := by
  rw [omegaSelectedChildIndices, SComplex.sumRL_mapL, eval_native_sum]
  have h := congrArg (List.map (fun i : Fin (degree b) => realValue (f (decode i).idx)))
    (encode_enum (arity b))
  simp only [List.map_map] at h
  have h' : (Child.enum (arity b)).map (fun c => realValue (f c.idx)) =
      (List.finRange (degree b)).map (fun i => realValue (f (decode i).idx)) := by
    convert h using 1
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply, decode_encode]
  rw [h', ← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem native_reminimize_flow (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) :
    Flow (childEquiv a.b) (nativeSelected p a.b (omegaHaarCompletion_reminimize p a X)) := by
  intro e
  have h := congrArg realValue (p3en_projected_branch_balance p a X e.val)
  rw [eval_selected_sum] at h
  have hc := congrArg Complex.ofReal h
  push_cast at hc
  exact hc

theorem native_reminimize_fixed (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) :
    harmonic (selectedOperators a.b) (nativeSelected p a.b (omegaHaarCompletion_reminimize p a X)) =
      nativeSelected p a.b (omegaHaarCompletion_reminimize p a X) :=
  (harmonic_fixed_iff_flow (childEquiv a.b) (degree_ge_two a.b) _).mpr
    (native_reminimize_flow p a X)

end CNNA.CL89
