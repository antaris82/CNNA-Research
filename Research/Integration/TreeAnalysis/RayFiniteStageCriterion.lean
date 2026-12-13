module

public import BoundaryTopology.Cylinders
public import TreeFoundation.RayAutomorphism
public import TreeAnalysis.PathMax

@[expose] public section

open TreeN Word Ray RayAutomorphism

namespace RayOmega

def r204FiniteStage (r : RayOmega) : Prop :=
  ∃ b : TreeN, ∃ z : RayFinite b, ofFinite z = r

def r204Bounded (r : RayOmega) : Prop := ∃ b : TreeN, ∀ n, PathLT (r n) b

theorem r204FiniteStage_iff_bounded (r : RayOmega) :
    r204FiniteStage r ↔ r204Bounded r := by
  constructor
  · rintro ⟨b,z,rfl⟩
    exact ⟨b, fun n => (z n).lt⟩
  · rintro ⟨b,h⟩
    exact ⟨b, fun n => ⟨r n, h n⟩, rfl⟩

theorem r204Zero_bounded : r204Bounded (const TreeN.zero) :=
  ⟨TreeN.one, fun _ => zero_lt_succ TreeN.zero⟩

theorem r204Identity_unbounded : ¬ r204Bounded identityRay := by
  rintro ⟨b,h⟩
  exact lt_irrefl b (h b)

theorem r204ZeroTail_bounded (w : Word TreeN) : r204Bounded (rayOf (const TreeN.zero) w) := by
  induction w with
  | nil => exact r204Zero_bounded
  | cons c w ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨maxN (succ c) b, fun n => ?_⟩
    change PathLT (pickD (TreeN.decEq n (depth w)) c (rayOf (const TreeN.zero) w n)) _
    cases TreeN.decEq n (depth w) with
    | isTrue h => exact lt_of_lt_of_le (lt_succ_self c) (le_maxN_left _ _)
    | isFalse h => exact lt_of_lt_of_le (hb n) (le_maxN_right _ _)

theorem r204IdentityTail_unbounded (w : Word TreeN) :
    ¬ r204Bounded (rayOf identityRay w) := by
  rintro ⟨b,hb⟩
  let n := maxN (depth w) b
  have hn := hb n
  rw [rayOf_tail identityRay w (le_maxN_left (depth w) b)] at hn
  exact not_lt_of_le (le_maxN_right (depth w) b) hn

theorem r204Cyl_mixed (w : Word TreeN) :
    ∃ r s : RayOmega, Cyl w r ∧ Cyl w s ∧ r204FiniteStage r ∧ ¬ r204FiniteStage s :=
  ⟨rayOf (const TreeN.zero) w, rayOf identityRay w,
    rayOf_cyl _ _, rayOf_cyl _ _,
    (r204FiniteStage_iff_bounded _).mpr (r204ZeroTail_bounded w),
    fun h => r204IdentityTail_unbounded w ((r204FiniteStage_iff_bounded _).mp h)⟩

theorem r204LevelPerm_not_invariant :
    ∃ P : LevelPerm TreeN, ∃ r : RayOmega, r204FiniteStage r ∧ ¬ r204FiniteStage (rayAct P r) := by
  refine ⟨swapPerm (const TreeN.zero) identityRay, const TreeN.zero,
    (r204FiniteStage_iff_bounded _).mpr r204Zero_bounded, ?_⟩
  rw [rayAct_swapPerm]
  exact fun h => r204Identity_unbounded ((r204FiniteStage_iff_bounded _).mp h)

private theorem r204UniformBound (P : TreeN → TreeN → TreeN)
    (h : ∀ c, r204Bounded (fun n => P n c)) (b : TreeN) :
    ∃ B : TreeN, ∀ c, PathLT c b → ∀ n, PathLT (P n c) B := by
  induction b with
  | nil => exact ⟨TreeN.zero, fun c hc => (not_lt_zero c hc).elim⟩
  | cons u b ih =>
    obtain ⟨B,hB⟩ := ih
    obtain ⟨C,hC⟩ := h b
    refine ⟨maxN B C, fun c hc n => ?_⟩
    rcases Ray.lt_cons_cases hc with e | hl
    · rw [e]
      exact lt_of_lt_of_le (hC n) (le_maxN_right _ _)
    · exact lt_of_lt_of_le (hB c hl n) (le_maxN_left _ _)

theorem r204LevelPerm_preserves_iff (P : LevelPerm TreeN) :
    (∀ r, r204FiniteStage r → r204FiniteStage (rayAct P r)) ↔
      ∀ c, r204Bounded (fun n => P.perm n c) := by
  constructor
  · intro h c
    exact (r204FiniteStage_iff_bounded _).mp
      (h (const c) ((r204FiniteStage_iff_bounded _).mpr
        ⟨succ c, fun _ => lt_succ_self c⟩))
  · intro h r hr
    obtain ⟨b,hb⟩ := (r204FiniteStage_iff_bounded r).mp hr
    obtain ⟨B,hB⟩ := r204UniformBound P.perm h b
    exact (r204FiniteStage_iff_bounded _).mpr ⟨B, fun n => hB (r n) (hb n) n⟩

end RayOmega
end
