import Rootless_Ends.H1e3ForwardCutEndSoundness

namespace LocalStar
namespace Rootless

theorem omegaForwardCutEq_same_origin_first_label (axis : TreeN)
    (base : OmegaNode axis) (r s : RayOmega)
    (h : OmegaForwardCutEq
      (⟨base, r⟩ : OmegaForwardRay axis)
      (⟨base, s⟩ : OmegaForwardRay axis)) :
    r TreeN.zero = s TreeN.zero := by
  cases TreeN.decEq (r TreeN.zero) (s TreeN.zero) with
  | isTrue he =>
      exact he
  | isFalse hne =>
      let x : OmegaForwardRay axis := ⟨base, r⟩
      let y : OmegaForwardRay axis := ⟨base, s⟩
      have hreach : OmegaFiniteCutReach axis [base]
          (omegaForwardVertex x
            (omegaFiniteCutBound x [base] + TreeN.succ TreeN.zero))
          (omegaForwardVertex y
            (omegaFiniteCutBound y [base] + TreeN.succ TreeN.zero)) :=
        omegaForwardCutEq_tails x y h [base]
          (TreeN.succ TreeN.zero) (TreeN.succ TreeN.zero)
      have hreach' : OmegaFiniteCutReach axis [base]
          (omegaRayVertex axis base r
            (TreeN.succ (omegaFiniteCutBound x [base])))
          (omegaRayVertex axis base s
            (TreeN.succ (omegaFiniteCutBound y [base]))) := by
        simpa only [omegaForwardVertex, TreeN.add_succ, TreeN.add_zero] using hreach
      exfalso
      exact (omegaFiniteCutReach_first_split_singleton axis base r s hne
        (omegaFiniteCutBound x [base]) (omegaFiniteCutBound y [base])) hreach'

theorem omegaForwardCutEq_same_origin_vertices {axis : TreeN}
    (base : OmegaNode axis) (r s : RayOmega)
    (h : OmegaForwardCutEq
      (⟨base, r⟩ : OmegaForwardRay axis)
      (⟨base, s⟩ : OmegaForwardRay axis)) :
    ∀ n : TreeN,
      omegaRayVertex axis base r n = omegaRayVertex axis base s n := by
  intro n
  induction n with
  | nil =>
      rfl
  | cons c n ih =>
      cases c
      let x : OmegaForwardRay axis := ⟨base, r⟩
      let y : OmegaForwardRay axis := ⟨base, s⟩
      let xs : OmegaForwardRay axis :=
        ⟨omegaRayVertex axis base r n, omegaShiftRay r n⟩
      let ys : OmegaForwardRay axis :=
        ⟨omegaRayVertex axis base s n, omegaShiftRay s n⟩
      have hx : OmegaForwardCutEq x xs :=
        omegaForwardCutEq_shifted x n
      have hy : OmegaForwardCutEq y ys :=
        omegaForwardCutEq_shifted y n
      have hcross : OmegaForwardCutEq xs ys :=
        omegaForwardCutEq_trans axis xs x ys
          (omegaForwardCutEq_symm axis x xs hx)
          (omegaForwardCutEq_trans axis x y ys h hy)
      have hsync : OmegaForwardCutEq xs
          (⟨omegaRayVertex axis base r n, omegaShiftRay s n⟩ :
            OmegaForwardRay axis) := by
        exact Eq.mpr
          (congrArg
            (fun v : OmegaNode axis =>
              OmegaForwardCutEq xs
                (⟨v, omegaShiftRay s n⟩ : OmegaForwardRay axis)) ih)
          hcross
      have hzero := omegaForwardCutEq_same_origin_first_label axis
        (omegaRayVertex axis base r n) (omegaShiftRay r n)
        (omegaShiftRay s n) hsync
      have hlabel : r n = s n := by
        change r (n + TreeN.zero) = s (n + TreeN.zero) at hzero
        simpa only [TreeN.add_zero] using hzero
      calc
        omegaRayVertex axis base r (TreeN.succ n) =
            omegaStep axis (omegaRayVertex axis base r n) (r n) :=
          omegaRayVertex_succ axis base r n
        _ = omegaStep axis (omegaRayVertex axis base s n) (s n) := by
          rw [ih, hlabel]
        _ = omegaRayVertex axis base s (TreeN.succ n) :=
          (omegaRayVertex_succ axis base s n).symm

theorem omegaForwardCutEq_same_origin_labels {axis : TreeN}
    (base : OmegaNode axis) (r s : RayOmega)
    (h : OmegaForwardCutEq
      (⟨base, r⟩ : OmegaForwardRay axis)
      (⟨base, s⟩ : OmegaForwardRay axis)) :
    r = s := by
  exact omegaRayVertex_labels_unique axis base r s
    (omegaForwardCutEq_same_origin_vertices base r s h)

theorem omegaForwardCutEq_same_origin_tailEq {axis : TreeN}
    (base : OmegaNode axis) (r s : RayOmega)
    (h : OmegaForwardCutEq
      (⟨base, r⟩ : OmegaForwardRay axis)
      (⟨base, s⟩ : OmegaForwardRay axis)) :
    OmegaTailEq
      (⟨base, r⟩ : OmegaForwardRay axis)
      (⟨base, s⟩ : OmegaForwardRay axis) := by
  have hs : r = s := omegaForwardCutEq_same_origin_labels base r s h
  cases hs
  exact omegaTailEq_refl axis (⟨base, r⟩ : OmegaForwardRay axis)

end Rootless
end LocalStar

