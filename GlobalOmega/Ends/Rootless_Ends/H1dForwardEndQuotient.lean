import Rootless_Ends.H1cForwardSeparation

namespace LocalStar
namespace Rootless

structure OmegaForwardRay (axis : TreeN) : Type where
  origin : OmegaNode axis
  labels : RayOmega

def omegaForwardVertex {axis : TreeN} (x : OmegaForwardRay axis)
    (n : TreeN) : OmegaNode axis :=
  omegaRayVertex axis x.origin x.labels n

def OmegaTailEq {axis : TreeN}
    (x y : OmegaForwardRay axis) : Prop :=
  ∃ m n : TreeN, ∀ k : TreeN,
    omegaForwardVertex x (m + k) = omegaForwardVertex y (n + k)

theorem omegaTailEq_refl (axis : TreeN) (x : OmegaForwardRay axis) :
    OmegaTailEq x x := by
  exact ⟨TreeN.zero, TreeN.zero, fun _ => rfl⟩

theorem omegaTailEq_symm (axis : TreeN)
    (x y : OmegaForwardRay axis) (h : OmegaTailEq x y) :
    OmegaTailEq y x := by
  obtain ⟨m, n, hmn⟩ := h
  exact ⟨n, m, fun k => (hmn k).symm⟩

theorem omegaTailEq_trans (axis : TreeN)
    (x y z : OmegaForwardRay axis)
    (hxy : OmegaTailEq x y) (hyz : OmegaTailEq y z) :
    OmegaTailEq x z := by
  obtain ⟨m, n, hmn⟩ := hxy
  obtain ⟨p, q, hpq⟩ := hyz
  refine ⟨m + p, q + n, ?_⟩
  intro k
  calc
    omegaForwardVertex x ((m + p) + k) =
        omegaForwardVertex x (m + (p + k)) := by rw [TreeN.add_assoc]
    _ = omegaForwardVertex y (n + (p + k)) := hmn (p + k)
    _ = omegaForwardVertex y (p + (n + k)) := by
          rw [TreeN.add_left_comm n p k]
    _ = omegaForwardVertex z (q + (n + k)) := hpq (n + k)
    _ = omegaForwardVertex z ((q + n) + k) := by rw [TreeN.add_assoc]

def omegaTailSetoid (axis : TreeN) : Setoid (OmegaForwardRay axis) where
  r := OmegaTailEq
  iseqv := by
    constructor
    · intro x
      exact omegaTailEq_refl axis x
    · intro x y h
      exact omegaTailEq_symm axis x y h
    · intro x y z hxy hyz
      exact omegaTailEq_trans axis x y z hxy hyz

def OmegaForwardEnd (axis : TreeN) : Type :=
  Quotient (omegaTailSetoid axis)

def omegaForwardEndOf {axis : TreeN} (x : OmegaForwardRay axis) :
    OmegaForwardEnd axis :=
  Quotient.mk (omegaTailSetoid axis) x

theorem omegaForwardEnd_eq_iff {axis : TreeN}
    (x y : OmegaForwardRay axis) :
    omegaForwardEndOf x = omegaForwardEndOf y ↔ OmegaTailEq x y := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

theorem omegaTailEq_first_split (axis : TreeN)
    (base : OmegaNode axis) (r s : RayOmega)
    (h : r TreeN.zero ≠ s TreeN.zero) :
    ¬ OmegaTailEq (⟨base, r⟩ : OmegaForwardRay axis)
        (⟨base, s⟩ : OmegaForwardRay axis) := by
  intro he
  obtain ⟨m, n, hmn⟩ := he
  have hv : omegaRayVertex axis base r (TreeN.succ m) =
      omegaRayVertex axis base s (TreeN.succ n) := by
    calc
      omegaRayVertex axis base r (TreeN.succ m) =
          omegaRayVertex axis base r (m + TreeN.succ TreeN.zero) := by
            rw [TreeN.add_succ, TreeN.add_zero]
      _ = omegaRayVertex axis base s (n + TreeN.succ TreeN.zero) :=
        hmn (TreeN.succ TreeN.zero)
      _ = omegaRayVertex axis base s (TreeN.succ n) := by
            rw [TreeN.add_succ, TreeN.add_zero]
  exact omegaRayVertex_first_split_no_meet axis base r s h m n hv

theorem omegaForwardEnd_first_split_ne (axis : TreeN)
    (base : OmegaNode axis) (r s : RayOmega)
    (h : r TreeN.zero ≠ s TreeN.zero) :
    omegaForwardEndOf (⟨base, r⟩ : OmegaForwardRay axis) ≠
      omegaForwardEndOf (⟨base, s⟩ : OmegaForwardRay axis) := by
  intro he
  apply omegaTailEq_first_split axis base r s h
  exact (omegaForwardEnd_eq_iff _ _).mp he

def omegaShiftRay (r : RayOmega) (n : TreeN) : RayOmega :=
  fun k => r (n + k)

theorem omegaForwardVertex_shift (axis : TreeN)
    (base : OmegaNode axis) (r : RayOmega) (n k : TreeN) :
    omegaRayVertex axis (omegaRayVertex axis base r n)
        (omegaShiftRay r n) k = omegaRayVertex axis base r (n + k) := by
  induction k with
  | nil =>
      exact congrArg (omegaRayVertex axis base r) (TreeN.add_zero n).symm
  | cons c k ih =>
      cases c
      calc
        omegaRayVertex axis (omegaRayVertex axis base r n)
            (omegaShiftRay r n) (TreeN.succ k) =
          omegaStep axis
            (omegaRayVertex axis (omegaRayVertex axis base r n)
              (omegaShiftRay r n) k)
            (omegaShiftRay r n k) :=
              omegaRayVertex_succ axis _ _ k
        _ = omegaStep axis (omegaRayVertex axis base r (n + k))
            (r (n + k)) := by rw [ih]; rfl
        _ = omegaRayVertex axis base r (TreeN.succ (n + k)) :=
          (omegaRayVertex_succ axis base r (n + k)).symm
        _ = omegaRayVertex axis base r (n + TreeN.succ k) := by
          rw [TreeN.add_succ]

theorem omegaTailEq_shifted {axis : TreeN}
    (x : OmegaForwardRay axis) (n : TreeN) :
    OmegaTailEq x
      (⟨omegaForwardVertex x n, omegaShiftRay x.labels n⟩ :
        OmegaForwardRay axis) := by
  refine ⟨n, TreeN.zero, ?_⟩
  intro k
  change omegaRayVertex axis x.origin x.labels (n + k) =
    omegaRayVertex axis (omegaRayVertex axis x.origin x.labels n)
      (omegaShiftRay x.labels n) (TreeN.zero + k)
  change omegaRayVertex axis x.origin x.labels (n + k) =
    omegaRayVertex axis (omegaRayVertex axis x.origin x.labels n)
      (omegaShiftRay x.labels n) k
  exact (omegaForwardVertex_shift axis x.origin x.labels n k).symm

theorem omegaForwardEnd_shifted {axis : TreeN}
    (x : OmegaForwardRay axis) (n : TreeN) :
    omegaForwardEndOf x =
      omegaForwardEndOf
        (⟨omegaForwardVertex x n, omegaShiftRay x.labels n⟩ :
          OmegaForwardRay axis) := by
  exact (omegaForwardEnd_eq_iff _ _).mpr (omegaTailEq_shifted x n)

end Rootless
end LocalStar

