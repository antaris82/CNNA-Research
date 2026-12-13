import Rootless_Ends.H1e7aUndirectedTailAdmissibility

namespace LocalStar
namespace Rootless

structure OmegaCertifiedUndirectedRay (axis : TreeN) : Type where
  ray : OmegaUndirectedSimpleRay axis
  admissible : OmegaUndirectedTailAdmissible ray

def omegaCertifiedForwardRay {axis : TreeN}
    (x : OmegaForwardRay axis) : OmegaCertifiedUndirectedRay axis where
  ray := omegaUndirectedForwardRay x
  admissible := by
    intro removed
    refine ⟨omegaFiniteCutBound x removed, ?_, ?_⟩
    · intro k
      exact omegaForwardRay_tail_avoids x removed k
    · intro k l
      exact omegaForwardRay_tails_connected x removed k l

def omegaCertifiedBackwardRay (axis : TreeN) (v : OmegaNode axis) :
    OmegaCertifiedUndirectedRay axis where
  ray := omegaUndirectedBackwardRay axis v
  admissible := by
    intro removed
    refine ⟨omegaBackwardFiniteCutBound axis v removed, ?_, ?_⟩
    · intro k
      exact omegaBackwardRay_tail_avoids axis v removed k
    · intro k l
      exact omegaBackwardRay_tails_connected axis v removed k l

def OmegaCertifiedCutEq {axis : TreeN}
    (x y : OmegaCertifiedUndirectedRay axis) : Prop :=
  ∀ removed : List (OmegaNode axis),
    ∃ bound : TreeN,
      ∀ k l : TreeN,
        OmegaFiniteCutReach axis removed
          (x.ray.vertex (bound + k))
          (y.ray.vertex (bound + l))

theorem omegaCertifiedCutEq_refl (axis : TreeN)
    (x : OmegaCertifiedUndirectedRay axis) :
    OmegaCertifiedCutEq x x := by
  intro removed
  obtain ⟨bound, _, hconnected⟩ := x.admissible removed
  exact ⟨bound, hconnected⟩

theorem omegaCertifiedCutEq_symm (axis : TreeN)
    (x y : OmegaCertifiedUndirectedRay axis)
    (hxy : OmegaCertifiedCutEq x y) :
    OmegaCertifiedCutEq y x := by
  intro removed
  obtain ⟨bound, hconnected⟩ := hxy removed
  refine ⟨bound, ?_⟩
  intro k l
  exact OmegaFiniteCutReach.reverse (hconnected l k)

theorem omegaCertifiedCutEq_trans (axis : TreeN)
    (x y z : OmegaCertifiedUndirectedRay axis)
    (hxy : OmegaCertifiedCutEq x y)
    (hyz : OmegaCertifiedCutEq y z) :
    OmegaCertifiedCutEq x z := by
  intro removed
  obtain ⟨bx, hxy'⟩ := hxy removed
  obtain ⟨bz, hyz'⟩ := hyz removed
  refine ⟨bx + bz, ?_⟩
  intro k l
  have hfirst : OmegaFiniteCutReach axis removed
      (x.ray.vertex (bx + (bz + k)))
      (y.ray.vertex (bx + bz)) :=
    hxy' (bz + k) bz
  have hsecond : OmegaFiniteCutReach axis removed
      (y.ray.vertex (bz + bx))
      (z.ray.vertex (bz + (bx + l))) :=
    hyz' bx (bx + l)
  have hmid : y.ray.vertex (bx + bz) = y.ray.vertex (bz + bx) :=
    congrArg y.ray.vertex (TreeN.add_comm bx bz)
  have hfirst' : OmegaFiniteCutReach axis removed
      (x.ray.vertex (bx + (bz + k)))
      (y.ray.vertex (bz + bx)) :=
    Eq.mp (congrArg (fun w : OmegaNode axis =>
      OmegaFiniteCutReach axis removed
        (x.ray.vertex (bx + (bz + k))) w) hmid) hfirst
  have hbridge : OmegaFiniteCutReach axis removed
      (x.ray.vertex (bx + (bz + k)))
      (z.ray.vertex (bz + (bx + l))) :=
    OmegaFiniteCutReach.trans hfirst' hsecond
  have hleft : (bx + bz) + k = bx + (bz + k) :=
    TreeN.add_assoc bx bz k
  have hright : (bx + bz) + l = bz + (bx + l) := by
    calc
      (bx + bz) + l = bx + (bz + l) := TreeN.add_assoc bx bz l
      _ = bz + (bx + l) := TreeN.add_left_comm bx bz l
  exact hleft.symm ▸ hright.symm ▸ hbridge

def omegaCertifiedCutSetoid (axis : TreeN) :
    Setoid (OmegaCertifiedUndirectedRay axis) where
  r := OmegaCertifiedCutEq
  iseqv := by
    constructor
    · intro x
      exact omegaCertifiedCutEq_refl axis x
    · intro x y h
      exact omegaCertifiedCutEq_symm axis x y h
    · intro x y z hxy hyz
      exact omegaCertifiedCutEq_trans axis x y z hxy hyz

def OmegaCertifiedRayEnd (axis : TreeN) : Type :=
  Quotient (omegaCertifiedCutSetoid axis)

def omegaCertifiedRayEndOf {axis : TreeN}
    (x : OmegaCertifiedUndirectedRay axis) : OmegaCertifiedRayEnd axis :=
  Quotient.mk (omegaCertifiedCutSetoid axis) x

theorem omegaCertifiedRayEnd_eq_iff {axis : TreeN}
    (x y : OmegaCertifiedUndirectedRay axis) :
    omegaCertifiedRayEndOf x = omegaCertifiedRayEndOf y ↔
      OmegaCertifiedCutEq x y := by
  constructor
  · intro h
    exact Quotient.exact h
  · intro h
    exact Quotient.sound h

end Rootless
end LocalStar

