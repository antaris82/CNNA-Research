import Rootless_Ends.H1e2FiniteCutEscape

namespace LocalStar
namespace Rootless

def OmegaForwardCutEq {axis : TreeN}
    (x y : OmegaForwardRay axis) : Prop :=
  ∀ removed : List (OmegaNode axis),
    OmegaFiniteCutReach axis removed
      (omegaForwardVertex x (omegaFiniteCutBound x removed))
      (omegaForwardVertex y (omegaFiniteCutBound y removed))

theorem omegaForwardCutEq_refl (axis : TreeN)
    (x : OmegaForwardRay axis) : OmegaForwardCutEq x x := by
  intro removed
  have h := omegaFiniteCutReach_avoids axis removed
    (omegaForwardRay_tail_connected x removed TreeN.zero)
  exact OmegaFiniteCutReach.refl _ h.1

theorem omegaForwardCutEq_symm (axis : TreeN)
    (x y : OmegaForwardRay axis) (h : OmegaForwardCutEq x y) :
    OmegaForwardCutEq y x := by
  intro removed
  exact OmegaFiniteCutReach.reverse (h removed)

theorem omegaForwardCutEq_trans (axis : TreeN)
    (x y z : OmegaForwardRay axis)
    (hxy : OmegaForwardCutEq x y) (hyz : OmegaForwardCutEq y z) :
    OmegaForwardCutEq x z := by
  intro removed
  exact OmegaFiniteCutReach.trans (hxy removed) (hyz removed)

theorem omegaForwardCutEq_tails {axis : TreeN}
    (x y : OmegaForwardRay axis) (h : OmegaForwardCutEq x y)
    (removed : List (OmegaNode axis)) (k l : TreeN) :
    OmegaFiniteCutReach axis removed
      (omegaForwardVertex x (omegaFiniteCutBound x removed + k))
      (omegaForwardVertex y (omegaFiniteCutBound y removed + l)) := by
  exact OmegaFiniteCutReach.trans
    (OmegaFiniteCutReach.trans
      (OmegaFiniteCutReach.reverse (omegaForwardRay_tail_connected x removed k))
      (h removed))
    (omegaForwardRay_tail_connected y removed l)

theorem omegaForwardCutEq_iff_tails {axis : TreeN}
    (x y : OmegaForwardRay axis) :
    OmegaForwardCutEq x y ↔
      ∀ (removed : List (OmegaNode axis)) (k l : TreeN),
        OmegaFiniteCutReach axis removed
          (omegaForwardVertex x (omegaFiniteCutBound x removed + k))
          (omegaForwardVertex y (omegaFiniteCutBound y removed + l)) := by
  constructor
  · intro h removed k l
    exact omegaForwardCutEq_tails x y h removed k l
  · intro h removed
    exact OmegaFiniteCutReach.trans
      (omegaForwardRay_tail_connected x removed TreeN.zero)
      (OmegaFiniteCutReach.trans
        (h removed TreeN.zero TreeN.zero)
        (OmegaFiniteCutReach.reverse
          (omegaForwardRay_tail_connected y removed TreeN.zero)))

theorem omegaTailEq_implies_forwardCutEq {axis : TreeN}
    (x y : OmegaForwardRay axis) (h : OmegaTailEq x y) :
    OmegaForwardCutEq x y := by
  obtain ⟨m, n, hmn⟩ := h
  intro removed
  let bx : TreeN := omegaFiniteCutBound x removed
  let boundY : TreeN := omegaFiniteCutBound y removed
  have hx : OmegaFiniteCutReach axis removed
      (omegaForwardVertex x bx)
      (omegaForwardVertex x (bx + (m + boundY))) :=
    omegaForwardRay_tail_connected x removed (m + boundY)
  have hy : OmegaFiniteCutReach axis removed
      (omegaForwardVertex y boundY)
      (omegaForwardVertex y (boundY + (n + bx))) :=
    omegaForwardRay_tail_connected y removed (n + bx)
  have hxb : omegaForwardVertex x (bx + (m + boundY)) =
      omegaForwardVertex x (m + (bx + boundY)) :=
    congrArg (omegaForwardVertex x) (TreeN.add_left_comm bx m boundY)
  have hyb : omegaForwardVertex y (boundY + (n + bx)) =
      omegaForwardVertex y (n + (bx + boundY)) := by
    apply congrArg (omegaForwardVertex y)
    calc
      boundY + (n + bx) = n + (boundY + bx) := TreeN.add_left_comm boundY n bx
      _ = n + (bx + boundY) :=
        congrArg (fun v : TreeN => n + v) (TreeN.add_comm boundY bx)
  have bridge : omegaForwardVertex x (bx + (m + boundY)) =
      omegaForwardVertex y (boundY + (n + bx)) := by
    calc
      omegaForwardVertex x (bx + (m + boundY)) =
          omegaForwardVertex x (m + (bx + boundY)) := hxb
      _ = omegaForwardVertex y (n + (bx + boundY)) := hmn (bx + boundY)
      _ = omegaForwardVertex y (boundY + (n + bx)) := hyb.symm
  have hx' : OmegaFiniteCutReach axis removed
      (omegaForwardVertex x bx)
      (omegaForwardVertex y (boundY + (n + bx))) :=
    Eq.mp
      (congrArg
        (fun w : OmegaNode axis =>
          OmegaFiniteCutReach axis removed (omegaForwardVertex x bx) w)
        bridge)
      hx
  exact OmegaFiniteCutReach.trans hx' (OmegaFiniteCutReach.reverse hy)

theorem omegaForwardCutEq_shifted {axis : TreeN}
    (x : OmegaForwardRay axis) (n : TreeN) :
    OmegaForwardCutEq x
      (⟨omegaForwardVertex x n, omegaShiftRay x.labels n⟩ :
        OmegaForwardRay axis) := by
  exact omegaTailEq_implies_forwardCutEq x _ (omegaTailEq_shifted x n)

end Rootless
end LocalStar

