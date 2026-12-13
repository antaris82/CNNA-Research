import Rootless_Global.G270BalancedEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Sum of the actual primitive oriented edge drops on a selected level.
    It is a finite sum, not an assumed current at an infinite boundary. -/
def omegaMatchedSideShellCurrent (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) : QStar :=
  omegaWordLevelSum (TreeN.succ b) n (fun w =>
    FinSum.sumC (TreeN.succ b) (fun c =>
      omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
        (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c)))

/-- The measured current is the number of edges in the level times the
    common primitive drop. This equality uses the actual Omega edges. -/
theorem omegaMatchedSideShellCurrent_exact (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellCurrent b z label hl amplitude n =
      omegaWordLevelCount (TreeN.succ b) n *
        (omegaNoteArity b * omegaSectorLevelDrop b n amplitude) := by
  unfold omegaMatchedSideShellCurrent
  have he : omegaWordLevelSum (TreeN.succ b) n (fun w =>
      FinSum.sumC (TreeN.succ b) (fun c =>
        omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
          (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c))) =
      omegaWordLevelSum (TreeN.succ b) n (fun w =>
        omegaNoteArity b * omegaSectorLevelDrop b (Word.depth w) amplitude) := by
    apply omegaWordLevelSum_congr
    intro w
    have hc : FinSum.sumC (TreeN.succ b) (fun c =>
        omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
          (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c)) =
        FinSum.sumC (TreeN.succ b) (fun _ =>
          omegaSectorLevelDrop b (Word.depth w) amplitude) := by
      apply FinSum.sumC_congr
      intro c
      unfold omegaSectorLevelDrop
      exact omegaMatchedSide_selected_edge_drop b z label hl amplitude w c
    rw [hc, LocalStar.sumC_const]
    rfl
  rw [he]
  exact omegaWordLevelSum_depth (TreeN.succ b) n
    (fun k => omegaNoteArity b * omegaSectorLevelDrop b k amplitude)

/-- The same current computes the shell energy by pairing with the actual
    level drop. No fictitious effective primitive conductances occur. -/
theorem omegaMatchedSideShellEnergy_current_drop (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellEnergy b z label hl amplitude n =
      omegaMatchedSideShellCurrent b z label hl amplitude n *
        omegaSectorLevelDrop b n amplitude := by
  rw [omegaMatchedSideShellEnergy_exact, omegaMatchedSideShellCurrent_exact]
  rw [mul_assoc (omegaWordLevelCount (TreeN.succ b) n)
      (omegaNoteArity b * omegaSectorLevelDrop b n amplitude)
      (omegaSectorLevelDrop b n amplitude),
    mul_assoc (omegaNoteArity b) (omegaSectorLevelDrop b n amplitude)
      (omegaSectorLevelDrop b n amplitude)]

/-- An algebraic current conservation identity across adjacent levels;
    the branching factor cancels the decrease in each primitive drop. -/
theorem omegaMatchedSideShellCurrent_succ (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellCurrent b z label hl amplitude (TreeN.succ n) =
      omegaMatchedSideShellCurrent b z label hl amplitude n := by
  rw [omegaMatchedSideShellCurrent_exact, omegaMatchedSideShellCurrent_exact,
    omegaSectorLevelDrop_succ]
  change (omegaNoteArity b * omegaWordLevelCount (TreeN.succ b) n) *
      (omegaNoteArity b * (inv (omegaNoteArity b) * omegaSectorLevelDrop b n amplitude)) =
    omegaWordLevelCount (TreeN.succ b) n *
      (omegaNoteArity b * omegaSectorLevelDrop b n amplitude)
  rw [← mul_assoc (omegaNoteArity b) (inv (omegaNoteArity b))
    (omegaSectorLevelDrop b n amplitude)]
  rw [LocalStar.mul_inv_self (omegaNoteArity_ne_zero b), one_mul]
  rw [mul_comm (omegaNoteArity b)
    (omegaWordLevelCount (TreeN.succ b) n), mul_assoc]

/-- Each depth carries the same total primitive oriented current. -/
theorem omegaMatchedSideShellCurrent_conserved (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellCurrent b z label hl amplitude n =
      omegaMatchedSideShellCurrent b z label hl amplitude TreeN.zero := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      cases c
      exact (omegaMatchedSideShellCurrent_succ b z label hl amplitude n).trans ih

end Rootless
end LocalStar
