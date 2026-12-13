import Rootless_Global.G262MatchedSideSector
import Rootless_Global.G0bEnergyDomain

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaWordLevelSum (b : TreeN) : TreeN → (Word (Child b) → QStar) → QStar
  | [], f => f []
  | _ :: n, f => FinSum.sumC b (fun c => omegaWordLevelSum b n (fun w => f (c :: w)))

def omegaWordLevelCount (b : TreeN) : TreeN → QStar
  | [] => 𝟙
  | _ :: n => natCast b * omegaWordLevelCount b n

theorem omegaWordLevelSum_const (b n : TreeN) (a : QStar) :
    omegaWordLevelSum b n (fun _ => a) = omegaWordLevelCount b n * a := by
  induction n with
  | nil =>
      change a = (𝟙 : QStar) * a
      rw [one_mul]
  | cons c n ih =>
      cases c
      change FinSum.sumC b (fun _ => omegaWordLevelSum b n (fun _ => a)) =
        (natCast b * omegaWordLevelCount b n) * a
      rw [ih, LocalStar.sumC_const, mul_assoc]

def omegaSelectedPrimitiveEdge (axis : TreeN) (root : OmegaNode axis) {b : TreeN}
    (w : Word (Child b)) (c : Child b) : OmegaOrientedEdge axis :=
  (omegaSelectedWordNode axis root w, c.idx)

theorem omegaSelectedPrimitiveEdge_injective (axis : TreeN) (root : OmegaNode axis)
    {b : TreeN} (w t : Word (Child b)) (c d : Child b)
    (h : omegaSelectedPrimitiveEdge axis root w c =
      omegaSelectedPrimitiveEdge axis root t d) : w = t ∧ c = d := by
  have hp := congrArg Prod.fst h
  have hc := congrArg Prod.snd h
  exact ⟨omegaSelectedWordNode_injective axis root w t hp, Child.ext hc⟩

theorem omegaMatchedSide_selected_edge_drop
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (w : Word (Child (TreeN.succ b)))
    (c : Child (TreeN.succ b)) :
    omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
      (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c) =
    omegaNoteSectorProfile b (Word.depth w) amplitude +
      -omegaNoteSectorProfile b (TreeN.succ (Word.depth w)) amplitude := by
  change omegaMatchedSidePotential b z label amplitude
      (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w) +
    -omegaMatchedSidePotential b z label amplitude
      (omegaStep TreeN.zero
        (omegaSelectedWordNode TreeN.zero (OmegaNode.side z label hl []) w) c.idx) = _
  rw [← omegaSelectedWordNode_cons, omegaMatchedSidePotential_selected,
    omegaMatchedSidePotential_selected]
  rfl


theorem omegaMatchedSide_same_level_drop
    (b : TreeN) (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero)
    (amplitude : QStar) (w t : Word (Child (TreeN.succ b)))
    (c d : Child (TreeN.succ b)) (hdepth : Word.depth w = Word.depth t) :
    omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
      (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c) =
    omegaEdgeDrop TreeN.zero (omegaMatchedSidePotential b z label amplitude)
      (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) t d) := by
  rw [omegaMatchedSide_selected_edge_drop, omegaMatchedSide_selected_edge_drop, hdepth]



theorem omegaSectorScan_active_iff (b : TreeN) (w : Word TreeN) :
    (omegaSectorScan b w).1 = true ↔
      ∀ c : TreeN, InL c w → TreeN.PathLT c b := by
  induction w with
  | nil =>
      constructor
      · intro _ c hc
        exact hc.elim
      · intro _
        rfl
  | cons d w ih =>
      constructor
      · intro h
        have hs : (omegaSectorScan b w).1 = true ∧ TreeN.PathLT d b := by
          by_cases hp : (omegaSectorScan b w).1 = true ∧ TreeN.PathLT d b
          · exact hp
          · have hz : omegaSectorScan b (d :: w) = (false, (omegaSectorScan b w).2) := by
              change (if (omegaSectorScan b w).1 = true ∧ TreeN.PathLT d b then
                (true, TreeN.succ (omegaSectorScan b w).2)
                else (false, (omegaSectorScan b w).2)) = _
              rw [ite_eq_right hp]
            rw [hz] at h
            cases h
        intro c hc
        cases hc with
        | inl he =>
            cases he
            exact hs.2
        | inr ht => exact (ih.mp hs.1) c ht
      · intro hall
        have hd : TreeN.PathLT d b := hall d (Or.inl rfl)
        have hw : (omegaSectorScan b w).1 = true :=
          ih.mpr (fun c hc => hall c (Or.inr hc))
        change (if (omegaSectorScan b w).1 = true ∧ TreeN.PathLT d b then
          (true, TreeN.succ (omegaSectorScan b w).2)
          else (false, (omegaSectorScan b w).2)).1 = true
        rw [ite_eq_left ⟨hw, hd⟩]

theorem omegaSectorScan_active_iff_selected_image (b : TreeN) (w : Word TreeN) :
    (omegaSectorScan b w).1 = true ↔
      ∃ t : Word (Child b), ArityEmbedding.wordOmega t = w := by
  constructor
  · intro h
    have hb := (omegaSectorScan_active_iff b w).mp h
    exact ⟨ArityEmbedding.liftWord b w hb, ArityEmbedding.wordOmega_liftWord b w hb⟩
  · intro h
    obtain ⟨t, ht⟩ := h
    rw [← ht, omegaSectorScan_selected]



theorem omegaWordLevelSum_congr (b n : TreeN) (f g : Word (Child b) → QStar)
    (h : ∀ w, f w = g w) : omegaWordLevelSum b n f = omegaWordLevelSum b n g := by
  induction n generalizing f g with
  | nil => exact h []
  | cons c n ih =>
      cases c
      change FinSum.sumC b (fun c => omegaWordLevelSum b n (fun w => f (c :: w))) =
        FinSum.sumC b (fun c => omegaWordLevelSum b n (fun w => g (c :: w)))
      apply FinSum.sumC_congr
      intro d
      exact ih _ _ (fun w => h (d :: w))

theorem omegaWordLevelSum_depth (b n : TreeN) (f : TreeN → QStar) :
    omegaWordLevelSum b n (fun w => f (Word.depth w)) = omegaWordLevelCount b n * f n := by
  induction n generalizing f with
  | nil =>
      change f TreeN.zero = (𝟙 : QStar) * f TreeN.zero
      rw [one_mul]
  | cons c n ih =>
      cases c
      change FinSum.sumC b (fun _ => omegaWordLevelSum b n (fun w => f (TreeN.succ (Word.depth w)))) =
        (natCast b * omegaWordLevelCount b n) * f (TreeN.succ n)
      rw [ih (fun k => f (TreeN.succ k)), LocalStar.sumC_const, mul_assoc]

def omegaMatchedSideShellEnergy (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) : QStar :=
  omegaWordLevelSum (TreeN.succ b) n (fun w =>
    FinSum.sumC (TreeN.succ b) (fun c =>
      omegaEdgeCost TreeN.zero (omegaMatchedSidePotential b z label amplitude)
        (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c)))

def omegaSectorLevelDrop (b n : TreeN) (amplitude : QStar) : QStar :=
  omegaNoteSectorProfile b n amplitude +
    -omegaNoteSectorProfile b (TreeN.succ n) amplitude

theorem omegaMatchedSideShellEnergy_exact (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellEnergy b z label hl amplitude n =
      omegaWordLevelCount (TreeN.succ b) n *
        (omegaNoteArity b * (omegaSectorLevelDrop b n amplitude * omegaSectorLevelDrop b n amplitude)) := by
  unfold omegaMatchedSideShellEnergy
  have he : omegaWordLevelSum (TreeN.succ b) n (fun w =>
      FinSum.sumC (TreeN.succ b) (fun c =>
        omegaEdgeCost TreeN.zero (omegaMatchedSidePotential b z label amplitude)
          (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c))) =
      omegaWordLevelSum (TreeN.succ b) n (fun w =>
        omegaNoteArity b * (omegaSectorLevelDrop b (Word.depth w) amplitude *
          omegaSectorLevelDrop b (Word.depth w) amplitude)) := by
    apply omegaWordLevelSum_congr
    intro w
    have hc : FinSum.sumC (TreeN.succ b) (fun c =>
        omegaEdgeCost TreeN.zero (omegaMatchedSidePotential b z label amplitude)
          (omegaSelectedPrimitiveEdge TreeN.zero (OmegaNode.side z label hl []) w c)) =
        FinSum.sumC (TreeN.succ b) (fun _ =>
          omegaSectorLevelDrop b (Word.depth w) amplitude *
            omegaSectorLevelDrop b (Word.depth w) amplitude) := by
      apply FinSum.sumC_congr
      intro c
      unfold omegaEdgeCost omegaSectorLevelDrop
      rw [omegaMatchedSide_selected_edge_drop]
    rw [hc, LocalStar.sumC_const]
    rfl
  rw [he]
  exact omegaWordLevelSum_depth (TreeN.succ b) n (fun k =>
    omegaNoteArity b * (omegaSectorLevelDrop b k amplitude * omegaSectorLevelDrop b k amplitude))



theorem omegaSectorLevelDrop_decay (b n : TreeN) (amplitude : QStar) :
    omegaSectorLevelDrop b n amplitude =
      amplitude * (omegaNoteDecay b (TreeN.succ n) + -omegaNoteDecay b n) := by
  unfold omegaSectorLevelDrop omegaNoteSectorProfile
  rw [← CRing.mul_sub, neg_add, neg_neg, add_add_add_comm, add_neg_cancel, zero_add]
  rw [add_comm]

theorem omegaSectorLevelDrop_succ (b n : TreeN) (amplitude : QStar) :
    omegaSectorLevelDrop b (TreeN.succ n) amplitude =
      inv (omegaNoteArity b) * omegaSectorLevelDrop b n amplitude := by
  rw [omegaSectorLevelDrop_decay, omegaSectorLevelDrop_decay]
  rw [omegaNoteDecay_succ b (TreeN.succ n), omegaNoteDecay_succ b n]
  change amplitude * ((inv (omegaNoteArity b) * (inv (omegaNoteArity b) * omegaNoteDecay b n)) +
      -(inv (omegaNoteArity b) * omegaNoteDecay b n)) = _
  rw [← CRing.mul_sub]
  rw [← mul_assoc, mul_comm amplitude (inv (omegaNoteArity b)), mul_assoc]
  rfl



theorem omegaMatchedSideShellEnergy_succ (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellEnergy b z label hl amplitude (TreeN.succ n) =
      inv (omegaNoteArity b) * omegaMatchedSideShellEnergy b z label hl amplitude n := by
  rw [omegaMatchedSideShellEnergy_exact, omegaMatchedSideShellEnergy_exact,
    omegaSectorLevelDrop_succ]
  change (omegaNoteArity b * omegaWordLevelCount (TreeN.succ b) n) *
      (omegaNoteArity b * ((inv (omegaNoteArity b) * omegaSectorLevelDrop b n amplitude) *
        (inv (omegaNoteArity b) * omegaSectorLevelDrop b n amplitude))) =
    inv (omegaNoteArity b) * (omegaWordLevelCount (TreeN.succ b) n *
      (omegaNoteArity b * (omegaSectorLevelDrop b n amplitude * omegaSectorLevelDrop b n amplitude)))
  have hc : omegaNoteArity b * inv (omegaNoteArity b) = 𝟙 :=
    LocalStar.mul_inv_self (omegaNoteArity_ne_zero b)
  have hleft : (omegaNoteArity b * omegaWordLevelCount (TreeN.succ b) n) *
      (omegaNoteArity b * ((inv (omegaNoteArity b) * omegaSectorLevelDrop b n amplitude) *
        (inv (omegaNoteArity b) * omegaSectorLevelDrop b n amplitude))) =
      omegaWordLevelCount (TreeN.succ b) n *
        (omegaSectorLevelDrop b n amplitude * omegaSectorLevelDrop b n amplitude) := by
    rw [mul_mul_mul_comm (omegaNoteArity b) (omegaWordLevelCount (TreeN.succ b) n),
      mul_mul_mul_comm (inv (omegaNoteArity b)) (omegaSectorLevelDrop b n amplitude),
      mul_left_comm (omegaWordLevelCount (TreeN.succ b) n),
      ← mul_assoc, mul_mul_mul_comm (omegaNoteArity b) (omegaNoteArity b), hc,
      one_mul, one_mul]
  have hright : inv (omegaNoteArity b) * (omegaWordLevelCount (TreeN.succ b) n *
      (omegaNoteArity b * (omegaSectorLevelDrop b n amplitude * omegaSectorLevelDrop b n amplitude))) =
      omegaWordLevelCount (TreeN.succ b) n *
        (omegaSectorLevelDrop b n amplitude * omegaSectorLevelDrop b n amplitude) := by
    rw [mul_left_comm (inv (omegaNoteArity b)) (omegaWordLevelCount (TreeN.succ b) n),
      ← mul_assoc (inv (omegaNoteArity b)) (omegaNoteArity b),
      mul_comm (inv (omegaNoteArity b)) (omegaNoteArity b), hc, one_mul]
  exact hleft.trans hright.symm


theorem omegaMatchedSideShellEnergy_decay (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) (amplitude : QStar) (n : TreeN) :
    omegaMatchedSideShellEnergy b z label hl amplitude n =
      omegaNoteDecay b n * omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero := by
  induction n with
  | nil =>
      change omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero =
        omegaNoteDecay b TreeN.zero * omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero
      rw [omegaNoteDecay_zero, one_mul]
  | cons c n ih =>
      cases c
      change omegaMatchedSideShellEnergy b z label hl amplitude (TreeN.succ n) =
        omegaNoteDecay b (TreeN.succ n) * omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero
      rw [omegaMatchedSideShellEnergy_succ, omegaNoteDecay_succ, ih]
      change inv (omegaNoteArity b) * (omegaNoteDecay b n *
        omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero) =
        (inv (omegaNoteArity b) * omegaNoteDecay b n) *
          omegaMatchedSideShellEnergy b z label hl amplitude TreeN.zero
      rw [mul_assoc]

end Rootless
end LocalStar
