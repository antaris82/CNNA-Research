import Rootless_Global.G266PrimitiveSectorLevels
import Rootless_Global.G346SelectedSubtreeTrace
import Rootless_Global.G351BinaryCapacity
import Foundation.WordAlgebra

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaBinaryAlphabet : TreeN := TreeN.succ (TreeN.succ TreeN.zero)

def omegaBinaryChartNode (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN)
    (w : Word (Child omegaBinaryAlphabet)) : OmegaNode TreeN.zero :=
  omegaDescend TreeN.zero root (mapL ι w)

def omegaBinaryChartEdge (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN)
    (w : Word (Child omegaBinaryAlphabet))
    (c : Child omegaBinaryAlphabet) : OmegaOrientedEdge TreeN.zero :=
  (omegaBinaryChartNode root ι w, ι c)

theorem omegaBinaryChartNode_injective
    (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN)
    (hι : Function.Injective ι) :
    Function.Injective (omegaBinaryChartNode root ι) := by
  intro w t h
  apply WordAlg.mapL_injective hι
  exact omegaDescend_word_injective TreeN.zero root _ _ h

theorem omegaBinaryChartEdge_injective
    (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN)
    (hι : Function.Injective ι)
    (w t : Word (Child omegaBinaryAlphabet))
    (c d : Child omegaBinaryAlphabet)
    (h : omegaBinaryChartEdge root ι w c = omegaBinaryChartEdge root ι t d) :
    w = t ∧ c = d := by
  exact ⟨omegaBinaryChartNode_injective root ι hι (congrArg Prod.fst h),
    hι (congrArg Prod.snd h)⟩

theorem omegaBinaryChartNode_selected
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (ι : Child omegaBinaryAlphabet → TreeN)
    (hselected : ∀ c : Child omegaBinaryAlphabet, InL (ι c) cs)
    (w : Word (Child omegaBinaryAlphabet)) :
    OmegaSelectedDescendant root cs (omegaBinaryChartNode root ι w) := by
  induction w with
  | nil => exact OmegaSelectedDescendant.origin
  | cons c w ih =>
    change OmegaSelectedDescendant root cs
      (omegaStep TreeN.zero (omegaBinaryChartNode root ι w) (ι c))
    exact OmegaSelectedDescendant.child ih (ι c) (hselected c)

def omegaBinaryEmbeddedLevel (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (n : TreeN) :
    List (OmegaOrientedEdge TreeN.zero) :=
  bindL (fun w => mapL (omegaBinaryChartEdge root ι w)
    (Child.enum omegaBinaryAlphabet)) (omegaSectorWords omegaBinaryAlphabet n)

theorem omegaBinaryEmbeddedLevel_member (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaBinaryEmbeddedLevel root ι n)) :
    ∃ (w : Word (Child omegaBinaryAlphabet))
      (c : Child omegaBinaryAlphabet),
      Word.depth w = n ∧ e = omegaBinaryChartEdge root ι w c := by
  obtain ⟨w, hw, hm⟩ := (inL_bindL_iff _ _ _).mp he
  obtain ⟨c, _, hc⟩ := inL_mapL_inv hm
  exact ⟨w, c, omegaSectorWords_depth omegaBinaryAlphabet n w hw, hc⟩

theorem omegaBinaryEmbeddedLevel_nodup (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN)
    (hι : Function.Injective ι) (n : TreeN) :
    NodupL (omegaBinaryEmbeddedLevel root ι n) := by
  unfold omegaBinaryEmbeddedLevel
  apply nodup_bindL _ (omegaSectorWords_nodup omegaBinaryAlphabet n)
  · intro w
    apply sectorNodupMap _ _ _ (Child.nodup_enum omegaBinaryAlphabet)
    intro c d h
    exact (omegaBinaryChartEdge_injective root ι hι w w c d h).2
  · intro w t e hw ht
    obtain ⟨c, _, hc⟩ := inL_mapL_inv hw
    obtain ⟨d, _, hd⟩ := inL_mapL_inv ht
    exact (omegaBinaryChartEdge_injective root ι hι w t c d (hc.symm.trans hd)).1

def omegaBinaryEmbeddedCut (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) : TreeN →
    List (OmegaOrientedEdge TreeN.zero)
  | [] => []
  | _ :: n => appL (omegaBinaryEmbeddedLevel root ι n)
      (omegaBinaryEmbeddedCut root ι n)

theorem omegaBinaryEmbeddedCut_member (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaBinaryEmbeddedCut root ι n)) :
    ∃ (w : Word (Child omegaBinaryAlphabet))
      (c : Child omegaBinaryAlphabet),
      TreeN.PathLT (Word.depth w) n ∧ e = omegaBinaryChartEdge root ι w c := by
  induction n with
  | nil => exact he.elim
  | cons a n ih =>
    cases a
    change InL e (appL (omegaBinaryEmbeddedLevel root ι n)
      (omegaBinaryEmbeddedCut root ι n)) at he
    cases inL_appL_cases _ _ he with
    | inl hm =>
      obtain ⟨w, c, hw, hc⟩ := omegaBinaryEmbeddedLevel_member root ι n e hm
      refine ⟨w, c, ?_, hc⟩
      rw [hw]
      exact TreeN.lt_succ_self n
    | inr hm =>
      obtain ⟨w, c, hw, hc⟩ := ih hm
      exact ⟨w, c, TreeN.lt_trans hw (TreeN.lt_succ_self n), hc⟩

theorem omegaBinaryEmbeddedCut_contains (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (n : TreeN)
    (w : Word (Child omegaBinaryAlphabet))
    (c : Child omegaBinaryAlphabet)
    (h : TreeN.PathLT (Word.depth w) n) :
    InL (omegaBinaryChartEdge root ι w c) (omegaBinaryEmbeddedCut root ι n) := by
  induction n with
  | nil => exact (TreeN.not_lt_zero _ h).elim
  | cons a n ih =>
    cases a
    change TreeN.PathLT (Word.depth w) (TreeN.succ n) at h
    change InL (omegaBinaryChartEdge root ι w c)
      (appL (omegaBinaryEmbeddedLevel root ι n) (omegaBinaryEmbeddedCut root ι n))
    cases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ h) with
    | inl he =>
      apply inL_appL_left
      rw [← he]
      unfold omegaBinaryEmbeddedLevel
      apply (inL_bindL_iff _ _ _).mpr
      exact ⟨w, omegaSectorWords_complete omegaBinaryAlphabet w,
        inL_mapL (omegaBinaryChartEdge root ι w) (Child.mem_enum omegaBinaryAlphabet c)⟩
    | inr ht =>
      exact inL_appL_right _ (ih ht)

theorem omegaBinaryEmbeddedCut_nodup (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN)
    (hι : Function.Injective ι) (n : TreeN) :
    NodupL (omegaBinaryEmbeddedCut root ι n) := by
  induction n with
  | nil => exact trivial
  | cons a n ih =>
    cases a
    change NodupL (appL (omegaBinaryEmbeddedLevel root ι n)
      (omegaBinaryEmbeddedCut root ι n))
    apply nodup_appL_of_disj _ _ (omegaBinaryEmbeddedLevel_nodup root ι hι n) ih
    intro e he hf
    obtain ⟨w, c, hw, heq⟩ := omegaBinaryEmbeddedLevel_member root ι n e he
    obtain ⟨t, d, ht, hteq⟩ := omegaBinaryEmbeddedCut_member root ι n e hf
    have hwt := (omegaBinaryChartEdge_injective root ι hι w t c d
      (heq.symm.trans hteq)).1
    rw [← hwt, hw] at ht
    exact TreeN.lt_irrefl n ht

theorem omegaBinaryEmbeddedCut_nested (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN) (n m : TreeN)
    (hnm : TreeN.PathLE n m) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaBinaryEmbeddedCut root ι n)) :
    InL e (omegaBinaryEmbeddedCut root ι m) := by
  obtain ⟨w, c, hd, rfl⟩ := omegaBinaryEmbeddedCut_member root ι n e he
  exact omegaBinaryEmbeddedCut_contains root ι m w c (TreeN.lt_of_lt_of_le hd hnm)

theorem omegaBinaryEmbeddedCut_selected (root : OmegaNode TreeN.zero)
    (cs : List TreeN) (ι : Child omegaBinaryAlphabet → TreeN)
    (hselected : ∀ c : Child omegaBinaryAlphabet, InL (ι c) cs)
    (n : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaBinaryEmbeddedCut root ι n)) :
    ∃ w : OmegaNode TreeN.zero, OmegaSelectedDescendant root cs w ∧
      ∃ c, InL c cs ∧ e = (w, c) := by
  obtain ⟨w, c, _, heq⟩ := omegaBinaryEmbeddedCut_member root ι n e he
  refine ⟨omegaBinaryChartNode root ι w,
    omegaBinaryChartNode_selected root cs ι hselected w, ι c, hselected c, ?_⟩
  exact heq

theorem omegaBinaryEmbeddedCut_energy_le_global
    (root : OmegaNode TreeN.zero)
    (ι : Child omegaBinaryAlphabet → TreeN)
    (hι : Function.Injective ι)
    (U : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hM : omegaEnergyBound TreeN.zero U M) (n : TreeN) :
    omegaEnergyOn TreeN.zero U (omegaBinaryEmbeddedCut root ι n) ≤ M :=
  hM _ (omegaBinaryEmbeddedCut_nodup root ι hι n)

end Rootless
end LocalStar
