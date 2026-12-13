import Rootless_Global.G444HaarBoundarySpectralEnergy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaHaarFamily_global_kirchhoff {α : Type} (b : TreeN) (root : OmegaNode TreeN.zero)
    (w : α → Word (Child (TreeN.succ b))) (A : α → TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (L : List α)
    (hbal : ∀ a, InL a L → FinSum.sumC (TreeN.succ b) (fun c => A a c.idx) = 𝟘) (v : OmegaNode TreeN.zero) :
    (∀ k, ¬ TreeN.PathLT k (TreeN.succ b) →
      sumL L (fun a => omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (w a)) (A a) (omegaStep TreeN.zero v k)) =
      sumL L (fun a => omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (w a)) (A a) v)) ∧
    sumL L (fun a => omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (w a)) (A a) (omegaParent TreeN.zero v)) +
      FinSum.sumC (TreeN.succ b) (fun c => sumL L (fun a => omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (w a)) (A a) (omegaStep TreeN.zero v c.idx))) =
      (omegaNoteArity b + 𝟙) * sumL L (fun a => omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (w a)) (A a) v) := by
  let U := fun a => omegaShiftedHaarMode b (omegaSelectedWordNode TreeN.zero root (w a)) (A a)
  constructor
  · intro k hk
    apply sumL_congr
    intro a ha
    exact (omegaShiftedHaarMode_global_kirchhoff b _ (A a) z label hl (hbal a ha) v).1 k hk
  · change sumL L (fun a => U a (omegaParent TreeN.zero v)) +
      FinSum.sumC (TreeN.succ b) (fun c => sumL L (fun a => U a (omegaStep TreeN.zero v c.idx))) =
      (omegaNoteArity b + 𝟙) * sumL L (fun a => U a v)
    rw [← FTree.sumL_sumC_swap L (fun a c => U a (omegaStep TreeN.zero v c.idx)),← sumL_add,← sumL_mul_left]
    apply sumL_congr
    intro a ha
    exact (omegaShiftedHaarMode_global_kirchhoff b _ (A a) z label hl (hbal a ha) v).2

theorem omegaHaarFamily_spectral_energy {α : Type} (b : TreeN) (root : OmegaNode TreeN.zero)
    (w : α → Word (Child (TreeN.succ (TreeN.succ b)))) (A : α → TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (L : List α)
    (hn : NodupL (mapL w L))
    (hbal : ∀ a, InL a L → FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A a c.idx) = 𝟘) :
    OmegaExactPrimitiveEnergy TreeN.zero
      (fun x => sumL L (fun a => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root (w a)) (A a) x))
      (sumL L (fun a => omegaHaarEnergyRate (TreeN.succ (TreeN.succ b)) (Word.depth (w a)) *
        omegaFiniteCylinderPair (omegaHaarBlockCode (w a) (A a)) (omegaHaarBlockCode (w a) (A a)))) := by
  have h : sumL L (fun a => omegaHaarEnergyRate (TreeN.succ (TreeN.succ b)) (Word.depth (w a)) *
        omegaFiniteCylinderPair (omegaHaarBlockCode (w a) (A a)) (omegaHaarBlockCode (w a) (A a))) =
      sumL L (fun a => omegaBalancedAmplitudeNorm (TreeN.succ b) (A a) * (𝟙 + -inv (omegaNoteArity (TreeN.succ b)))) := by
    apply sumL_congr
    intro a _
    exact omegaHaarBlock_energy_rate (TreeN.succ b) (natCast_pos (TreeN.zero_lt_succ _)) (w a) (A a)
  rw [h]
  exact omegaHaarFamily_distinct_energy_exact b root w A z label hl L hn hbal

end Rootless
end LocalStar
