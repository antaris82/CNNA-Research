import Rootless_Global.G690HaarSpectralCounting
import Foundation.ListSums

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy

private theorem p3co_rate_step (b n : TreeN) :
    omegaHaarEnergyRate (TreeN.succ b) (TreeN.succ n) =
      natCast (TreeN.succ b) * omegaHaarEnergyRate (TreeN.succ b) n := by
  unfold omegaHaarEnergyRate
  change (natCast (TreeN.succ b)+ -𝟙)*(natCast (TreeN.succ b)*omegaWordLevelCount (TreeN.succ b) n) =
      natCast (TreeN.succ b)*((natCast (TreeN.succ b)+ -𝟙)*omegaWordLevelCount (TreeN.succ b) n)
  rw [mul_left_comm]

theorem p3co_rate_offset_ge (b N k : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    omegaHaarEnergyRate (TreeN.succ b) N ≤ omegaHaarEnergyRate (TreeN.succ b) (N+k) := by
  induction k with
  | nil => change _ ≤ omegaHaarEnergyRate (TreeN.succ b) (N+TreeN.zero); rw [TreeN.add_zero]; exact TOField.le_refl _
  | cons c k ih =>
    cases c
    change _ ≤ omegaHaarEnergyRate (TreeN.succ b) (N+TreeN.succ k); rw [TreeN.add_succ,p3co_rate_step]
    have hq : (𝟙 : QStar) ≤ natCast (TreeN.succ b) := by
      rw [← TOField.natCast_one]
      exact TOField.natCast_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ b))
    have hh := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (r181HaarRate_pos b (N+k) hb)) hq
    rw [one_mul] at hh
    exact TOField.le_trans ih hh

theorem p3co_spectral_tail_bound (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (L : List TreeN) (a : TreeN → QStar) (ha : ∀ k, InL k L → 𝟘 ≤ a k) :
    omegaHaarEnergyRate (TreeN.succ b) N * sumL L a ≤
      sumL L (fun k => omegaHaarEnergyRate (TreeN.succ b) (N+k) * a k) := by
  rw [← sumL_mul_left]
  apply sumL_le
  intro k hk
  exact TOField.mul_le_mul_of_nonneg_right (ha k hk) (p3co_rate_offset_ge b N k hb)

theorem p3co_spectral_tail_sharp (b N : TreeN) (a : QStar) :
    omegaHaarEnergyRate (TreeN.succ b) N * sumL [TreeN.zero] (fun _ => a) =
      sumL [TreeN.zero] (fun k => omegaHaarEnergyRate (TreeN.succ b) (N+k) * a) := by
  change omegaHaarEnergyRate (TreeN.succ b) N * (a + 𝟘) =
    omegaHaarEnergyRate (TreeN.succ b) (N+TreeN.zero) * a + 𝟘
  rw [TreeN.add_zero]; simp only [add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3co_rate_offset_ge
#print axioms LocalStar.Rootless.p3co_spectral_tail_bound
#print axioms LocalStar.Rootless.p3co_spectral_tail_sharp
