import Rootless_Global.G146OmegaHaarGroupMerge
import Rootless_Global.G103InfiniteBranchMean
import Rootless_Global.G236FiniteCofiniteSiblingBridge
import Rootless_Global.G237FiniteFullSiblingCurrentBalance

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- A nonempty finite family whose values are all `m` has mean `m`.
    This is an algebraic fact, with no infinite-terminal assumption. -/
theorem omegaConstantExtraChildren_mean {α : Type}
    (ds : List α) (hds : ∃ d, InL d ds)
    (a : α → QStar) (m : QStar)
    (hm : ∀ d, InL d ds → a d = m) :
    omegaFiniteMean ds a = m := by
  calc
    omegaFiniteMean ds a = omegaFiniteMean ds (fun _ => m) := by
      unfold omegaFiniteMean
      have hs : sumL ds a = sumL ds (fun _ => m) := by
        apply sumL_congr
        intro d hd
        exact hm d hd
      rw [hs]
    _ = m := omegaFiniteMean_constant_of_nonempty ds hds m

/-- The within-group transverse energy of constant extra children vanishes. -/
theorem omegaConstantExtraChildren_variance_zero {α : Type}
    (ds : List α) (hds : ∃ d, InL d ds)
    (a : α → QStar) (m : QStar)
    (hm : ∀ d, InL d ds → a d = m) :
    omegaHaarVariance ds a = 𝟘 := by
  unfold omegaHaarVariance
  rw [omegaConstantExtraChildren_mean ds hds a m hm]
  apply sumL_eq_zero
  intro d hd
  rw [hm d hd, add_neg_cancel, zero_mul]

/-- Two-group energy identity with all extra terminal values equal to `m`.
    The pooled center is the actual freely minimizing finite mean. -/
theorem omegaFiniteConstantExtras_group_energy {α : Type}
    (cs ds : List α)
    (hcs : ∃ c, InL c cs) (hds : ∃ d, InL d ds)
    (a : α → QStar) (m : QStar)
    (hm : ∀ d, InL d ds → a d = m) :
    omegaHaarVariance (appL cs ds) a =
      omegaHaarVariance cs a +
        (omegaHaarLongEnergy cs a (omegaFiniteMean (appL cs ds) a) +
         omegaHaarLongEnergy ds a (omegaFiniteMean (appL cs ds) a)) := by
  have h := omegaHaar_merged_variance cs ds hcs hds a
  unfold omegaHaarWithinTwo omegaHaarBetweenTwo
    omegaHaarGroupCenterEnergy at h
  rw [omegaConstantExtraChildren_variance_zero ds hds a m hm,
      add_zero] at h
  exact h

/-- Explicit finite multiplicities in the exact pooled-response energy.
    This does not yet assert a limiting modulus as the extra count grows. -/
theorem omegaFiniteConstantExtras_group_count_energy {α : Type}
    (cs ds : List α)
    (hcs : ∃ c, InL c cs) (hds : ∃ d, InL d ds)
    (a : α → QStar) (m : QStar)
    (hm : ∀ d, InL d ds → a d = m) :
    omegaHaarVariance (appL cs ds) a =
      omegaHaarVariance cs a +
        (natCast (countL cs) *
            ((omegaFiniteMean (appL cs ds) a + -omegaFiniteMean cs a) *
             (omegaFiniteMean (appL cs ds) a + -omegaFiniteMean cs a)) +
         natCast (countL ds) *
            ((omegaFiniteMean (appL cs ds) a + -m) *
             (omegaFiniteMean (appL cs ds) a + -m))) := by
  have h := omegaFiniteConstantExtras_group_energy cs ds hcs hds a m hm
  unfold omegaHaarLongEnergy at h
  rw [omegaFiniteSumConstant, omegaFiniteSumConstant,
    omegaConstantExtraChildren_mean ds hds a m hm] at h
  exact h

/-- Fixing additional children at `m` cannot raise the free finite
    response energy above the globally pinned cofinite energy. -/
theorem omegaFiniteConstantExtras_free_le_full {α : Type}
    (cs ds : List α) (hcs : ∃ c, InL c cs)
    (a : α → QStar) (m : QStar)
    (hm : ∀ d, InL d ds → a d = m) :
    omegaHaarVariance (appL cs ds) a ≤
      sumL cs (fun c => (m + -a c) * (m + -a c)) := by
  have hne : ∃ c, InL c (appL cs ds) := by
    obtain ⟨c, hc⟩ := hcs
    exact ⟨c, inL_appL_left ds hc⟩
  have hmin := omegaFiniteMean_min (appL cs ds) hne a m
  change omegaHaarVariance (appL cs ds) a ≤
    sumL (appL cs ds) (fun c => (m + -a c) * (m + -a c)) at hmin
  have hz : sumL ds (fun d => (m + -a d) * (m + -a d)) = 𝟘 := by
    apply sumL_eq_zero
    intro d hd
    rw [hm d hd, add_neg_cancel, zero_mul]
  rw [sumL_appL, hz, add_zero] at hmin
  exact hmin

/-- Actual finite global Ω-response on a union of observed children and
    a finite group whose boundary values are fixed at the common reference `m`.
    Unobserved children remain free. This is NOT the full infinite trace. -/
theorem omegaFiniteConstantExtras_global_response
    (v : OmegaNode TreeN.zero) (cs ds : List TreeN)
    (hcs : NodupL cs) (hds : NodupL ds)
    (hcne : ∃ c, InL c cs)
    (hdisj : ∀ c, InL c cs → InL c ds → False)
    (g : OmegaNode TreeN.zero → QStar) (m : QStar)
    (hm : ∀ d, InL d ds → g (omegaStep TreeN.zero v d) = m) :
    OmegaFiniteFreeResponse (omegaSiblingTerminals v (appL cs ds)) g
      (omegaSiblingMeanPotential v (appL cs ds) g)
      (omegaSiblingMeanEnergy v (appL cs ds) g) ∧
    omegaSiblingMeanEnergy v (appL cs ds) g ≤
      sumL cs (fun c =>
        (m + -g (omegaStep TreeN.zero v c)) *
        (m + -g (omegaStep TreeN.zero v c))) := by
  have hne : ∃ c, InL c (appL cs ds) := by
    obtain ⟨c, hc⟩ := hcne
    exact ⟨c, inL_appL_left ds hc⟩
  have hnd : NodupL (appL cs ds) :=
    nodup_appL_of_disj cs ds hcs hds hdisj
  constructor
  · exact omegaFiniteFreeResponse_finiteSiblings v (appL cs ds) hnd hne g
  · exact omegaFiniteConstantExtras_free_le_full cs ds hcne
      (fun c => g (omegaStep TreeN.zero v c)) m hm

end Rootless
end LocalStar
