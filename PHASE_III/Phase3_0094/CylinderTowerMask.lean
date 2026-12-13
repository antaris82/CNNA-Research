import Phase3_0093.CylinderMask
import Rootless_Global.G383RecursiveCylinderHaar

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy

theorem p3cr_low_nested {q : TreeN} (n m : TreeN) (hn : TreeN.PathLE n m) (p : FinPot q) :
    FinPot.Eqv (p3cpLowPot n (p3cpLowPot m p)) (p3cpLowPot n p) := by
  intro w
  cases w with
  | nil => change 𝟙 * (𝟙 * p.fn []) = 𝟙 * p.fn []; rw [one_mul]
  | cons c u =>
    change (if TreeN.PathLE n (Word.depth u) then 𝟘 else 𝟙) *
      ((if TreeN.PathLE m (Word.depth u) then 𝟘 else 𝟙) * p.fn (c::u)) =
      (if TreeN.PathLE n (Word.depth u) then 𝟘 else 𝟙) * p.fn (c::u)
    by_cases h : TreeN.PathLE n (Word.depth u)
    · rw [ite_eq_left h,zero_mul,zero_mul]
    · have hm : ¬ TreeN.PathLE m (Word.depth u) := fun hm => h (TreeN.le_trans hn hm)
      rw [ite_eq_right h,ite_eq_right hm,one_mul]

private theorem lowCongr {q : TreeN} (n : TreeN) {p r : FinPot q} (h : FinPot.Eqv p r) :
    FinPot.Eqv (p3cpLowPot n p) (p3cpLowPot n r) := by
  intro w
  change p3cpLowFactor n (Word.depth w) * p.fn w = p3cpLowFactor n (Word.depth w) * r.fn w
  rw [h w]

private theorem lowCodeFixed {q n : TreeN} (C : OmegaLevelHaarCode q n) :
    FinPot.Eqv (p3cpLowPot n (omegaHaarWordPot C)) (omegaHaarWordPot C) := by
  intro w
  cases w with
  | nil => change 𝟙 * (omegaHaarWordPot C).fn [] = _; rw [one_mul]
  | cons c u =>
    change (if TreeN.PathLE n (Word.depth u) then 𝟘 else 𝟙) * (omegaHaarWordPot C).fn (c::u) = _
    by_cases h : TreeN.PathLE n (Word.depth u)
    · rw [ite_eq_left h,zero_mul]
      exact (omegaHaarWordPot_vanishFrom C (c::u) (TreeN.PathLE.succ_le UnitChild.only UnitChild.only h)).symm
    · rw [ite_eq_right h,one_mul]

theorem p3cr_low_cylinder_tower (q n j : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) :
    FinPot.Eqv (p3cpLowPot n (omegaHaarWordPot (omegaLevelHaarAnalyze q hq (j+n)
      (omegaCylinderLevelRestrict q (j+n) f))))
      (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n
        (omegaCylinderLevelRestrict q n (omegaCylinderTowerMean q j f)))) := by
  induction j generalizing f with
  | nil => exact lowCodeFixed _
  | cons c j ih =>
    cases c
    let p := omegaHaarWordPot (omegaLevelHaarAnalyze q hq (TreeN.succ (j+n))
      (omegaCylinderLevelRestrict q (TreeN.succ (j+n)) f))
    let r := omegaHaarWordPot (omegaLevelHaarAnalyze q hq (j+n)
      (omegaCylinderLevelRestrict q (j+n) (omegaCylinderMean q f)))
    have hstep : FinPot.Eqv (p3cpLowPot (j+n) p) r := by
      have h := p3cq_low_cylinder_mean q (j+n) hq (omegaCylinderLevelRestrict q (TreeN.succ (j+n)) f)
      rw [omegaCylinderLevelMean_restrict q (j+n) f] at h
      exact h
    have hn : TreeN.PathLE n (j+n) := by rw [TreeN.add_comm j n]; exact TreeN.le_add n j
    intro w
    change (p3cpLowPot n p).fn w = (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n
      (omegaCylinderLevelRestrict q n (omegaCylinderTowerMean q j (omegaCylinderMean q f))))).fn w
    exact ((p3cr_low_nested n (j+n) hn p w).symm.trans (lowCongr n hstep w)).trans
      (ih (omegaCylinderMean q f) w)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cr_low_nested
#print axioms LocalStar.Rootless.p3cr_low_cylinder_tower
