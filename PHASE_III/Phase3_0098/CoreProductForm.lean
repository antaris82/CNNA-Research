import Phase3_0097.CoreDistance
import Rootless_Global.G704HaarPointFormBound

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

theorem p3cv_weighted_root_split {q : TreeN} (x : FinPot q) :
    omegaHaarWeightedPair x x = x.fn []*x.fn [] + omegaHaarWeightedPair (r181MeanFreePot x) (r181MeanFreePot x) := by
  let N := x.dep
  have hm : VanishFrom (r181MeanFreePot x).fn (TreeN.succ N) := by
    intro w hw
    cases w with
    | nil => rfl
    | cons c w => exact x.vanishFrom (c::w) hw
  rw [omegaHaarWeightedPair_on x x x.vanishFrom,omegaHaarWeightedPair_on _ _ hm]
  have hroot : sumL (Tfull q N).verts (fun w => pt ([] : Word (Child q)) w * (x.fn []*x.fn [])) = x.fn []*x.fn [] :=
    sumL_pt_mem (Tfull q N).nodup ((Tfull_mem N []).mpr (TreeN.zero_le N)) _
  rw [← hroot,← sumL_add]
  apply sumL_congr
  intro w _
  cases w with
  | nil =>
    change (inv (𝟙 : QStar)*x.fn [])*x.fn [] = pt ([] : Word (Child q)) []*(x.fn []*x.fn []) +
      (inv (𝟙 : QStar)*𝟘)*𝟘
    rw [inv_one,pt_self]; simp only [one_mul,mul_zero,add_zero]
  | cons c w =>
    change (omegaSectorCylinderWeight q (Word.depth (c::w))*x.fn (c::w))*x.fn (c::w) =
      pt ([] : Word (Child q)) (c::w)*(x.fn []*x.fn []) +
      (omegaSectorCylinderWeight q (Word.depth (c::w))*x.fn (c::w))*x.fn (c::w)
    rw [pt_ne (by intro h; cases h),zero_mul,zero_add]

def p3cvCoreProductEnergy (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (u : R186DiracCore q) : QStar :=
  (omegaHaarWeightedForm q hq).sq u.1 + (omegaHaarFormNorm q hq hp).sq u.2

theorem p3cv_core_product_energy_lower (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (u : R186DiracCore q) :
    p3cuCoreAugmentedEnergy q u ≤ p3cvCoreProductEnergy q hq hp u := by
  let a := omegaHaarWeightedPair u.1 u.1
  let e := omegaHaarFiniteEnergyPair u.2 u.2
  let c := u.2.fn []*u.2.fn []
  let m := omegaHaarWeightedPair (r181MeanFreePot u.2) (r181MeanFreePot u.2)
  change a+e+c ≤ a+(omegaHaarWeightedPair u.2 u.2+e)
  rw [p3cv_weighted_root_split u.2]
  change a+e+c ≤ a+(c+m+e)
  rw [add_assoc a e c,add_comm e c,add_assoc c m e,add_comm m e,← add_assoc c e m,← add_assoc a (c+e) m]
  exact le_add_of_nonneg_right (omegaHaarWeightedPair_nonneg hq _)

theorem p3cv_core_product_energy_upper (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (hp : (𝟘 : QStar) ≤ natCast q + -𝟙) (hq1 : (𝟙 : QStar) ≤ natCast q)
    (hb1 : (𝟙 : QStar) ≤ natCast q + -𝟙) (u : R186DiracCore q) :
    p3cvCoreProductEnergy q hq hp u ≤ p3cuCoreAugmentedEnergy q u + p3cuCoreAugmentedEnergy q u := by
  let a := omegaHaarWeightedPair u.1 u.1
  let e := omegaHaarFiniteEnergyPair u.2 u.2
  let c := u.2.fn []*u.2.fn []
  let m := omegaHaarWeightedPair (r181MeanFreePot u.2) (r181MeanFreePot u.2)
  have hm : m ≤ e := by
    change omegaHaarWeightedPair (r181MeanFreePot u.2) (r181MeanFreePot u.2) ≤ omegaHaarFiniteEnergyPair u.2 u.2
    exact le_trans (r184MeanFree_norm_le_energy hq hq1 hb1 (r181MeanFreePot u.2) rfl)
      (by rw [r186Energy_meanFree_left,r186Energy_meanFree_right]; exact le_refl _)
  change a+(omegaHaarWeightedPair u.2 u.2+e) ≤ (a+e+c)+(a+e+c)
  rw [p3cv_weighted_root_split u.2]
  change a+(c+m+e) ≤ (a+e+c)+(a+e+c)
  have h := add_le_add_left a (add_le_add_right e (add_le_add_left c hm))
  have h2 : a+(c+e+e) = (a+e+c)+e := by rw [← add_assoc a (c+e) e,← add_assoc a c e,add_right_comm a c e]
  have h3 : (a+e+c)+e ≤ (a+e+c)+(a+e+c) := by
    apply add_le_add_left
    have ha := omegaHaarWeightedPair_nonneg hq u.1
    have hc := mul_self_nonneg (u.2.fn [])
    have he : e ≤ a+e := by rw [add_comm a e]; exact le_add_of_nonneg_right ha
    exact le_trans he (le_add_of_nonneg_right hc)
  rw [h2] at h
  exact le_trans h h3

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cv_weighted_root_split
#print axioms LocalStar.Rootless.p3cvCoreProductEnergy
#print axioms LocalStar.Rootless.p3cv_core_product_energy_lower
#print axioms LocalStar.Rootless.p3cv_core_product_energy_upper
