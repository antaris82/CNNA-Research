import Rootless_Global.G416FiniteCylinderQuotientForm
import LocalStar.L2Match

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def omegaHaarWeightPot {q : TreeN} (u : FinPot q) : FinPot q where
  fn := fun w => omegaSectorCylinderWeight q (Word.depth w) * u.fn w
  supp := u.supp
  vanish := fun w hw => by rw [u.vanish w hw, mul_zero]

def omegaHaarWeightedPair {q : TreeN} (u v : FinPot q) : QStar :=
  pair0 (omegaHaarWeightPot u) v

theorem omegaHaarWeightedPair_on {q n : TreeN} (u v : FinPot q)
    (hu : VanishFrom u.fn (TreeN.succ n)) :
    omegaHaarWeightedPair u v = sumL (Tfull q n).verts
      (fun w => (omegaSectorCylinderWeight q (Word.depth w) * u.fn w) * v.fn w) := by
  have hw : VanishFrom (omegaHaarWeightPot u).fn (TreeN.succ n) := by
    intro w hn
    change omegaSectorCylinderWeight q (Word.depth w) * u.fn w = 𝟘
    rw [hu w hn, mul_zero]
  exact pair0_eq (v := v) hw

theorem omegaHaarWeightedPair_comm {q : TreeN} (u v : FinPot q) :
    omegaHaarWeightedPair u v = omegaHaarWeightedPair v u := by
  let n := TreeN.maxN u.dep v.dep
  have hu := vanishFrom_mono u.vanishFrom (succ_le_succ' (TreeN.le_maxN_left u.dep v.dep))
  have hv := vanishFrom_mono v.vanishFrom (succ_le_succ' (TreeN.le_maxN_right u.dep v.dep))
  rw [omegaHaarWeightedPair_on u v (n := n) hu, omegaHaarWeightedPair_on v u (n := n) hv]
  apply sumL_congr
  intro w _
  rw [mul_assoc, mul_comm (u.fn w) (v.fn w), ← mul_assoc]

theorem omegaHaarWeightedPair_add_left {q : TreeN} (u v w : FinPot q) :
    omegaHaarWeightedPair (u.add v) w = omegaHaarWeightedPair u w + omegaHaarWeightedPair v w := by
  unfold omegaHaarWeightedPair
  have h : FinPot.Eqv (omegaHaarWeightPot (u.add v)) ((omegaHaarWeightPot u).add (omegaHaarWeightPot v)) := by
    intro x
    change omegaSectorCylinderWeight q (Word.depth x) * (u.fn x + v.fn x) = _
    exact left_distrib _ _ _
  rw [pair0_congr h (FinPot.Eqv.refl w), pair0_add_left]

theorem omegaHaarWeightedPair_smul_left {q : TreeN} (a : QStar) (u v : FinPot q) :
    omegaHaarWeightedPair (u.smul a) v = a * omegaHaarWeightedPair u v := by
  unfold omegaHaarWeightedPair
  have h : FinPot.Eqv (omegaHaarWeightPot (u.smul a)) ((omegaHaarWeightPot u).smul a) := by
    intro x
    change omegaSectorCylinderWeight q (Word.depth x) * (a * u.fn x) = a * (omegaSectorCylinderWeight q (Word.depth x) * u.fn x)
    exact mul_left_comm _ _ _
  rw [pair0_congr h (FinPot.Eqv.refl v), pair0_smul_left]

theorem omegaHaarWeightedPair_neg_left {q : TreeN} (u v : FinPot q) :
    omegaHaarWeightedPair u.neg v = -omegaHaarWeightedPair u v := by
  unfold omegaHaarWeightedPair
  have h : FinPot.Eqv (omegaHaarWeightPot u.neg) (omegaHaarWeightPot u).neg := by
    intro x
    change omegaSectorCylinderWeight q (Word.depth x) * -u.fn x = -(omegaSectorCylinderWeight q (Word.depth x) * u.fn x)
    exact mul_neg _ _
  rw [pair0_congr h (FinPot.Eqv.refl v), pair0_neg_left]

theorem omegaHaarWeightedPair_congr {q : TreeN} {u u' v v' : FinPot q}
    (hu : FinPot.Eqv u u') (hv : FinPot.Eqv v v') :
    omegaHaarWeightedPair u v = omegaHaarWeightedPair u' v' := by
  unfold omegaHaarWeightedPair
  apply pair0_congr _ hv
  intro x
  change omegaSectorCylinderWeight q (Word.depth x) * u.fn x = omegaSectorCylinderWeight q (Word.depth x) * u'.fn x
  rw [hu x]

theorem omegaHaarWeightedPair_nonneg {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (u : FinPot q) :
    𝟘 ≤ omegaHaarWeightedPair u u := by
  rw [omegaHaarWeightedPair_on u u u.vanishFrom]
  apply sumL_nonneg
  intro w _
  rw [mul_assoc]
  exact mul_nonneg (omegaSectorCylinderWeight_nonneg q hq (Word.depth w)) (mul_self_nonneg _)

def omegaHaarWeightedForm (q : TreeN) (hq : (𝟘 : QStar) < natCast q) : PosForm q where
  form := omegaHaarWeightedPair
  comm := omegaHaarWeightedPair_comm
  add_left := omegaHaarWeightedPair_add_left
  smul_left := omegaHaarWeightedPair_smul_left
  neg_left := omegaHaarWeightedPair_neg_left
  nonneg := omegaHaarWeightedPair_nonneg hq
  congr := fun hu hv => omegaHaarWeightedPair_congr hu hv

theorem omegaHaarWeightedForm_definite (q : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    (omegaHaarWeightedForm q hq).Definite := by
  intro u h x
  change omegaHaarWeightedPair u u = 𝟘 at h
  rw [omegaHaarWeightedPair_on u u u.vanishFrom] at h
  by_cases hx : TreeN.PathLE (Word.depth x) u.dep
  · have hm : InL x (Tfull q u.dep).verts := (Tfull_mem u.dep x).mpr hx
    have hn : ∀ w, InL w (Tfull q u.dep).verts → 𝟘 ≤ (omegaSectorCylinderWeight q (Word.depth w) * u.fn w) * u.fn w := by
      intro w _
      rw [mul_assoc]
      exact mul_nonneg (omegaSectorCylinderWeight_nonneg q hq _) (mul_self_nonneg _)
    have hs := sumL_eq_zero_nonneg hn h x hm
    rw [mul_assoc] at hs
    have he := congrArg (fun y : QStar => inv (omegaSectorCylinderWeight q (Word.depth x)) * y) hs
    rw [← mul_assoc, LocalStar.inv_mul_self (ne_zero_of_pos (omegaSectorCylinderWeight_pos q hq _)), one_mul, mul_zero] at he
    exact eq_zero_of_mul_self_eq_zero he
  · cases TreeN.le_or_lt (Word.depth x) u.dep with
    | inl hle => exact (hx hle).elim
    | inr hlt => exact u.vanishFrom x (TreeN.succ_le_of_lt hlt)

theorem omegaHaarWeightedPair_zero_of_product {q : TreeN} (u v : FinPot q)
    (h : ∀ w, u.fn w * v.fn w = 𝟘) : omegaHaarWeightedPair u v = 𝟘 := by
  rw [omegaHaarWeightedPair_on u v u.vanishFrom]
  apply sumL_eq_zero
  intro w _
  rw [mul_assoc, h w, mul_zero]

end Rootless
end LocalStar
