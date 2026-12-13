import Rootless_Global.G559HaarCommutatorSkew
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "zV" => omegaHaarCompletion_zero
local notation "threeN" => TreeN.succ (TreeN.succ TreeN.one)
local notation "fourN" => TreeN.succ threeN
local notation "sevenN" => TreeN.succ (TreeN.succ (TreeN.succ fourN))
local notation "q3" => (natCast threeN : QStar)
local notation "q4i" => (inv (natCast fourN) : QStar)
local notation "q7" => (natCast sevenN : QStar)
local notation "threeR" => TreeR.ofQ q3
local notation "quarterR" => TreeR.ofQ q4i
local notation "sevenR" => TreeR.ofQ q7
local notation "c" => TreeR.ofQ ((natCast fourN : QStar) * inv (natCast (TreeN.succ fourN)))
local notation "d" => TreeR.ofQ (q3 * inv (natCast (TreeN.succ fourN)))

def p3prMatching (g : Node) (i quiet : H g) : H g :=
  sc g quarterR (ad g (sc g threeR i) quiet)

set_option maxRecDepth 3000 in
theorem p3pr_match_coeff : quarterR * (threeR * c) = d := by
  rw [← TreeR.ofQ_mul, ← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  exact of_decide_eq_true (inst := LocalStar.decEqK _ _) rfl

set_option maxRecDepth 3000 in
theorem p3pr_match_energy_coeff : quarterR * (quarterR * (threeR * threeR + sevenR)) = 𝟙 := by
  rw [← TreeR.ofQ_mul, ← TreeR.ofQ_add, ← TreeR.ofQ_mul, ← TreeR.ofQ_mul, ← TreeR.ofQ_one]
  apply congrArg TreeR.ofQ
  exact of_decide_eq_true (inst := LocalStar.decEqK _ _) rfl

theorem p3pr_pair_add_orth (g : Node) (u v : H g) (h : ip g u v = 𝟘) :
    ip g (ad g u v) (ad g u v) = ip g u u + ip g v v := by
  rw [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right, h, omegaHaarCompletion_pair_comm g v u,
    h, add_zero, zero_add]

theorem p3pr_match_energy (g : Node) (i quiet : H g)
    (hi : ip g i i = 𝟙) (hq : ip g quiet quiet = sevenR)
    (hiQ : ip g i quiet = 𝟘) :
    ip g (p3prMatching g i quiet) (p3prMatching g i quiet) = 𝟙 := by
  have hh : ip g (sc g threeR i) quiet = 𝟘 := by
    rw [omegaHaarCompletion_pair_scale_left, hiQ, mul_zero]
  unfold p3prMatching
  rw [omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
    p3pr_pair_add_orth g _ _ hh, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right, hi, mul_one, hq, p3pr_match_energy_coeff]

theorem p3pr_match_dark (g : Node) (x i quiet : H g)
    (hxi : ip g x i = 𝟘) (hxq : ip g x quiet = 𝟘) :
    ip g x (p3prMatching g i quiet) = 𝟘 := by
  unfold p3prMatching
  rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right, hxi, hxq, mul_zero, zero_add, mul_zero]

theorem p3pr_match_read (g : Node) (R : H g → H g) (x i quiet r : H g)
    (hAdd : ∀ a b, R (ad g a b) = ad g (R a) (R b))
    (hScale : ∀ a b, R (sc g a b) = sc g a (R b))
    (hx : R x = sc g d r) (hi : R i = sc g c r) (hq : R quiet = zV g) :
    R (p3prMatching g i quiet) = R x := by
  unfold p3prMatching
  rw [hScale, hAdd, hScale, hq, omegaHaarCompletion_add_zero, hi, hx,
    omegaHaarCompletion_scale_mul, omegaHaarCompletion_scale_mul, mul_assoc, p3pr_match_coeff]

theorem p3pr_match_read_dark (g : Node) (R : H g → H g) (i quiet : H g)
    (hAdd : ∀ a b, R (ad g a b) = ad g (R a) (R b))
    (hScale : ∀ a b, R (sc g a b) = sc g a (R b))
    (hi : R i = zV g) (hq : R quiet = zV g) :
    R (p3prMatching g i quiet) = zV g := by
  unfold p3prMatching
  rw [hScale, hAdd, hScale, hi, hq, omegaHaarCompletion_scale_zeroVector,
    omegaHaarCompletion_add_zero, omegaHaarCompletion_scale_zeroVector]


local notation "twoR" => TreeR.ofQ (natCast (TreeN.succ TreeN.one) : QStar)

def p3prQuiet (g : Node) (u v w y : H g) : H g :=
  ad g (ad g (sc g twoR u) v) (ad g w y)

set_option maxRecDepth 3000 in
theorem p3pr_quiet_energy_coeff : (twoR * twoR + 𝟙) + (𝟙 + 𝟙) = sevenR := by
  rw [← TreeR.ofQ_mul, ← TreeR.ofQ_one, ← TreeR.ofQ_add, ← TreeR.ofQ_add,
    ← TreeR.ofQ_add]
  apply congrArg TreeR.ofQ
  exact of_decide_eq_true (inst := LocalStar.decEqK _ _) rfl

theorem p3pr_quiet_energy (g : Node) (u v w y : H g)
    (hu : ip g u u = 𝟙) (hv : ip g v v = 𝟙) (hw : ip g w w = 𝟙) (hy : ip g y y = 𝟙)
    (huv : ip g u v = 𝟘) (huw : ip g u w = 𝟘) (huy : ip g u y = 𝟘)
    (hvw : ip g v w = 𝟘) (hvy : ip g v y = 𝟘) (hwy : ip g w y = 𝟘) :
    ip g (p3prQuiet g u v w y) (p3prQuiet g u v w y) = sevenR := by
  have ha : ip g (sc g twoR u) v = 𝟘 := by
    rw [omegaHaarCompletion_pair_scale_left, huv, mul_zero]
  have hb : ip g (ad g (sc g twoR u) v) (ad g w y) = 𝟘 := by
    rw [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left, huw, huy, hvw, hvy, mul_zero, zero_add, zero_add]
  unfold p3prQuiet
  rw [p3pr_pair_add_orth g _ _ hb, p3pr_pair_add_orth g _ _ ha,
    p3pr_pair_add_orth g _ _ hwy, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right, hu, hv, hw, hy, mul_one, p3pr_quiet_energy_coeff]

theorem p3pr_quiet_orth (g : Node) (x u v w y : H g)
    (hu : ip g x u = 𝟘) (hv : ip g x v = 𝟘) (hw : ip g x w = 𝟘) (hy : ip g x y = 𝟘) :
    ip g x (p3prQuiet g u v w y) = 𝟘 := by
  unfold p3prQuiet
  rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    hu, hv, hw, hy, mul_zero, zero_add, zero_add]

theorem p3pr_quiet_read (g : Node) (R : H g → H g) (u v w y : H g)
    (hAdd : ∀ a b, R (ad g a b) = ad g (R a) (R b))
    (hScale : ∀ a b, R (sc g a b) = sc g a (R b))
    (hu : R u = zV g) (hv : R v = zV g) (hw : R w = zV g) (hy : R y = zV g) :
    R (p3prQuiet g u v w y) = zV g := by
  unfold p3prQuiet
  rw [hAdd, hAdd, hAdd, hScale, hu, hv, hw, hy, omegaHaarCompletion_scale_zeroVector,
    omegaHaarCompletion_zero_add, omegaHaarCompletion_zero_add]


local notation "subV" => omegaHaarCompletion_difference

theorem p3pr_tag_overlap (g : Node) (x r s : H g) (a b : TreeR QStar)
    (hab : b*a ≠ 𝟘) (hx : ip g x x = 𝟙)
    (hr : ip g r x = 𝟘) (hs : ip g x s = 𝟘)
    (hPair : ip g (ad g (sc g a x) (sc g b r)) (ad g (sc g (-b) x) (sc g a s)) = 𝟘) :
    ip g r s = 𝟙 := by
  rw [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, hx, hr, hs, mul_one] at hPair
  simp only [mul_zero, add_zero, zero_add, mul_neg] at hPair
  rw [mul_comm a b, ← mul_assoc] at hPair
  have he : b*a*ip g r s = b*a := by
    exact (CRing.eq_of_add_neg_eq_zero
      ((CSR.add_comm _ _).trans hPair))
  apply TreeR.mul_left_cancel_of_ne hab
  rw [mul_one]
  exact he

theorem p3pr_unit_tag_equal (g : Node) (r s : H g)
    (hr : ip g r r = 𝟙) (hs : ip g s s = 𝟙) (h : ip g r s = 𝟙) :
    r = s := by
  have he : ip g (subV g r s) (subV g r s) = 𝟘 := by
    rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_comm g s r,
      hr, hs, h, add_neg_cancel]
  exact (omegaHaarCompletion_difference_zero_iff g _ _).1
    ((omegaHaarCompletion_pair_definite g _).1 he)

theorem p3pr_reversible_tag_lock (g : Node) (x r s : H g) (a b : TreeR QStar)
    (hab : b*a ≠ 𝟘) (hx : ip g x x = 𝟙)
    (hr : ip g r x = 𝟘) (hs : ip g x s = 𝟘)
    (hrr : ip g r r = 𝟙) (hss : ip g s s = 𝟙)
    (hPair : ip g (ad g (sc g a x) (sc g b r)) (ad g (sc g (-b) x) (sc g a s)) = 𝟘) :
    r = s :=
  p3pr_unit_tag_equal g r s hrr hss (p3pr_tag_overlap g x r s a b hab hx hr hs hPair)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3pr_match_coeff
#print axioms LocalStar.Rootless.p3pr_match_energy_coeff
#print axioms LocalStar.Rootless.p3pr_pair_add_orth
#print axioms LocalStar.Rootless.p3pr_match_energy
#print axioms LocalStar.Rootless.p3pr_match_dark
#print axioms LocalStar.Rootless.p3pr_match_read
#print axioms LocalStar.Rootless.p3pr_match_read_dark

#print axioms LocalStar.Rootless.p3pr_quiet_energy_coeff
#print axioms LocalStar.Rootless.p3pr_quiet_energy
#print axioms LocalStar.Rootless.p3pr_quiet_orth
#print axioms LocalStar.Rootless.p3pr_quiet_read

#print axioms LocalStar.Rootless.p3pr_tag_overlap
#print axioms LocalStar.Rootless.p3pr_unit_tag_equal
#print axioms LocalStar.Rootless.p3pr_reversible_tag_lock
