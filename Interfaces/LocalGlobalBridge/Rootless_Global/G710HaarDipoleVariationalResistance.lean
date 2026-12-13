import Rootless_Global.G700HaarPointCapacity

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy PolyId

def r185DipoleFunctional (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) (f : FinPot q) : QStar :=
  r184PointFunctional q n hq a f + -r184PointFunctional q n hq b f

def r185DipoleScaledGreen (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) : FinPot q :=
  (r184PointGreen q n hq a).add (r184PointGreen q n hq b).neg

theorem r185PointFunctional_add (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) (f g : FinPot q) :
    r184PointFunctional q n hq a (f.add g) = r184PointFunctional q n hq a f + r184PointFunctional q n hq a g := by
  unfold r184PointFunctional
  rw [omegaHaarWeightedPair_comm _ (f.add g),omegaHaarWeightedPair_add_left,
    omegaHaarWeightedPair_comm f _,omegaHaarWeightedPair_comm g _]

theorem r185PointFunctional_neg (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a : Word (Child q)) (f : FinPot q) :
    r184PointFunctional q n hq a f.neg = -r184PointFunctional q n hq a f := by
  unfold r184PointFunctional
  rw [omegaHaarWeightedPair_comm _ f.neg,omegaHaarWeightedPair_neg_left,omegaHaarWeightedPair_comm f _]

theorem r185PointFunctional_cross (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) :
    r184PointFunctional q n hq a (r184PointGreen q n hq b) = r182GreenDensity q hq n b a := by
  unfold r184PointFunctional r184PointGreen
  rw [r184MeanFreePair _ _ (r184Green_nil _),omegaHaarWeightedPair_comm] <;> rfl

theorem r185DipoleScaledGreen_riesz (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) (f : FinPot q) :
    omegaHaarFiniteEnergyPair (r185DipoleScaledGreen q n hq a b) f = (natCast q + -𝟙) * r185DipoleFunctional q n hq a b f := by
  unfold r185DipoleScaledGreen r185DipoleFunctional
  rw [omegaHaarFiniteEnergyPair_add_left,omegaHaarFiniteEnergyPair_neg_left,
    r184PointGreen_riesz,r184PointGreen_riesz,left_distrib,mul_neg]

theorem r185Dipole_reorder_cert :
    polyCheck ((PE.var TreeN.zero + -PE.var TreeN.one) + -(PE.var (TreeN.succ TreeN.one) + -PE.var (TreeN.succ (TreeN.succ TreeN.one))))
      ((PE.var TreeN.zero + PE.var (TreeN.succ (TreeN.succ TreeN.one))) + -(PE.var (TreeN.succ TreeN.one) + PE.var TreeN.one)) = true := by decide +kernel

theorem r185DipoleScaledGreen_eval (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) :
    r185DipoleFunctional q n hq a b (r185DipoleScaledGreen q n hq a b) = r182ScaledResistance q n hq a b := by
  unfold r185DipoleFunctional r185DipoleScaledGreen r182ScaledResistance
  rw [r185PointFunctional_add,r185PointFunctional_add,r185PointFunctional_neg,r185PointFunctional_neg,
    r185PointFunctional_cross,r185PointFunctional_cross,r185PointFunctional_cross,r185PointFunctional_cross]
  exact polyCheck_sound (lookup [r182GreenDensity q hq n a a,r182GreenDensity q hq n b a,
    r182GreenDensity q hq n a b,r182GreenDensity q hq n b b]) r185Dipole_reorder_cert

def r185DipoleGreen (b n : TreeN) (a c : Word (Child (TreeN.succ b))) : FinPot (TreeN.succ b) :=
  (r185DipoleScaledGreen (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b)) a c).smul (inv (natCast b))

theorem r185DipoleGreen_riesz (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) (a c : Word (Child (TreeN.succ b))) (f : FinPot (TreeN.succ b)) :
    omegaHaarFiniteEnergyPair (r185DipoleGreen b n a c) f = r185DipoleFunctional (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b)) a c f := by
  unfold r185DipoleGreen
  rw [omegaHaarFiniteEnergyPair_smul_left,r185DipoleScaledGreen_riesz,r181Arity_difference,
    ← mul_assoc,TField.inv_mul_cancel' (ne_zero_of_pos (natCast_pos hb)),one_mul]

theorem r185DipoleGreen_eval (b n : TreeN) (a c : Word (Child (TreeN.succ b))) :
    r185DipoleFunctional (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b)) a c (r185DipoleGreen b n a c) = r182Resistance b n a c := by
  unfold r185DipoleGreen r185DipoleFunctional r182Resistance
  rw [r184PointFunctional_scale,r184PointFunctional_scale,← mul_neg,← left_distrib]
  exact congrArg (fun x : QStar => inv (natCast b)*x) (r185DipoleScaledGreen_eval _ _ _ a c)

theorem r185DipoleGreen_energy (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) (a c : Word (Child (TreeN.succ b))) :
    omegaHaarFiniteEnergyPair (r185DipoleGreen b n a c) (r185DipoleGreen b n a c) = r182Resistance b n a c := by
  rw [r185DipoleGreen_riesz b n hb,r185DipoleGreen_eval]

theorem r185Dipole_variational_cert :
    polyCheck ((PE.var TreeN.zero + -PE.var TreeN.one) + (-PE.var TreeN.one + PE.var (TreeN.succ TreeN.one)))
      (PE.var (TreeN.succ TreeN.one) + -(PE.var TreeN.one + PE.var TreeN.one + -PE.var TreeN.zero)) = true := by decide +kernel

theorem r185Dipole_variational (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) (a c : Word (Child (TreeN.succ b)))
    (f : FinPot (TreeN.succ b)) :
    (r185DipoleFunctional (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b)) a c f) +
      (r185DipoleFunctional (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b)) a c f) +
      -omegaHaarFiniteEnergyPair f f ≤ r182Resistance b n a c := by
  let g := r185DipoleGreen b n a c
  let F := r185DipoleFunctional (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b)) a c f
  have h := omegaHaarFiniteEnergyPair_nonneg (natCast_pos (TreeN.zero_lt_succ b))
    (by rw [r181Arity_difference]; exact le_of_lt (natCast_pos hb)) (f.add g.neg)
  have he : omegaHaarFiniteEnergyPair g f = F := r185DipoleGreen_riesz b n hb a c f
  have hg : omegaHaarFiniteEnergyPair g g = r182Resistance b n a c := r185DipoleGreen_energy b n hb a c
  rw [omegaHaarFiniteEnergyPair_add_left f g.neg (f.add g.neg),omegaHaarFiniteEnergyPair_add_right f f g.neg,
    omegaHaarFiniteEnergyPair_neg_left g (f.add g.neg),omegaHaarFiniteEnergyPair_add_right g f g.neg,
    omegaHaarFiniteEnergyPair_comm f g.neg,omegaHaarFiniteEnergyPair_neg_left g f,
    omegaHaarFiniteEnergyPair_comm g g.neg,omegaHaarFiniteEnergyPair_neg_left g g,he,hg,neg_add,neg_neg] at h
  have hr : (omegaHaarFiniteEnergyPair f f + -F) + (-F + r182Resistance b n a c) =
      r182Resistance b n a c + -(F+F + -omegaHaarFiniteEnergyPair f f) :=
    polyCheck_sound (lookup [omegaHaarFiniteEnergyPair f f,F,r182Resistance b n a c]) r185Dipole_variational_cert
  rw [hr] at h
  exact le_of_sub_nonneg h

theorem r185Dipole_variational_attained (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (a c : Word (Child (TreeN.succ b))) :
    r185DipoleFunctional (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b)) a c (r185DipoleGreen b n a c) +
      r185DipoleFunctional (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b)) a c (r185DipoleGreen b n a c) +
      -omegaHaarFiniteEnergyPair (r185DipoleGreen b n a c) (r185DipoleGreen b n a c) = r182Resistance b n a c := by
  rw [r185DipoleGreen_eval,r185DipoleGreen_energy b n hb,add_assoc,add_neg_cancel,add_zero]

end Rootless
end LocalStar
