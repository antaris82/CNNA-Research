import Rootless_Global.G695HaarScaledGreenDensity
import Rootless_Global.G687HaarBoundaryUltrametric

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy PolyId

theorem r182GreenWeight_same (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    omegaSectorCylinderWeight q n * omegaWordLevelCount q n = 𝟙 :=
  TField.inv_mul_cancel' (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq))

theorem r182GreenWeight_next (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    omegaSectorCylinderWeight q n * omegaWordLevelCount q (TreeN.succ n) = natCast q := by
  change omegaSectorCylinderWeight q n * (natCast q * omegaWordLevelCount q n) = _
  rw [mul_left_comm _ (natCast q : QStar),r182GreenWeight_same q n hq,mul_one]

theorem r182GreenDiag_step_cert :
    polyCheck ((PE.var TreeN.zero + -PE.one)*PE.var TreeN.one + (PE.var TreeN.zero + -PE.one))
      ((PE.var TreeN.zero + -PE.one)*(PE.one + PE.var TreeN.one)) = true := by decide +kernel

theorem r182GreenDensity_diag (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a : Word (Child q)) (ha : Word.depth a = n) :
    r182GreenDensity q hq n a a = (natCast q + -𝟙)*natCast n := by
  induction n generalizing a with
  | nil =>
    show r182GreenDensity q hq TreeN.zero a a = (natCast q + -𝟙)*natCast TreeN.zero
    rw [r182GreenDensity_base]; exact (mul_zero _).symm
  | cons t n ih =>
    cases t
    cases a with
    | nil => cases ha
    | cons c a =>
      have hn : Word.depth a = n := TreeN.succ_injective ha
      change r182GreenDensity q hq (TreeN.succ n) (c::a) (c::a) = (natCast q + -𝟙)*(𝟙+natCast n)
      rw [r182GreenDensity_step q n hq c c a a hn,ih a hn,ite_eq_left (show c::a = c::a from rfl),
        ite_eq_left (show a = a from rfl),left_distrib,mul_neg,r182GreenWeight_next q n hq,r182GreenWeight_same q n hq]
      exact polyCheck_sound (lookup [natCast q,natCast n]) r182GreenDiag_step_cert

theorem r182GreenDensity_off (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : Word (Child q)) (ha : Word.depth a = n) (hb : Word.depth b = n) (hne : a ≠ b) :
    r182GreenDensity q hq n a b = (natCast q + -𝟙)*natCast (r165CommonPrefixDepth a b) + -𝟙 := by
  induction n generalizing a b with
  | nil =>
    cases a with
    | cons c a => exact False.elim (TreeN.succ_ne_zero _ ha)
    | nil =>
      cases b with
      | cons d b => exact False.elim (TreeN.succ_ne_zero _ hb)
      | nil => exact False.elim (hne rfl)
  | cons t n ih =>
    cases t
    cases a with
    | nil => cases ha
    | cons c a =>
      cases b with
      | nil => cases hb
      | cons d b =>
        have han : Word.depth a = n := TreeN.succ_injective ha
        have hbn : Word.depth b = n := TreeN.succ_injective hb
        change r182GreenDensity q hq (TreeN.succ n) (c::a) (d::b) = _
        rw [r182GreenDensity_step q n hq c d a b han,ite_eq_right hne,r165CommonPrefixDepth_step c d a b hne]
        by_cases he : a = b
        · subst b
          rw [ite_eq_left (show a = a from rfl),zero_add,r182GreenDensity_diag q n hq a han,
            r165CommonPrefixDepth_self a,han,mul_neg,r182GreenWeight_same q n hq]
        · rw [ite_eq_right he,neg_zero,add_zero,mul_zero,add_zero,ih a b han hbn he]

def r182ScaledResistance (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (a b : Word (Child q)) : QStar :=
  (r182GreenDensity q hq n a a + r182GreenDensity q hq n b b) +
    -(r182GreenDensity q hq n a b + r182GreenDensity q hq n b a)

theorem r182ScaledResistance_cert :
    polyCheck (((PE.var TreeN.zero + -PE.one)*PE.var TreeN.one + (PE.var TreeN.zero + -PE.one)*PE.var TreeN.one) +
      -(((PE.var TreeN.zero + -PE.one)*PE.var (TreeN.succ TreeN.one) + -PE.one) +
        ((PE.var TreeN.zero + -PE.one)*PE.var (TreeN.succ TreeN.one) + -PE.one)))
      ((PE.one+PE.one)*((PE.var TreeN.zero + -PE.one)*(PE.var TreeN.one + -PE.var (TreeN.succ TreeN.one)) + PE.one)) = true := by decide +kernel

theorem r182ScaledResistance_closed (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : Word (Child q)) (ha : Word.depth a = n) (hb : Word.depth b = n) (hne : a ≠ b) :
    r182ScaledResistance q n hq a b = (𝟙+𝟙)*((natCast q + -𝟙)*(natCast n + -natCast (r165CommonPrefixDepth a b)) + 𝟙) := by
  unfold r182ScaledResistance
  rw [r182GreenDensity_diag q n hq a ha,r182GreenDensity_diag q n hq b hb,
    r182GreenDensity_off q n hq a b ha hb hne,r182GreenDensity_off q n hq b a hb ha (fun e => hne e.symm),r181Prefix_symm b a]
  exact polyCheck_sound (lookup [natCast q,natCast n,natCast (r165CommonPrefixDepth a b)]) r182ScaledResistance_cert

def r182Resistance (b n : TreeN) (a c : Word (Child (TreeN.succ b))) : QStar :=
  inv (natCast b) * r182ScaledResistance (TreeN.succ b) n (natCast_pos (TreeN.zero_lt_succ b)) a c

theorem r182Resistance_scaled (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (a c : Word (Child (TreeN.succ b))) (ha : Word.depth a = n) (hc : Word.depth c = n) (hne : a ≠ c) :
    natCast b * r182Resistance b n a c = (𝟙+𝟙)*(natCast b*(natCast n + -natCast (r165CommonPrefixDepth a c)) + 𝟙) := by
  unfold r182Resistance
  rw [← mul_assoc,TField.mul_inv_cancel' (ne_zero_of_pos (natCast_pos hb)),one_mul,
    r182ScaledResistance_closed _ _ _ a c ha hc hne,r181Arity_difference]

theorem r182Resistance_step_cert :
    polyCheck ((PE.one+PE.one)*(PE.var TreeN.zero*((PE.one+PE.var TreeN.one) + -PE.var (TreeN.succ TreeN.one)) + PE.one))
      ((PE.one+PE.one)*(PE.var TreeN.zero*(PE.var TreeN.one + -PE.var (TreeN.succ TreeN.one)) + PE.one) + PE.var TreeN.zero*(PE.one+PE.one)) = true := by decide +kernel

theorem r182Resistance_refine (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    (a c : Word (Child (TreeN.succ b))) (x y : Child (TreeN.succ b))
    (ha : Word.depth a = n) (hc : Word.depth c = n) (hne : a ≠ c) :
    r182Resistance b (TreeN.succ n) (x::a) (y::c) = r182Resistance b n a c + (𝟙+𝟙) := by
  have hn : x::a ≠ y::c := fun e => hne (List.cons.inj e).2
  apply TField.mul_left_cancel' (ne_zero_of_pos (natCast_pos hb))
  rw [r182Resistance_scaled b (TreeN.succ n) hb (x::a) (y::c) (congrArg TreeN.succ ha) (congrArg TreeN.succ hc) hn,
    r165CommonPrefixDepth_step x y a c hn,left_distrib (natCast b) (r182Resistance b n a c) (𝟙+𝟙),
    r182Resistance_scaled b n hb a c ha hc hne]
  change (𝟙+𝟙)*(natCast b*((𝟙+natCast n) + -natCast (r165CommonPrefixDepth a c)) + 𝟙) = _
  exact polyCheck_sound (lookup [natCast b,natCast n,natCast (r165CommonPrefixDepth a c)]) r182Resistance_step_cert

end Rootless
end LocalStar
