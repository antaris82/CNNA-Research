import Phase3_0149.ComplementMixedEdge
import Phase3_0108.TernaryProfiles

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless




local notation "N" => OmegaNode TreeN.zero
local notation "ip" => omegaHaarCompletion_pair
local notation "two" => omegaRealTwo

def p3meSeven : QStar :=
  natCast (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))

theorem p3me_rational_seven_sixteenths :
    let a : QStar := 𝟙+𝟙
    let t := a*(a*a)
    (a*a)*(inv t + -(inv t*inv t)) = p3meSeven*inv ((a*a)*(a*a)) := by
  let a : QStar := 𝟙+𝟙
  let t := a*(a*a)
  let d := (a*a)*(a*a)
  have ha : (𝟘 : QStar) < a := by
    have hh := TOField.add_lt_add_left (𝟙 : QStar) (TOField.zero_lt_one (K := QStar))
    rw [add_zero] at hh
    exact TOField.lt_trans TOField.zero_lt_one hh
  have ht := TOField.mul_pos ha (TOField.mul_pos ha ha)
  have hd := TOField.mul_pos (TOField.mul_pos ha ha) (TOField.mul_pos ha ha)
  have ht0 : t ≠ 𝟘 := (TOField.ne_of_lt ht).symm
  have hd0 : d ≠ 𝟘 := (TOField.ne_of_lt hd).symm
  have htt : t*t ≠ 𝟘 := (TOField.ne_of_lt (TOField.mul_pos ht ht)).symm
  have h1 : (t*t)*inv t = t := by rw [mul_assoc,mul_inv_cancel' ht0,mul_one]
  have h2 : (t*t)*(inv t*inv t) = 𝟙 := by
    rw [mul_mul_mul_comm,mul_inv_cancel' ht0,one_mul]
  have he : t*t = (a*a)*d := mul_mul_mul_comm a (a*a) a (a*a)
  have h3 : (t*t)*inv d = a*a := by rw [he,mul_assoc,mul_inv_cancel' hd0,mul_one]
  have h7 : t + -𝟙 = p3meSeven := by
    exact of_decide_eq_true (inst := decEqK _ _) rfl
  change (a*a)*(inv t + -(inv t*inv t)) = p3meSeven*inv d
  have hL : (t*t)*((a*a)*(inv t + -(inv t*inv t))) = (a*a)*p3meSeven := by
    rw [← mul_assoc (t*t),mul_comm (t*t) (a*a),mul_assoc (a*a),
      left_distrib (t*t),mul_neg,h1,h2,h7]
  have hR : (t*t)*(p3meSeven*inv d) = (a*a)*p3meSeven := by
    rw [← mul_assoc (t*t),mul_comm (t*t) p3meSeven,mul_assoc p3meSeven,h3,mul_comm p3meSeven]
  exact (LocalStar.eq_inv_mul_of_mul_eq htt hL).trans (LocalStar.eq_inv_mul_of_mul_eq htt hR).symm

theorem p3me_binary_ternary_escape_energy (u : N) (c : Child (r248Arity TreeN.zero)) :
    ip u (p3meEscaped u TreeN.zero TreeN.one c) (p3meEscaped u TreeN.zero TreeN.one c) =
      TreeR.ofQ (p3meSeven * inv ((𝟙+𝟙)*(𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)) : QStar)) := by
  rw [p3me_word_escape_energy u TreeN.zero TreeN.one (TreeN.zero_le _) c]
  have ht : two = TreeR.ofQ (𝟙+𝟙 : QStar) := by
    unfold omegaRealTwo
    rw [TreeR.ofQ_add,TreeR.ofQ_one]
  rw [ht,p3df_ternCEnergy,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_neg,
    ← TreeR.ofQ_add,← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  exact p3me_rational_seven_sixteenths

theorem p3me_binary_ternary_order_energy (u : N) (c : Child (r248Arity TreeN.zero)) :
    ip u (p3meOrderDifference u TreeN.zero TreeN.one c) (p3meOrderDifference u TreeN.zero TreeN.one c) =
      TreeR.ofQ (p3meSeven * inv ((𝟙+𝟙)*(𝟙+𝟙)) : QStar) := by
  rw [p3me_order_difference_energy,p3me_binary_ternary_escape_energy]
  have ht : two = TreeR.ofQ (𝟙+𝟙 : QStar) := by
    unfold omegaRealTwo
    rw [TreeR.ofQ_add,TreeR.ofQ_one]
  rw [ht,← TreeR.ofQ_mul,← TreeR.ofQ_mul]
  apply congrArg TreeR.ofQ
  let a : QStar := 𝟙+𝟙
  let d := a*a
  have ha : (𝟘 : QStar) < a := by
    have hh := TOField.add_lt_add_left (𝟙 : QStar) (TOField.zero_lt_one (K := QStar))
    rw [add_zero] at hh
    exact TOField.lt_trans TOField.zero_lt_one hh
  have hd0 : d ≠ 𝟘 := (TOField.ne_of_lt (TOField.mul_pos ha ha)).symm
  have hdd0 : d*d ≠ 𝟘 := (TOField.ne_of_lt (TOField.mul_pos (TOField.mul_pos ha ha) (TOField.mul_pos ha ha))).symm
  have h1 : (d*d)*(d*(p3meSeven*inv (d*d))) = d*p3meSeven := by
    rw [← mul_assoc (d*d) d,mul_comm (d*d) d,mul_assoc d,
      ← mul_assoc (d*d),mul_comm (d*d) p3meSeven,mul_assoc p3meSeven,mul_inv_cancel' hdd0,mul_one]
  have h2 : (d*d)*(p3meSeven*inv d) = d*p3meSeven := by
    rw [← mul_assoc (d*d),mul_comm (d*d) p3meSeven,mul_assoc p3meSeven,
      mul_assoc d d,mul_inv_cancel' hd0,mul_one,mul_comm p3meSeven]
  exact (LocalStar.eq_inv_mul_of_mul_eq hdd0 h1).trans (LocalStar.eq_inv_mul_of_mul_eq hdd0 h2).symm

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3me_rational_seven_sixteenths
#print axioms LocalStar.Rootless.p3me_binary_ternary_escape_energy
#print axioms LocalStar.Rootless.p3me_binary_ternary_order_energy
