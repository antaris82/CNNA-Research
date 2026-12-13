import Phase3_0038.CylinderLimit
import Phase3_0036.OrbitWeights

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

private theorem p3am_twoQ_pos : (𝟘 : QStar) < (𝟙+𝟙) := by
  have h := TOField.add_lt_add_right (𝟙 : QStar) TOField.zero_lt_one
  rw [zero_add] at h
  exact TOField.lt_trans TOField.zero_lt_one h

private theorem p3am_double_eps (k : TreeN) : ((𝟙 : QStar)+𝟙)*eps (TreeN.succ k) = eps k := by
  rw [right_distrib,one_mul,eps_succ_add]

private theorem p3am_mul_lt {a b c : QStar} (hc : 𝟘 < c) (hab : a < b) : c*a < c*b := by
  apply TOField.lt_of_le_of_ne (TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hc) (TOField.le_of_lt hab))
  intro he
  exact TOField.ne_of_lt hab (TField.mul_left_cancel' (LocalStar.ne_zero_of_pos hc) he)

def p3amOrbitScaleQ (b k n : TreeN) : QStar :=
  ((𝟙+𝟙)*(𝟙+𝟙))*p3cTailQ b k (b+p3gTwice n)

theorem p3am_orbit_scale_pos (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (n : TreeN) :
    𝟘 < p3amOrbitScaleQ b (Word.depth (x::ρ)) n := by
  unfold p3amOrbitScaleQ p3cTailQ
  exact TOField.mul_pos (TOField.mul_pos p3am_twoQ_pos p3am_twoQ_pos)
    (TOField.mul_pos (TOField.mul_pos (p3b_arity_coefficient_pos b x ρ) (r249C_norm_pos b x ρ))
      (TOField.inv_pos (TOField.natCast_pos (TreeN.zero_lt_succ _))))

theorem p3am_orbit_scale_decreases (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (i j : TreeN)
    (h : TreeN.PathLT i j) : p3amOrbitScaleQ b (Word.depth (x::ρ)) j < p3amOrbitScaleQ b (Word.depth (x::ρ)) i := by
  unfold p3amOrbitScaleQ p3cTailQ
  apply p3am_mul_lt (TOField.mul_pos p3am_twoQ_pos p3am_twoQ_pos)
  apply p3am_mul_lt (TOField.mul_pos (p3b_arity_coefficient_pos b x ρ) (r249C_norm_pos b x ρ))
  exact TOField.inv_lt_inv (TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ _))
    (TOField.natCast_lt (TreeN.PathLT.succ_lt _ _ (TreeN.add_lt_add_left b ((p3y_twice_lt_iff i j).2 h))))

def p3amOrbitModulus (b k t : TreeN) : TreeN := p3bArityModulus b k (TreeN.succ (TreeN.succ t))

theorem p3am_orbit_scale_small (b k t n : TreeN) (h : TreeN.PathLE (p3amOrbitModulus b k t) n) :
    p3amOrbitScaleQ b k n ≤ eps t := by
  have hm : TreeN.PathLE (p3amOrbitModulus b k t) (b+p3gTwice n) := by
    apply TreeN.le_trans h
    apply TreeN.le_trans (p3g_le_twice n)
    rw [TreeN.add_comm b (p3gTwice n)]
    exact TreeN.le_add _ _
  have he := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (TOField.mul_pos p3am_twoQ_pos p3am_twoQ_pos))
    (p3b_arity_modulus_bound b k (TreeN.succ (TreeN.succ t)) (b+p3gTwice n) hm)
  have h4 : (((𝟙 : QStar)+𝟙)*(𝟙+𝟙))*eps (TreeN.succ (TreeN.succ t)) = eps t := by
    rw [mul_assoc,p3am_double_eps (TreeN.succ t),p3am_double_eps t]
  rw [h4] at he
  exact he

def p3amOrbitScale (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) : P3amScale QStar where
  weight := p3amOrbitScaleQ b (Word.depth (x::ρ))
  positive := p3am_orbit_scale_pos b x ρ
  decreasing := p3am_orbit_scale_decreases b x ρ
  modulus := p3amOrbitModulus b (Word.depth (x::ρ))
  small := p3am_orbit_scale_small b (Word.depth (x::ρ))

theorem p3am_orbit_scale_real (b k n : TreeN) : ofQ (p3amOrbitScaleQ b k n) =
    (omegaRealTwo*omegaRealTwo)*ofQ (p3cTailQ b k (b+p3gTwice n)) := by
  unfold p3amOrbitScaleQ
  simp only [TreeR.ofQ_mul,TreeR.ofQ_add,TreeR.ofQ_one,omegaRealTwo]

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "δ" => r73HaarSqDist o
local notation "S" => p3amOrbitScale b x ρ
local notation "U" => p3amUL S

theorem p3am_orbit_ul_dominates (A : V) (hA : R A = L) (σ τ : Ray Bool) :
    δ (R (T σ A)) (R (T τ A)) ≤ U σ τ := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  let n := (S).modulus k
  let r := p3amPrefixCap σ τ n
  have he := p3ak_limit_cylinder_bound o b x ρ A hA σ τ r (p3am_cap_agrees σ τ n)
  rw [← p3am_orbit_scale_real b (Word.depth (x::ρ)) r] at he
  exact TreeR.le_trans he (p3am_ul_close S σ τ k n (TreeN.le_refl _)).1

theorem p3am_tail_flip_first_diff (σ : Ray Bool) (r : TreeN) : ¬ Ray.Agree (TreeN.succ r) σ (p3akTailFlip σ r) := by
  intro h
  have he := Ray.agree_succ h
  unfold p3akTailFlip at he
  rw [ite_eq_right (TreeN.lt_irrefl r)] at he
  change σ r = !(σ r) at he
  have hb : ∀ v : Bool, v ≠ !v := by
    intro v
    cases v <;> decide
  exact hb (σ r) he

theorem p3am_orbit_ul_tail_flip (σ : Ray Bool) (r : TreeN) : U σ (p3akTailFlip σ r) = ofQ ((S).weight r) := by
  rw [p3am_ul_stable S σ (p3akTailFlip σ r) (TreeN.succ r) (p3am_tail_flip_first_diff σ r)]
  unfold p3amUpper
  rw [p3am_cap_diff_step σ (p3akTailFlip σ r) r (p3am_tail_flip_first_diff σ r),
    (p3am_cap_full_iff σ (p3akTailFlip σ r) r).2 (p3ak_tail_flip_agrees σ r)]

theorem p3am_orbit_ul_tail_realizes (A : V) (hA : R A = L) (σ : Ray Bool) (r : TreeN) :
    U σ (p3akTailFlip σ r) = δ (R (T σ A)) (R (T (p3akTailFlip σ r) A)) := by
  rw [p3am_orbit_ul_tail_flip b x ρ σ r,p3ak_limit_cylinder_attains o b x ρ A hA]
  exact p3am_orbit_scale_real b (Word.depth (x::ρ)) r

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3amOrbitScaleQ
#print axioms LocalStar.Rootless.p3am_orbit_scale_pos
#print axioms LocalStar.Rootless.p3am_orbit_scale_decreases
#print axioms LocalStar.Rootless.p3amOrbitModulus
#print axioms LocalStar.Rootless.p3am_orbit_scale_small
#print axioms LocalStar.Rootless.p3amOrbitScale
#print axioms LocalStar.Rootless.p3am_orbit_scale_real
#print axioms LocalStar.Rootless.p3am_orbit_ul_dominates
#print axioms LocalStar.Rootless.p3am_tail_flip_first_diff
#print axioms LocalStar.Rootless.p3am_orbit_ul_tail_flip
#print axioms LocalStar.Rootless.p3am_orbit_ul_tail_realizes
