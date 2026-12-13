import Phase3_0153.DirectedCrossingEnergy
import Phase3_0183.GenesisRationalQuotientStability
import ConsolidatedR61.HaarCauchySchwarz

-- CL-48 (claim 1ced100cf4364ebfa8b75890446c62a6): accepted candidate CrossingResidual.lean, body verbatim; integrated as its own module.

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open LocalStar.PolyId

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "Q" => omegaHaarCompletion_residual
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "F" => TreeR QStar

private def thirdQ : QStar := 𝟙 * inv (𝟙+(𝟙+𝟙) : QStar)
def cl48NinthQ : QStar := thirdQ * thirdQ
def cl48EightNinthQ : QStar := 𝟙 + -cl48NinthQ

private theorem ninth_pos : (𝟘 : QStar) < cl48NinthQ := by decide +kernel

private theorem factor_rearrange {K : Type} [CRing K] (t l : K) :
    t * (𝟙 + -t) + -(l * (𝟙 + -l)) = (t + -l) * (𝟙 + -(t + l)) :=
  polyCheck_sound (ρ := lookup [t,l])
    (show polyCheck ((PE.var TreeN.zero) * (PE.one + -(PE.var TreeN.zero)) +
        -((PE.var TreeN.one) * (PE.one + -(PE.var TreeN.one))))
      (((PE.var TreeN.zero) + -(PE.var TreeN.one)) *
        (PE.one + -((PE.var TreeN.zero) + (PE.var TreeN.one)))) = true from by decide +kernel)

private theorem crossing_factor_le (l : QStar) (hl : l ≤ thirdQ) :
    ((𝟙+𝟙)*(𝟙+𝟙)) * (l*(𝟙 + -l)) ≤ cl48EightNinthQ := by
  have ht : thirdQ + thirdQ ≤ (𝟙 : QStar) := by decide +kernel
  have h := TOField.le_trans (TOField.add_le_add (TOField.le_refl thirdQ) hl) ht
  have hp := TOField.mul_nonneg (TOField.sub_nonneg_of_le hl) (TOField.sub_nonneg_of_le h)
  rw [← factor_rearrange] at hp
  have hf : (𝟘 : QStar) ≤ (𝟙+𝟙)*(𝟙+𝟙) := by decide +kernel
  have he := TOField.mul_le_mul_of_nonneg_left hf (TOField.le_of_sub_nonneg hp)
  have hc : ((𝟙+𝟙)*(𝟙+𝟙)) * (thirdQ*(𝟙 + -thirdQ)) = cl48EightNinthQ := by
    exact @of_decide_eq_true _ (LocalStar.decEqK _ _) rfl
  rw [hc] at he
  exact he

section

variable (o : N) (b d : TreeN) (c : Child (r248Arity b)) (ρ : R248Word b)
local notation "a" => r249Base o b
local notation "q" => r249Deep o b d (c::ρ)
local notation "η" => r249Eta o b (c::ρ)
local notation "lq" => r249Lambda b d (Word.depth (c::ρ))
local notation "l" => TreeR.ofQ lq
local notation "ec" => TreeR.ofQ (r248CEnergy b d)

private theorem deep_eta_residual_pair (h : TreeN.PathLT b d) :
    B o (Q o q η) (Q o q η) = (𝟙 + -l) * B o η η := by
  have hs : B o (P o q η) (P o q η) = l * B o η η := by
    calc
      _ = B o η (P o q η) := by
        rw [omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_reminimize_idem]
      _ = B o η (P o a (P o q η)) := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint o a η (P o q η), r249_eta_fixed]
      _ = _ := by
        rw [show P o a (P o q η) = omegaHaarAngle o a q η from by unfold omegaHaarAngle; rw [r249_eta_fixed],
          r249_eta_eigen o b d (TreeN.le_of_lt h), omegaHaarCompletion_pair_scale_right, mul_comm]
  have hp := omegaHaarCompletion_reminimize_pythagoras o q η
  simp only [← omegaHaarCompletion_pair_self] at hp
  rw [hs] at hp
  rw [right_distrib, one_mul, neg_mul]
  have hs' := congrArg (fun u : F => u + -(l * B o η η)) hp
  rw [add_comm (l * B o η η), add_assoc, add_neg_cancel, add_zero] at hs'
  exact hs'.symm

private theorem deep_dark_square_bound (h : TreeN.PathLT b d) (x : H o) (hx : P o q x = Z o) :
    B o x η * B o x η ≤ B o x x * ((𝟙 + -l) * B o η η) := by
  have he : B o x (Q o q η) = B o x η := by
    unfold omegaHaarCompletion_residual
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_neg_right,
      ← omegaHaarCompletion_reminimize_selfAdjoint,
      hx, omegaHaarCompletion_pair_zero_left, neg_zero, add_zero]
  have hs := r61C_haarPair_cauchySchwarz o x (Q o q η)
  rw [he, deep_eta_residual_pair o b d c ρ h] at hs
  exact hs

private def ix0 := TreeN.zero
private def ix1 := TreeN.succ ix0
private def ix2 := TreeN.succ ix1
private def ix3 := TreeN.succ ix2
private def ix4 := TreeN.succ ix3

private theorem cross_energy_rearrange (u v n k t : F) :
    (t*t) * (k * (u * ((𝟙 + -v) * n))) = ((t*t) * ((n*k) * (𝟙 + -v))) * u :=
  polyCheck_sound (ρ := lookup [u,v,n,k,t])
    (show polyCheck
      ((PE.var ix4 * PE.var ix4) * (PE.var ix3 * (PE.var ix0 * ((PE.one + -PE.var ix1) * PE.var ix2))))
      (((PE.var ix4 * PE.var ix4) * ((PE.var ix2 * PE.var ix3) * (PE.one + -PE.var ix1))) * PE.var ix0)
      = true from by decide +kernel)

theorem cl48_dark_deep_retained_upper (h : TreeN.PathLT b d) (x : H o) (hx : P o q x = Z o) :
    E o (P o q (R o a x)) ≤ TreeR.ofQ cl48EightNinthQ * E o x := by
  have hec := TreeR.ofQ_le_ofQ (r248C_energy_bounds b d (TreeN.le_of_lt h)).1
  rw [TreeR.ofQ_zero] at hec
  have ht : (𝟘 : F) ≤ omegaRealTwo := by
    unfold omegaRealTwo
    exact ffq_nonneg_add (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
  have hfour := ffq_nonneg_mul ht ht
  have hbound := TreeR.mul_le_mul_of_nonneg_left hfour
    (TreeR.mul_le_mul_of_nonneg_left hec (deep_dark_square_bound o b d c ρ h x hx))
  rw [← mul_assoc ec, ← p3ang_dark_deep_energy o b d c ρ h x hx] at hbound
  rw [cross_energy_rearrange, r249_eta_norm, ← TreeR.ofQ_mul] at hbound
  change B o (P o q (R o a x)) (P o q (R o a x)) ≤
    ((omegaRealTwo*omegaRealTwo) * (l * (𝟙 + -l))) * B o x x at hbound
  have hc := TreeR.ofQ_le_ofQ (crossing_factor_le lq (ffq_r249_lambda_le_third b d _ h))
  simp only [TreeR.ofQ_mul, TreeR.ofQ_add, TreeR.ofQ_one, TreeR.ofQ_neg] at hc
  change (omegaRealTwo*omegaRealTwo) * (l * (𝟙 + -l)) ≤ TreeR.ofQ cl48EightNinthQ at hc
  have hx0 : (𝟘 : F) ≤ B o x x := by
    rw [omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_energy_nonneg o x
  rw [← omegaHaarCompletion_pair_self o (P o q (R o a x)), ← omegaHaarCompletion_pair_self o x]
  exact TreeR.le_trans hbound (by
    rw [mul_comm _ (B o x x), mul_comm (TreeR.ofQ cl48EightNinthQ)]
    exact TreeR.mul_le_mul_of_nonneg_left hx0 hc)

local notation "m" => r249Deep o b b (c::ρ)
local notation "v" => p3qdFeed o b d c ρ η
local notation "kappa" => r249CK b (c::ρ)
local notation "S" => omegaHaarCompletion_scale

private theorem eta_coeff : ec * B o η η = l := by
  rw [r249_eta_norm, mul_comm, ← TreeR.ofQ_mul]

private theorem eta_meet_dark (h : TreeN.PathLT b d) : P o m η = Z o := by
  have he := p3qm_crossed_meet o b d h c ρ η
  rw [r249_eta_eigen o b d (TreeN.le_of_lt h), eta_coeff o b d c ρ] at he
  apply omegaHaarCompletion_pair_ext o
  intro u
  have hp := congrArg (B o u) he.symm
  rw [omegaHaarCompletion_pair_add_right] at hp
  rw [omegaHaarCompletion_pair_zero_right]
  exact add_left_cancel (hp.trans (add_zero _).symm)

private theorem feed_base_projection (h : TreeN.PathLT b d) : P o a v = S o l η := by
  have hm := eta_meet_dark o b d c ρ h
  unfold p3qdFeed
  rw [hm, r249_eta_fixed]
  have hz : D o (P o q η) (Z o) = P o q η := by
    apply omegaHaarCompletion_pair_ext o
    intro u
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_zero_right, neg_zero, add_zero]
  rw [hz]
  have hh := r249_eta_eigen o b d (TreeN.le_of_lt h) (c::ρ)
  unfold omegaHaarAngle at hh
  rw [r249_eta_fixed] at hh
  exact hh

private theorem feed_base_residual_pair (h : TreeN.PathLT b d) :
    B o (Q o a v) (Q o a v) = (l * (𝟙 + -l)) * B o η η := by
  have hnorm := p3qd_feed_pair o b d c ρ h η η
  rw [eta_coeff o b d c ρ] at hnorm
  have hp := omegaHaarCompletion_reminimize_pythagoras o a v
  simp only [← omegaHaarCompletion_pair_self] at hp
  rw [hnorm, feed_base_projection o b d c ρ h, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right] at hp
  have he := congrArg (fun u : F => u + -(l * (l * B o η η))) hp
  rw [add_comm (l * (l * B o η η)), add_assoc, add_neg_cancel, add_zero] at he
  rw [left_distrib, mul_one, mul_neg, right_distrib, neg_mul, mul_assoc]
  exact he.symm

private theorem scalar_base_factor (k r n : F) :
    (k*r)*((k*r)*n) = (k*n)*(k*(r*r)) :=
  polyCheck_sound (ρ := lookup [k,r,n])
    (show polyCheck ((PE.var ix0 * PE.var ix1) * ((PE.var ix0 * PE.var ix1) * PE.var ix2))
      ((PE.var ix0 * PE.var ix2) * (PE.var ix0 * (PE.var ix1 * PE.var ix1))) = true from by decide +kernel)

private theorem scalar_base_rearrange (t k u f n : F) :
    t*(t*(k*(u*(f*n)))) = (k*n)*(((t*t)*f)*u) :=
  polyCheck_sound (ρ := lookup [t,k,u,f,n])
    (show polyCheck (PE.var ix0 * (PE.var ix0 * (PE.var ix1 * (PE.var ix2 * (PE.var ix3 * PE.var ix4)))))
      ((PE.var ix1 * PE.var ix4) * (((PE.var ix0 * PE.var ix0) * PE.var ix3) * PE.var ix2))
      = true from by decide +kernel)

theorem cl48_dark_base_retained_upper (h : TreeN.PathLT b d) (x : H o) (hx : P o a x = Z o) :
    E o (P o a (R o q x)) ≤ TreeR.ofQ cl48EightNinthQ * E o x := by
  have he : B o x (Q o a v) = B o v x := by
    unfold omegaHaarCompletion_residual
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_neg_right,
      ← omegaHaarCompletion_reminimize_selfAdjoint, hx, omegaHaarCompletion_pair_zero_left,
      neg_zero, add_zero, omegaHaarCompletion_pair_comm]
  have hs := r61C_haarPair_cauchySchwarz o x (Q o a v)
  rw [he, feed_base_residual_pair o b d c ρ h] at hs
  have hk : (𝟘 : F) ≤ kappa := by
    change (𝟘 : F) ≤ TreeR.ofQ (inv (r249NormSq b (Word.depth (c::ρ))))
    rw [← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos (r249C_norm_pos b c ρ)))
  have ht : (𝟘 : F) ≤ omegaRealTwo := by
    unfold omegaRealTwo
    exact ffq_nonneg_add (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
  have hkn : kappa * B o η η = 𝟙 := by
    rw [r249_eta_norm, r249C_kappa]
  have hbound := TreeR.mul_le_mul_of_nonneg_left ht (TreeR.mul_le_mul_of_nonneg_left ht
    (TreeR.mul_le_mul_of_nonneg_left hk hs))
  have cross := p3ang_dark_base_energy o b d c ρ h x hx
  rw [scalar_base_factor, hkn, one_mul] at cross
  rw [← cross, scalar_base_rearrange, hkn, one_mul] at hbound
  have hc := TreeR.ofQ_le_ofQ (crossing_factor_le lq (ffq_r249_lambda_le_third b d _ h))
  simp only [TreeR.ofQ_mul, TreeR.ofQ_add, TreeR.ofQ_one, TreeR.ofQ_neg] at hc
  change (omegaRealTwo*omegaRealTwo) * (l * (𝟙 + -l)) ≤ TreeR.ofQ cl48EightNinthQ at hc
  have hx0 : (𝟘 : F) ≤ B o x x := by
    rw [omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_energy_nonneg o x
  rw [← omegaHaarCompletion_pair_self o (P o a (R o q x)), ← omegaHaarCompletion_pair_self o x]
  exact TreeR.le_trans hbound (by
    rw [mul_comm _ (B o x x), mul_comm (TreeR.ofQ cl48EightNinthQ)]
    exact TreeR.mul_le_mul_of_nonneg_left hx0 hc)

private theorem cut_residual_lower (p : N) (cut t : OmegaHaarAnchorIndex) (x : H p)
    (hu : E p (P p t (R p cut x)) ≤ TreeR.ofQ cl48EightNinthQ * E p x) :
    TreeR.ofQ cl48NinthQ * E p x ≤ E p (Q p t (R p cut x)) := by
  have he := omegaHaarCompletion_reminimize_pythagoras p t (R p cut x)
  rw [omegaHaarCompletion_reflection_energy] at he
  have hres : E p (Q p t (R p cut x)) =
      E p x + -E p (P p t (R p cut x)) := by
    let visible := E p (P p t (R p cut x))
    let w := E p (Q p t (R p cut x))
    change w = E p x + -visible
    rw [he, add_comm visible w, add_assoc, add_neg_cancel, add_zero]
  have hc : TreeR.ofQ cl48NinthQ * E p x =
      E p x + -(TreeR.ofQ cl48EightNinthQ * E p x) := by
    have hcoeff : (𝟙 : F) + -TreeR.ofQ cl48EightNinthQ = TreeR.ofQ cl48NinthQ := by
      rw [← TreeR.ofQ_one, ← TreeR.ofQ_neg, ← TreeR.ofQ_add]
      congr 1
    rw [← hcoeff, right_distrib, one_mul, neg_mul]
  apply ffq_le_of_nonneg
  have h := ffq_nonneg_of_le hu
  rw [hres, hc, neg_add, neg_neg]
  rw [add_add_add_comm, add_neg_cancel, zero_add]
  rw [add_comm]
  exact h

theorem cl48_dark_deep_residual_lower (h : TreeN.PathLT b d) (x : H o) (hx : P o q x = Z o) :
    TreeR.ofQ cl48NinthQ * E o x ≤ E o (Q o q (R o a x)) :=
  cut_residual_lower o a q x (cl48_dark_deep_retained_upper o b d c ρ h x hx)

theorem cl48_dark_base_residual_lower (h : TreeN.PathLT b d) (x : H o) (hx : P o a x = Z o) :
    TreeR.ofQ cl48NinthQ * E o x ≤ E o (Q o a (R o q x)) :=
  cut_residual_lower o q a x (cl48_dark_base_retained_upper o b d c ρ h x hx)

private theorem pure_zero_of_residual_lower (p : N) (cut t : OmegaHaarAnchorIndex) (x : H p)
    (hy : P p t (R p cut x) = R p cut x)
    (hres : TreeR.ofQ cl48NinthQ * E p x ≤ E p (Q p t (R p cut x))) : x = Z p := by
  have he : Q p t (R p cut x) = Z p := by
    unfold omegaHaarCompletion_residual
    rw [hy, omegaHaarCompletion_add_neg_cancel]
  rw [he, ← omegaHaarCompletion_pair_self p (Z p), omegaHaarCompletion_pair_zero_left] at hres
  have hp : (𝟘 : F) < TreeR.ofQ cl48NinthQ := by
    rw [← TreeR.ofQ_zero]
    exact TreeR.ofQ_lt_ofQ ninth_pos
  apply (omegaHaarCompletion_pair_definite p x).mp
  rw [omegaHaarCompletion_pair_self]
  apply TreeR.le_antisymm _ (omegaHaarCompletion_energy_nonneg p x)
  apply TreeR.le_of_not_lt
  exact fun hs => TreeR.not_lt_of_le hres (TreeR.mul_pos hp hs)

theorem cl48_dark_deep_pure_forces_zero (h : TreeN.PathLT b d) (x : H o)
    (hx : P o q x = Z o) (hy : P o q (R o a x) = R o a x) : x = Z o :=
  pure_zero_of_residual_lower o a q x hy (cl48_dark_deep_residual_lower o b d c ρ h x hx)

theorem cl48_dark_base_pure_forces_zero (h : TreeN.PathLT b d) (x : H o)
    (hx : P o a x = Z o) (hy : P o a (R o q x) = R o q x) : x = Z o :=
  pure_zero_of_residual_lower o q a x hy (cl48_dark_base_residual_lower o b d c ρ h x hx)

end
end LocalStar.Rootless
