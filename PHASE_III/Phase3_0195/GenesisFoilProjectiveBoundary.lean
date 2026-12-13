import Rootless_Global.G685HaarGeneratedResponseAlgebra
import Phase3_0189.GenesisDRPRateIdentifiability
import Phase3_0190.GenesisFoilResidualRace

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => ffDRPQuad

private def fp₀ : PE := PE.var o
private def fp₁ : PE := PE.var (s o)
private def fp₂ : PE := PE.var (s (s o))
private def fp₃ : PE := PE.var (s (s (s o)))
private def fp₄ : PE := PE.var (s (s (s (s o))))
private def fpq (k l m a b : PE) : PE := k*(a*a)+l*(a*b)+m*(b*b)

private theorem projective_pair_cert : polyCheck
    (fp₃*(fp₃*fp₀)+fp₃*(fp₄*fp₁)+(fp₄*(fp₃*fp₁)+fp₄*(fp₄*fp₂)))
    (fpq fp₀ (fp₁+fp₁) fp₂ fp₃ fp₄) = true := by decide +kernel

theorem ff_foil_pair_quadratic_read (p : N) (u v : H p) (a b : F) :
    E p (A p (S p a u) (S p b v)) =
      Q (B p u u) (B p u v+B p u v) (B p v v) a b := by
  rw [← omegaHaarCompletion_pair_self p (A p (S p a u) (S p b v)),
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right]
  rw [omegaHaarCompletion_pair_scale_left p u (S p a u) a,
    omegaHaarCompletion_pair_scale_left p u (S p b v) a,
    omegaHaarCompletion_pair_scale_left p v (S p a u) b,
    omegaHaarCompletion_pair_scale_left p v (S p b v) b]
  rw [omegaHaarCompletion_pair_scale_right p u u a,
    omegaHaarCompletion_pair_scale_right p u v b,
    omegaHaarCompletion_pair_scale_right p v u a,
    omegaHaarCompletion_pair_scale_right p v v b,omegaHaarCompletion_pair_comm p v u]
  exact polyCheck_sound (ρ := lookup [B p u u,B p u v,B p v v,a,b]) projective_pair_cert

theorem ff_foil_linear_read_quadratic (p : N) (T : H p → H p) (C : OmegaHaarAnchorIndex)
    (ha : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hs : ∀ a x, T (S p a x) = S p a (T x)) (u v : H p) (a b : F) :
    E p (P p C (T (A p (S p a u) (S p b v)))) =
      Q (B p (P p C (T u)) (P p C (T u)))
        (B p (P p C (T u)) (P p C (T v))+B p (P p C (T u)) (P p C (T v)))
        (B p (P p C (T v)) (P p C (T v))) a b := by
  rw [ha,hs,hs,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale]
  exact ff_foil_pair_quadratic_read p _ _ a b

theorem ff_foil_response_expr_calibrated_quadratic (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (T : R181ResponseExpr) (C : OmegaHaarAnchorIndex)
    (a b : F) :
    let u := P p C (r181ResponseEval p T (ffDRPSourceOnly p g f 𝟙 𝟘))
    let v := P p C (r181ResponseEval p T (ffDRPSourceOnly p g f 𝟘 𝟙))
    E p (P p C (r181ResponseEval p T (ffDRPSourceOnly p g f a b))) =
      Q (B p u u) (B p u v+B p u v) (B p v v) a b := by
  let u := ffDRPSourceOnly p g f 𝟙 𝟘
  let v := ffDRPSourceOnly p g f 𝟘 𝟙
  change E p (P p C (r181ResponseEval p T (ffDRPSourceOnly p g f a b))) =
    Q (B p (P p C (r181ResponseEval p T u)) (P p C (r181ResponseEval p T u)))
      (B p (P p C (r181ResponseEval p T u)) (P p C (r181ResponseEval p T v))+
        B p (P p C (r181ResponseEval p T u)) (P p C (r181ResponseEval p T v)))
      (B p (P p C (r181ResponseEval p T v)) (P p C (r181ResponseEval p T v))) a b
  have hx : ffDRPSourceOnly p g f a b = A p (S p a u) (S p b v) :=
    ff_drp_source_span p g h f hf a b
  rw [hx]
  exact ff_foil_linear_read_quadratic p (r181ResponseEval p T) C
    (r181ResponseEval_add p T) (r181ResponseEval_scale p T) u v a b

private theorem projective_sign_cert : polyCheck
    (fpq fp₀ fp₁ fp₂ fp₃ fp₄ + fpq fp₀ fp₁ fp₂ fp₃ (-fp₄))
    ((fp₀+fp₀)*(fp₃*fp₃)+(fp₂+fp₂)*(fp₄*fp₄)) = true := by decide +kernel

theorem ff_foil_quadratic_sign_sum (k l m a b : F) :
    Q k l m a b + Q k l m a (-b) = (k+k)*(a*a)+(m+m)*(b*b) :=
  polyCheck_sound (ρ := lookup [k,l,m,a,b]) projective_sign_cert

theorem ff_foil_quadratic_pair_bounds (k l m a b r t : F)
    (hk : 𝟘 ≤ k) (hm : 𝟘 ≤ m) (hra : r ≤ a*a) (hrb : r ≤ b*b)
    (hat : a*a ≤ t) (hbt : b*b ≤ t) :
    (k+k)*r+(m+m)*r ≤ Q k l m a b+Q k l m a (-b) ∧
      Q k l m a b+Q k l m a (-b) ≤ (k+k)*t+(m+m)*t := by
  have hk₂ := TreeR.add_le_add hk hk
  have hm₂ := TreeR.add_le_add hm hm
  rw [zero_add] at hk₂ hm₂
  rw [ff_foil_quadratic_sign_sum]
  exact ⟨TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left hk₂ hra)
      (TreeR.mul_le_mul_of_nonneg_left hm₂ hrb),
    TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left hk₂ hat)
      (TreeR.mul_le_mul_of_nonneg_left hm₂ hbt)⟩

theorem ff_foil_projective_margin_no_go (r t d l m : F)
    (htrace : 𝟘 < l+m) (hgap : d*t < r)
    (hl : r*l ≤ (d*t)*m) (hm : r*m ≤ (d*t)*l) : False := by
  have hh := TreeR.add_le_add hl hm
  rw [← left_distrib r l m,← left_distrib (d*t) m l,add_comm m l] at hh
  have hs := TreeR.mul_lt_mul_of_pos_left htrace hgap
  rw [mul_comm (l+m) (d*t),mul_comm (l+m) r] at hs
  exact TreeR.not_lt_of_le hh hs

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_pair_quadratic_read
#print axioms LocalStar.Rootless.ff_foil_linear_read_quadratic
#print axioms LocalStar.Rootless.ff_foil_response_expr_calibrated_quadratic
#print axioms LocalStar.Rootless.ff_foil_quadratic_sign_sum
#print axioms LocalStar.Rootless.ff_foil_quadratic_pair_bounds
#print axioms LocalStar.Rootless.ff_foil_projective_margin_no_go
