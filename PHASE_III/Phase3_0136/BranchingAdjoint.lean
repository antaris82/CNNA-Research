import Phase3_0135.BranchingBalance

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "eta" => r163EdgeUnit p
local notation "Z" => omegaHaarCompletion_zero p
local notation "A" => omegaHaarCompletion_add p
local notation "L" => omegaHaarCompletion_scale p

def p3eoFiniteBack (c : TreeN) : List p3emEdge → (p3emEdge → TreeR QStar) → H
  | [], _ => Z
  | e :: F, b => if e.2 = c then
      A (L (b e) (eta (p3emParentEdge e))) (p3eoFiniteBack c F b)
    else p3eoFiniteBack c F b

theorem p3eo_child_sum_off (c : TreeN) (F : List p3emEdge) (a : p3emEdge → TreeR QStar)
    (e : p3emEdge) (he : e.2 ≠ c) : B (p3enFiniteChildSum p c F a) (eta e) = 𝟘 := by
  induction F with
  | nil => exact omegaHaarCompletion_pair_zero_left p _
  | cons f F ih =>
    change B (A (L (a f) (eta (p3emChildEdge c f))) (p3enFiniteChildSum p c F a)) (eta e) = 𝟘
    have hn : e ≠ p3emChildEdge c f := fun h => he (congrArg Prod.snd h)
    rw [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_scale_left,
      r163EdgeUnit_pair_distinct p _ _ hn, ih, mul_zero, add_zero]

theorem p3eo_child_sum_on (c : TreeN) (F : List p3emEdge) (a : p3emEdge → TreeR QStar)
    (e : p3emEdge) (he : e.2 = c) :
    B (p3enFiniteChildSum p c F a) (eta e) = B (r164EdgeSum p F a) (eta (p3emParentEdge e)) := by
  have h := p3en_child_sum_unit p c F a (p3emParentEdge e)
  have he' : p3emChildEdge c (p3emParentEdge e) = e := by
    rw [← he, p3em_child_parent]
  rw [he'] at h
  exact h

theorem p3eo_finite_adjoint (c : TreeN) (F G : List p3emEdge) (a b : p3emEdge → TreeR QStar) :
    B (p3enFiniteChildSum p c F a) (r164EdgeSum p G b) =
      B (r164EdgeSum p F a) (p3eoFiniteBack p c G b) := by
  induction G with
  | nil =>
    change B _ Z = B _ Z
    rw [omegaHaarCompletion_pair_zero_right, omegaHaarCompletion_pair_zero_right]
  | cons e G ih =>
    change B _ (A (L (b e) (eta e)) (r164EdgeSum p G b)) =
      B _ (if e.2 = c then A (L (b e) (eta (p3emParentEdge e))) (p3eoFiniteBack p c G b)
        else p3eoFiniteBack p c G b)
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right, ih]
    by_cases he : e.2 = c
    · rw [ite_eq_left he, omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
        p3eo_child_sum_on p c F a e he]
    · rw [ite_eq_right he, p3eo_child_sum_off p c F a e he, mul_zero, zero_add]

theorem p3eo_finite_cross (c d : TreeN) (F G : List p3emEdge) (a b : p3emEdge → TreeR QStar)
    (h : d ≠ c) : B (p3enFiniteChildSum p c F a) (p3enFiniteChildSum p d G b) = 𝟘 := by
  induction G with
  | nil => exact omegaHaarCompletion_pair_zero_right p _
  | cons e G ih =>
    change B _ (A (L (b e) (eta (p3emChildEdge d e))) (p3enFiniteChildSum p d G b)) = 𝟘
    rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
      p3eo_child_sum_off p c F a (p3emChildEdge d e) h, ih, mul_zero, add_zero]
end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3eo_child_sum_off
#print axioms LocalStar.Rootless.p3eo_child_sum_on
#print axioms LocalStar.Rootless.p3eo_finite_adjoint
#print axioms LocalStar.Rootless.p3eo_finite_cross
