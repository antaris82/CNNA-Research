import Phase3_0036.OrbitGeometry

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "ev" => p3gTwice
local notation "od" => (fun i => TreeN.succ (ev i))
local notation "M" => p3iPairMask o b x ρ
local notation "T" => p3vSignedJ o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "L" => p3cArityLimit o b (x::ρ)
local notation "d" => (fun i => ofQ (p3fIncrementQ b (x::ρ) i))
local notation "F" => (omegaRealTwo*omegaRealTwo)

def p3akPairWeight (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (i : TreeN) : TreeR QStar :=
  ofQ (p3fIncrementQ b (x::ρ) (TreeN.succ (p3gTwice i))) + ofQ (p3fIncrementQ b (x::ρ) (p3gTwice i))

local notation "w" => p3akPairWeight b x ρ

def p3akWeightedPrefix (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (σ τ : Ray Bool) (n : TreeN) : TreeR QStar :=
  SComplex.sumRL (p3gPrefix n) (fun i => if σ i == τ i then 𝟘 else p3akPairWeight b x ρ i)

theorem p3ak_weight_pos (i : TreeN) : 𝟘 < w i := by
  unfold p3akPairWeight
  have he := TreeR.add_lt_add_right (d (ev i)) (TreeR.ofQ_lt_ofQ (p3f_incrementQ_pos b x ρ (od i)))
  rw [TreeR.ofQ_zero,zero_add] at he
  exact TreeR.lt_trans (TreeR.ofQ_lt_ofQ (p3f_incrementQ_pos b x ρ (ev i))) he

theorem p3ak_weighted_prefix_exact (A : V) (hA : R A = L) (σ τ : Ray Bool) (n : TreeN) :
    p3gSquareSum (c (M (p3yDifferenceMask σ τ) A)) (ev n) = p3akWeightedPrefix b x ρ σ τ n := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    let B := M (p3yDifferenceMask σ τ) A
    change c B (od n)*c B (od n)+(c B (ev n)*c B (ev n)+p3gSquareSum (c B) (ev n)) =
      (if σ n == τ n then 𝟘 else w n)+p3akWeightedPrefix b x ρ σ τ n
    have he : c B (od n)*c B (od n)+c B (ev n)*c B (ev n) = (if σ n == τ n then 𝟘 else w n) := by
      unfold B
      simp only [p3i_pair_mask_coeff,p3yDifferenceMask,p3g_address_even,p3g_address_odd]
      cases σ n <;> cases τ n
      · change (𝟘 : TreeR QStar)*𝟘+𝟘*𝟘 = 𝟘
        rw [mul_zero,zero_add]
      · change c A (od n)*c A (od n)+c A (ev n)*c A (ev n) = w n
        rw [p3ai_limit_coeff_square o b x ρ A hA (od n),p3ai_limit_coeff_square o b x ρ A hA (ev n)]; rfl
      · change c A (od n)*c A (od n)+c A (ev n)*c A (ev n) = w n
        rw [p3ai_limit_coeff_square o b x ρ A hA (od n),p3ai_limit_coeff_square o b x ρ A hA (ev n)]; rfl
      · change (𝟘 : TreeR QStar)*𝟘+𝟘*𝟘 = 𝟘
        rw [mul_zero,zero_add]
    rw [← add_assoc,he,ih]

theorem p3ak_weighted_prefix_limit (A : V) (hA : R A = L) (σ τ : Ray Bool) :
    TreeR.ConvergesTo (p3akWeightedPrefix b x ρ σ τ) (E (M (p3yDifferenceMask σ τ) A) (M (p3yDifferenceMask σ τ) A)) := by
  have h := p3t_even_square_limit o b x ρ (M (p3yDifferenceMask σ τ) A)
  have he := funext (p3ak_weighted_prefix_exact o b x ρ A hA σ τ)
  rw [he] at h
  exact h

theorem p3ak_limit_probe_tail_exact (A : V) (hA : R A = L) (r : TreeN) :
    δ (R A) (R (M (p3iCutMask (ev r)) A)) = ofQ (p3cTailQ b (Word.depth (x::ρ)) (b+ev r)) := by
  rw [p3i_pair_mask_realizes_projection,hA,p3j_limit_prefix_stage]
  exact p3c_arity_limit_exact_tail o b (x::ρ) (ev r)

theorem p3ak_limit_cylinder_bound (A : V) (hA : R A = L) (σ τ : Ray Bool) (r : TreeN) (h : Ray.Agree r σ τ) :
    δ (R (T σ A)) (R (T τ A)) ≤ F*ofQ (p3cTailQ b (Word.depth (x::ρ)) (b+ev r)) := by
  have he := p3y_prefix_distance_bound o b x ρ σ τ r ((p3ah_prefix_agreement_iff σ τ r).2 h) A
  rw [p3ak_limit_probe_tail_exact o b x ρ A hA r] at he
  exact he

theorem p3ak_limit_orbit_energy (A : V) (hA : R A = L) (σ : Ray Bool) :
    E (T σ A) (T σ A) = ofQ (p3cTailQ b (Word.depth (x::ρ)) b) := by
  rw [p3v_signed_pair]
  unfold p3hPairE
  rw [hA,omegaHaarCompletion_pair_self]
  exact p3c_arity_limit_energy o b (x::ρ)

def p3akTailFlip (σ : Ray Bool) (r : TreeN) : Ray Bool :=
  fun i => if TreeN.PathLT i r then σ i else !(σ i)

theorem p3ak_tail_flip_agrees (σ : Ray Bool) (r : TreeN) : Ray.Agree r σ (p3akTailFlip σ r) := by
  apply Ray.agree_of_pointwise
  intro i hi
  unfold p3akTailFlip
  rw [ite_eq_left hi]

theorem p3ak_tail_flip_mask (σ : Ray Bool) (r : TreeN) :
    p3yDifferenceMask σ (p3akTailFlip σ r) = fun i => !(p3iCutMask (ev r) i) := by
  funext i
  rcases p3i_index_cases i with ⟨n,rfl⟩ | ⟨n,rfl⟩
  · unfold p3yDifferenceMask
    rw [p3g_address_even]
    unfold p3akTailFlip p3iCutMask
    by_cases h : TreeN.PathLT n r
    · rw [ite_eq_left h,decide_eq_true ((p3y_twice_lt_iff n r).2 h)]
      cases σ n <;> rfl
    · rw [ite_eq_right h,decide_eq_false (fun h' => h ((p3y_twice_lt_iff n r).1 h'))]
      cases σ n <;> rfl
  · rw [← p3i_even_cut_mask r n]
    unfold p3yDifferenceMask
    rw [p3g_address_odd]
    unfold p3akTailFlip p3iCutMask
    by_cases h : TreeN.PathLT n r
    · rw [ite_eq_left h,decide_eq_true ((p3y_twice_lt_iff n r).2 h)]
      cases σ n <;> rfl
    · rw [ite_eq_right h,decide_eq_false (fun h' => h ((p3y_twice_lt_iff n r).1 h'))]
      cases σ n <;> rfl

theorem p3ak_limit_cylinder_attains (A : V) (hA : R A = L) (σ : Ray Bool) (r : TreeN) :
    δ (R (T σ A)) (R (T (p3akTailFlip σ r) A)) = F*ofQ (p3cTailQ b (Word.depth (x::ρ)) (b+ev r)) := by
  rw [p3y_signed_distance_exact,p3ak_tail_flip_mask,p3y_tail_energy,p3ak_limit_probe_tail_exact o b x ρ A hA]

theorem p3ak_limit_cylinder_maximum (A : V) (hA : R A = L) (σ : Ray Bool) (r : TreeN) :
    ∃ τ : Ray Bool, Ray.Agree r σ τ ∧
      δ (R (T σ A)) (R (T τ A)) = F*ofQ (p3cTailQ b (Word.depth (x::ρ)) (b+ev r)) ∧
      ∀ υ : Ray Bool, Ray.Agree r σ υ → δ (R (T σ A)) (R (T υ A)) ≤ δ (R (T σ A)) (R (T τ A)) := by
  refine ⟨p3akTailFlip σ r,p3ak_tail_flip_agrees σ r,p3ak_limit_cylinder_attains o b x ρ A hA σ r,?_⟩
  intro υ hυ
  rw [p3ak_limit_cylinder_attains o b x ρ A hA]
  exact p3ak_limit_cylinder_bound o b x ρ A hA σ υ r hυ

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3akPairWeight
#print axioms LocalStar.Rootless.p3akWeightedPrefix
#print axioms LocalStar.Rootless.p3ak_weight_pos
#print axioms LocalStar.Rootless.p3ak_weighted_prefix_exact
#print axioms LocalStar.Rootless.p3ak_weighted_prefix_limit
#print axioms LocalStar.Rootless.p3ak_limit_probe_tail_exact
#print axioms LocalStar.Rootless.p3ak_limit_cylinder_bound
#print axioms LocalStar.Rootless.p3ak_limit_orbit_energy
#print axioms LocalStar.Rootless.p3akTailFlip
#print axioms LocalStar.Rootless.p3ak_tail_flip_agrees
#print axioms LocalStar.Rootless.p3ak_tail_flip_mask
#print axioms LocalStar.Rootless.p3ak_limit_cylinder_attains
#print axioms LocalStar.Rootless.p3ak_limit_cylinder_maximum
