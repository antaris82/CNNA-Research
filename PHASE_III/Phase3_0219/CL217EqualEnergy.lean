import Phase3_0219.CL217ExactStride
-- CL-217 (claim 8979821f1a494eeca003083b2bdc8f4d): accepted candidate file candidates/CL-217/8979821f1a494eeca003083b2bdc8f4d/EqualEnergyDraft.lean, body verbatim; integrated as native module Phase3_0219.CL217EqualEnergy; import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.EqualEnergy
open VisibleStride ExactStride

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "F" => TreeR QStar
local notation "I" => OmegaHaarAnchorIndex
local notation "P" => omegaHaarCompletion_reminimize p
local notation "R" => omegaHaarCompletion_reflection p
local notation "W" => omegaHaarCompletion_responseStep p
local notation "U" => omegaHaarCompletion_responseIterate p
local notation "S" => omegaHaarCompletion_scale p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "Z" => omegaHaarCompletion_zero p
local notation "s" => TreeN.succ
local notation "t" => omegaRealTwo

private theorem two_ne : t ≠ 𝟘 := by
  have hh := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
  rw [zero_add] at hh
  exact r171Positive_ne_zero _ (TreeR.lt_trans TreeR.zero_lt_one hh)

private theorem mirror (a d : I) (n : TreeN) (x : H) :
    R a (U a d n x) = U d a n (R a x) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change R a (R a (R d (U a d n x))) = R d (R a (U d a n (R a x)))
    rw [← ih, omegaHaarCompletion_reflection_involution, omegaHaarCompletion_reflection_involution]

private theorem cross (a d : I) (n : TreeN) (x y : H) :
    t*B (P a (U a d n x)) (P a (U a d n y)) + -B x y =
      B (U a d (n+n) x) (R a y) := by
  rw [omegaHaarCompletion_responseIterate_add, ← omegaHaarCompletion_responseIterate_pair p d a n
    (U a d n (U a d n x)) (R a y), omegaHaarCompletion_responseIterate_inverse, ← mirror,
    omegaHaarCompletion_pair_reflection_right, omegaHaarCompletion_responseIterate_pair,
    omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_reminimize_idem]

private theorem midpoint (a d : I) (n : TreeN) (x u : H) :
    B u (P a (U a d n (R a x))) =
      t*B u (P a (U a d n (P a x))) + -B u (P a (U a d n x)) := by
  have h (z : H) : B u (P a (U a d n z)) = B (U d a n (P a u)) z := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint, ← omegaHaarCompletion_responseIterate_pair p d a n
      (P a u) (U a d n z), omegaHaarCompletion_responseIterate_inverse]
  rw [h, h, h, omegaHaarCompletion_pair_reflection_right]

private theorem balanced (a d : I) (n : TreeN) (x : H)
    (he : E (P a (U a d n x)) = E (P a (U a d n (R a x)))) :
    B (P a (U a d n x)) (P a (U a d n (P a x))) =
      B (P a (U a d n (P a x))) (P a (U a d n (P a x))) := by
  let A := fun u => P a (U a d n u)
  let y := R a x
  let w := P a x
  have h (u : H) : B u (A y) = t*B u (A w) + -B u (A x) := midpoint p a d n x u
  have hsum (u : H) : B u (A y) + B u (A x) = t*B u (A w) := by
    rw [h, add_assoc, neg_add_cancel, add_zero]
  have hh : B (A x) (A x) = B (A y) (A y) := by
    rw [omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self]
    exact he
  have hc : B (A y) (A w) = B (A x) (A w) := by
    apply TreeR.mul_left_cancel_of_ne two_ne
    rw [← hsum, ← hsum, hh, omegaHaarCompletion_pair_comm p (A y) (A x), add_comm]
  change B (A x) (A w) = B (A w) (A w)
  apply TreeR.mul_left_cancel_of_ne two_ne
  rw [← hsum (A w), omegaHaarCompletion_pair_comm p (A w) (A y), hc,
    omegaHaarCompletion_pair_comm p (A w) (A x), omegaRealTwo_mul_eq_add]

theorem equal_forces_double (a d : I) (n : TreeN) (x : H)
    (he : E (P a (U a d n x)) = E (P a (U a d n (R a x)))) :
    B (P a x) (P a (U a d (n+n) x)) = B (P a x) (P a (U a d (n+n) (P a x))) := by
  have hc : B (U a d (n+n) x) (R a (P a x)) = B (U a d (n+n) (P a x)) (R a (P a x)) := by
    rw [← cross, ← cross, balanced p a d n x he,
      omegaHaarCompletion_reminimize_selfAdjoint p a x (P a x), omegaHaarCompletion_reminimize_idem]
  have h (u : H) : B u (R a (P a x)) = B (P a x) (P a u) := by
    rw [omegaHaarCompletion_pair_reflection_right, omegaHaarCompletion_reminimize_idem,
      omegaRealTwo_mul_eq_add, add_assoc, add_neg_cancel, add_zero,
      omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_pair_comm,
      ← omegaHaarCompletion_reminimize_selfAdjoint, ← omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_reminimize_idem]
  rw [h, h] at hc
  exact hc

private theorem k_nonzero (b : TreeN) (c : Child (r248Arity b)) :
    slope (ofQ (r249Lambda b (s b) TreeN.one)) ≠ 𝟘 := by
  have h := coefficient_nonzero b c TreeN.one
  rw [coeff_one] at h
  intro he
  rw [he, mul_zero] at h
  exact h rfl

theorem angle_split (a d : I) (l : F) (v : H) (hv : OmegaHaarAngleMode p a d l v)
    (hu : E v = 𝟙) (hlo : 𝟘 < l) (hhi : l < 𝟙) (hk : slope l ≠ 𝟘)
    (n : TreeN) (hc : coeff (t*slope l) (n+s n) ≠ 𝟘) :
    E (P a (U a d (s n) (R d v))) ≠ E (P a (U a d (s n) (W a d v))) := by
  let k := slope l
  have hm : 𝟙 + -(k*k) ≠ 𝟘 := by
    intro he
    have hu' : 𝟙 = k*k := add_right_cancel (he.trans (add_neg_cancel _).symm)
    apply (RegionalRigidity.angle_obstruction p a d l v hv hu hlo hhi).1
    rw [p3cy_angle_step_projected p a d l v hv, hv.1, omegaHaarCompletion_energy_scale]
    change (k*k)*E v = E v
    rw [← hu', one_mul]
  have hp := same_input p a d l v hv
  rw [omegaHaarCompletion_reminimize_scale, hv.1] at hp
  intro he
  have ht := equal_forces_double p a d (s n) (R d v) he
  rw [hp, TreeN.succ_add, omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_left] at ht
  have hb := congrArg (B v) (stride_difference p a d l v hv (n+s n))
  rw [omegaHaarCompletion_pair_difference_right, TreeR.mul_left_cancel_of_ne hk ht, add_neg_cancel,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_self, hu, mul_one] at hb
  exact TreeR.mul_ne_zero' hm hc hb.symm

theorem equal_energy (b : TreeN) (c : Child (r248Arity b)) :
    let a := r249Base p b
    let d := r249Deep p b (s b) [c]
    let v := r249Eta p b [c]
    let x := R d v
    let y := W a d v
    E x = 𝟙 ∧ E y = 𝟙 ∧ P a x = P a y ∧ P a x ≠ Z ∧
      ∀ n : TreeN, E (P a (U a d (s n) x)) ≠ E (P a (U a d (s n) y)) := by
  let a := r249Base p b
  let d := r249Deep p b (s b) [c]
  let v := r249Eta p b [c]
  let l := ofQ (r249Lambda b (s b) TreeN.one)
  have hv : OmegaHaarAngleMode p a d l v := p3cy_adjacent_angle_mode p b c
  have hu : E v = 𝟙 := p3cy_adjacent_angle_unit p b c
  have hlo := TreeR.ofQ_lt_ofQ (p3cy_adjacent_angle_strict b c).1
  have hhi := TreeR.ofQ_lt_ofQ (p3cy_adjacent_angle_strict b c).2
  rw [TreeR.ofQ_zero] at hlo
  rw [TreeR.ofQ_one] at hhi
  have hk : slope l ≠ 𝟘 := k_nonzero b c
  refine ⟨(omegaHaarCompletion_reflection_energy p d v).trans hu,
    (omegaHaarCompletion_responseStep_energy p a d v).trans hu,
    (omegaHaarCompletion_reminimize_reflection p a (R d v)).symm, ?_, ?_⟩
  · have hp := same_input p a d l v hv
    rw [omegaHaarCompletion_reminimize_scale, hv.1] at hp
    intro hz
    have hb := congrArg (B v) (hp.symm.trans hz)
    rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_self, hu, mul_one,
      omegaHaarCompletion_pair_zero_right] at hb
    exact hk hb
  · intro n
    exact angle_split p a d l v hv hu hlo hhi hk n (coefficient_nonzero b c (n+s n))

theorem no_energy_predictor (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    let a := r249Base p b
    let d := r249Deep p b (s b) [c]
    ¬ ∃ L : H → F → F, ∀ x, P a x ≠ Z → E (P a (U a d (s n) x)) = L (P a x) (E x) := by
  let a := r249Base p b
  let d := r249Deep p b (s b) [c]
  let v := r249Eta p b [c]
  let x := R d v
  let y := W a d v
  change ¬ ∃ L : H → F → F, ∀ u, P a u ≠ Z → E (P a (U a d (s n) u)) = L (P a u) (E u)
  obtain ⟨hx,hy,hxy,hn,hne⟩ := equal_energy p b c
  rintro ⟨L,hL⟩
  have hn' : P a y ≠ Z := fun he => hn (hxy.trans he)
  apply hne n
  change E (P a (U a d (s n) x)) = E (P a (U a d (s n) y))
  rw [hL x hn, hL y hn', hx, hy, hxy]

end LocalStar.Rootless.EqualEnergy
