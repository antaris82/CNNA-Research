import VaryingRotorReference
import SuccessorClock
import Phase3_0212.CL104TwoTick

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.NativePhaseMetric CNNA.PaperFNativeSampling LocalStar.Rootless.NativeChord
open CNNA.NativePhaseLimit CNNA.VaryingRotorBudget CNNA.VaryingRotorReference
open LocalStar.Rootless.SuccessorClock

namespace CNNA.ActualAdjacentMesh

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "I" => r173RotationInv
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "t" => omegaRealTwo
local notation "four" => (t*t)
local notation "λ₀" => (fun b => ofQ (ffGapAdjacent b))
local notation "r" => (fun b => ofQ (c109T b))

theorem lambda_nonneg (b : TreeN) : 𝟘 ≤ λ₀ b := by
  rw [← ofQ_zero]
  exact ofQ_le_ofQ (TOField.le_of_lt (p3cy_adjacent_angle_strict b ⟨o,TreeN.zero_lt_succ _⟩).1)

theorem lambda_le_one (b : TreeN) : λ₀ b ≤ 𝟙 := by
  rw [← ofQ_one]
  exact ofQ_le_ofQ (TOField.le_of_lt (p3cy_adjacent_angle_strict b ⟨o,TreeN.zero_lt_succ _⟩).2)

theorem real_nonpos (b : TreeN) : cl104C b ≤ 𝟘 := by
  have h := ofQ_le_ofQ (c109_one_sub_two_t b)
  rw [ofQ_zero,ofQ_add,ofQ_one,ofQ_neg,ofQ_add] at h
  have hh := TreeR.add_le_add_right (r b+r b) h
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hh
  have hLam := ofQ_le_ofQ (ff_gap_adjacent_le_inv b)
  have he := TreeR.le_trans (TreeR.add_le_add hLam hLam) hh
  have hfinal := TreeR.add_le_add_right (-𝟙) he
  rw [add_neg_cancel] at hfinal
  rw [cl104_c_lambda,right_distrib,one_mul]
  exact hfinal

theorem imaginary_nonneg (b : TreeN) : 𝟘 ≤ cl104S b := by
  change 𝟘 ≤ t*(ffFoilAdjacentNormalizer b*((𝟙+ -λ₀ b)*λ₀ b))
  exact c109_mul_nonneg omegaRealTwo_nonneg
    (c109_mul_nonneg (r84C_sqrtR_nonneg _)
      (c109_mul_nonneg (c109_sub_nonneg_of_le (lambda_le_one b)) (lambda_nonneg b)))

theorem conjugate_oriented (b : TreeN) : 𝟘 ≤ -cl104Beta b := by
  have h := c109_sub_nonneg_of_le (real_nonpos b)
  rw [zero_add] at h
  unfold cl104Beta
  rw [neg_add,← mul_neg,← neg_mul]
  exact c109_add_nonneg (c109_mul_nonneg (imaginary_nonneg b) h)
    (c109_mul_nonneg h (imaginary_nonneg b))

def carried (a : Stage) : Rotor where
  value := I (SuccessorClock.phase a)
  unit := r173Rotation_inv_unit _ (by
    change r173RotationUnit (r240Powers (ffFoilAdjacentCoord a.arityIndex) cl104Two)
    rw [cl104_two_tick]
    change cl104A a.arityIndex*cl104A a.arityIndex+cl104Beta a.arityIndex*cl104Beta a.arityIndex = 𝟙
    rw [add_comm]
    exact cl104_beta_sq _)
  oriented := by
    change 𝟘 ≤ -(r240Powers (ffFoilAdjacentCoord a.arityIndex) cl104Two).2
    rw [cl104_two_tick]
    exact conjugate_oriented _

theorem inv_mul (z w : C) : I (M z w) = M (I z) (I w) := by
  apply Prod.ext
  · change z.1*w.1 + -(z.2*w.2) = z.1*w.1 + -((-z.2)*(-w.2))
    rw [neg_mul,mul_neg,neg_neg]
  · change -(z.2*w.1+z.1*w.2) = (-z.2)*w.1+z.1*(-w.2)
    rw [neg_add,neg_mul,mul_neg]

theorem carried_product (xs : List Stage) :
    rotorProduct (xs.map carried) = I (SuccessorClock.phaseProduct xs) := by
  induction xs with
  | nil =>
    change U = I U
    apply Prod.ext
    · rfl
    · change 𝟘 = -(𝟘 : F)
      rw [neg_zero]
  | cons a xs ih =>
    change M (I (SuccessorClock.phase a)) (rotorProduct (xs.map carried)) =
      I (M (SuccessorClock.phaseProduct xs) (SuccessorClock.phase a))
    rw [ih,inv_mul,r173Rotation_mul_comm]

theorem carried_real (xs : List Stage) :
    (rotorProduct (xs.map carried)).1 = (SuccessorClock.phaseProduct xs).1 := by
  rw [carried_product]
  rfl

theorem inverse_nonneg (b : TreeN) : 𝟘 ≤ r b := by
  rw [← ofQ_zero]
  exact ofQ_le_ofQ (TOField.le_of_lt (c109_t_pos b))

theorem inverse_mono (i b : TreeN) (h : TreeN.PathLE i b) : r b ≤ r i := by
  apply ofQ_le_ofQ
  change inv (r249P b) ≤ inv (r249P i)
  apply TOField.inv_le_inv (TOField.natCast_pos (TreeN.zero_lt_succ _))
  exact TOField.natCast_le (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ h))

theorem lambda_inverse_square (b : TreeN) : λ₀ b ≤ r b*r b := by
  rw [← ofQ_mul]
  exact ofQ_le_ofQ (ff_gap_adjacent_le_inv_square b)

theorem chord_closed (a : Stage) :
    chord (carried a).value*chord (carried a).value =
      (four*four)*(λ₀ a.arityIndex*(𝟙+ -λ₀ a.arityIndex)) := by
  rw [chord_square _ (carried a).unit]
  change t*(𝟙 + -(r240Powers (ffFoilAdjacentCoord a.arityIndex) cl104Two).1) = _
  rw [cl104_two_tick]
  change t*(𝟙 + -cl104A a.arityIndex) = _
  rw [cl104_a_closed]
  change (𝟙+𝟙)*(𝟙 + -(𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))) * (λ₀ a.arityIndex*(𝟙+ -λ₀ a.arityIndex))))) = _
  rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  let p := PE.var o
  let v := PE.one+PE.one
  exact polyCheck_sound (lookup [λ₀ a.arityIndex*(𝟙+ -λ₀ a.arityIndex)])
    (show polyCheck (v*((v*(v*v))*p)) ((v*v)*(v*v)*p) = true from by decide +kernel)

theorem chord_bound (a : Stage) : chord (carried a).value ≤ four*r a.arityIndex := by
  let b := a.arityIndex
  have hf := c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg
  apply r67C_le_of_sq_le _ _ (c109_mul_nonneg hf (inverse_nonneg b))
  rw [chord_closed,← r84C_idP (four) (r b)]
  have hl := lambda_nonneg b
  have h₁ : 𝟙 + -λ₀ b ≤ 𝟙 := by
    have hh := TreeR.add_le_add_right (-λ₀ b) hl
    rw [add_neg_cancel,zero_add] at hh
    have he := TreeR.add_le_add_left 𝟙 hh
    rw [add_zero] at he
    exact he
  have h₂ := TreeR.mul_le_mul_of_nonneg_left hl h₁
  rw [mul_one] at h₂
  exact TreeR.mul_le_mul_of_nonneg_left (c109_mul_nonneg hf hf)
    (TreeR.le_trans h₂ (lambda_inverse_square b))

theorem carried_mesh (i : TreeN) (xs : List Stage)
    (h : ∀ a ∈ xs, TreeN.PathLE i a.arityIndex) :
    meshBound (four*r i) (xs.map carried) := by
  induction xs with
  | nil => exact True.intro
  | cons a xs ih =>
    constructor
    · exact TreeR.le_trans (chord_bound a) (TreeR.mul_le_mul_of_nonneg_left
        (c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg)
        (inverse_mono i a.arityIndex (h a List.mem_cons_self)))
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem mesh_zero : ConvergesTo (fun i => four*r i) (𝟘 : F) := by
  have h := TreeR.converges_mul (omegaRealConverges_constant (four : F)) native_inverse_arity_converges
  rw [mul_zero] at h
  exact h

theorem actual_carried_phase_limit (xs : TreeN → List Stage) (x : F)
    (hg : ∀ i a, a ∈ xs i → TreeN.PathLE i a.arityIndex)
    (hs : ConvergesTo (fun i => totalChord ((xs i).map carried)) x) :
    ∃ l, PhaseLimit x l ∧ ConvergesTo (fun i => (SuccessorClock.phaseProduct (xs i)).1) l := by
  have hx : 𝟘 ≤ x := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨j,hj⟩ := hs k
    exact TreeR.le_trans (total_nonneg ((xs j).map carried)) (hj j (TreeN.le_refl _)).1
  obtain ⟨l,hl,hlim⟩ := varying_phase_exists (fun i => (xs i).map carried)
    (fun i => four*r i) x hx (fun i => carried_mesh i (xs i) (hg i)) mesh_zero hs
  have he : (fun i => (rotorProduct ((xs i).map carried)).1) =
      (fun i => (SuccessorClock.phaseProduct (xs i)).1) := by
    funext i
    exact carried_real (xs i)
  rw [he] at hlim
  exact ⟨l,hl,hlim⟩

theorem actual_read_limit (p : OmegaNode o) (a b : TreeN → Stage)
    (xs : TreeN → List Stage) (x : F)
    (hg : ∀ i z, z ∈ xs i → TreeN.PathLE i z.arityIndex)
    (hs : ConvergesTo (fun i => totalChord ((xs i).map carried)) x) :
    ∃ l, PhaseLimit x l ∧ ConvergesTo (fun i =>
      (SuccessorClock.read p (b i)
        (SuccessorClock.run p (a i) (b i) (xs i) (SuccessorClock.chart p (a i) U))).1) l := by
  obtain ⟨l,hl,hlim⟩ := actual_carried_phase_limit xs x hg hs
  have he : (fun i => (SuccessorClock.phaseProduct (xs i)).1) =
      (fun i => (SuccessorClock.read p (b i)
        (SuccessorClock.run p (a i) (b i) (xs i) (SuccessorClock.chart p (a i) U))).1) := by
    funext i
    rw [SuccessorClock.finite_read,r173Rotation_mul_one]
  rw [← he]
  exact ⟨l,hl,hlim⟩

theorem inverse_le_one (b : TreeN) : r b ≤ 𝟙 := by
  rw [← ofQ_one]
  apply ofQ_le_ofQ
  change inv (r249P b) ≤ 𝟙
  rw [← inv_one (K := QStar)]
  apply TOField.inv_le_inv zero_lt_one
  change (𝟙 : QStar) ≤ natCast (s (s b))
  rw [← natCast_one]
  exact TOField.natCast_le (TreeN.PathLE.succ_le _ _ (TreeN.zero_le _))

theorem lambda_le_inverse (b : TreeN) : λ₀ b ≤ r b :=
  ofQ_le_ofQ (ff_gap_adjacent_le_inv b)

theorem lambda_formula (b : TreeN) : λ₀ b = (r b*r b)*(𝟙+ -r b) := by
  change ofQ (ffGapAdjacent b) = _
  rw [c109_lam_t,ofQ_mul,ofQ_mul,ofQ_add,ofQ_one,ofQ_neg]

theorem root_factor_nonneg (b : TreeN) : 𝟘 ≤ (𝟙+ -r b)*(𝟙+ -λ₀ b) :=
  c109_mul_nonneg (c109_sub_nonneg_of_le (inverse_le_one b))
    (c109_sub_nonneg_of_le (lambda_le_one b))

theorem one_sub_le_one (v : F) (hv : 𝟘 ≤ v) : 𝟙 + -v ≤ 𝟙 := by
  have hh := TreeR.add_le_add_right (-v) hv
  rw [add_neg_cancel,zero_add] at hh
  have he := TreeR.add_le_add_left 𝟙 hh
  rw [add_zero] at he
  exact he

theorem root_factor_le_one (b : TreeN) : (𝟙+ -r b)*(𝟙+ -λ₀ b) ≤ 𝟙 := by
  have h := TreeR.mul_le_mul_of_nonneg_left (c109_sub_nonneg_of_le (inverse_le_one b))
    (one_sub_le_one (λ₀ b) (lambda_nonneg b))
  rw [mul_one] at h
  exact TreeR.le_trans h (one_sub_le_one (r b) (inverse_nonneg b))

def rootFactor (b : TreeN) : F := r84C_sqrtR ((𝟙+ -r b)*(𝟙+ -λ₀ b))

theorem root_factor_lower (b : TreeN) : (𝟙+ -r b)*(𝟙+ -λ₀ b) ≤ rootFactor b := by
  let v := (𝟙+ -r b)*(𝟙+ -λ₀ b)
  apply r67C_le_of_sq_le _ _ (r84C_sqrtR_nonneg _)
  change v*v ≤ r84C_sqrtR v * r84C_sqrtR v
  rw [r84C_sqrtR_square _ (root_factor_nonneg b)]
  have h := TreeR.mul_le_mul_of_nonneg_left (root_factor_nonneg b) (root_factor_le_one b)
  rw [mul_one] at h
  exact h

theorem chord_factor (a : Stage) : chord (carried a).value = (four*r a.arityIndex)*rootFactor a.arityIndex := by
  let b := a.arityIndex
  have hf := c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg
  have hn : 𝟘 ≤ (four*r b)*rootFactor b :=
    c109_mul_nonneg (c109_mul_nonneg hf (inverse_nonneg b))
      (r84C_sqrtR_nonneg ((𝟙+ -r b)*(𝟙+ -λ₀ b)))
  have he : chord (carried a).value * chord (carried a).value =
      ((four*r b)*rootFactor b)*((four*r b)*rootFactor b) := by
    rw [chord_closed]
    change (four*four)*(λ₀ b*(𝟙+ -λ₀ b)) = _
    rw [← r84C_idP (four*r b) (rootFactor b),← r84C_idP four (r b)]
    unfold rootFactor
    rw [r84C_sqrtR_square _ (root_factor_nonneg b)]
    rw [lambda_formula b]
    let z := PE.var o
    let l := PE.var (s o)
    let f := PE.var (s (s o))
    exact polyCheck_sound (lookup [r b,(r b*r b)*(𝟙+ -r b),four*four])
      (show polyCheck (f*((z*z*(PE.one+ -z))*(PE.one+ -l)))
        ((f*(z*z))*((PE.one+ -z)*(PE.one+ -l))) = true from by decide +kernel)
  apply TreeR.le_antisymm
  · apply r67C_le_of_sq_le _ _ hn
    rw [he]
    exact TreeR.le_refl _
  · apply r67C_le_of_sq_le _ _ (chord_nonneg _)
    rw [he]
    exact TreeR.le_refl _

theorem chord_lower (a : Stage) :
    (four*r a.arityIndex)*(𝟙+ -(r a.arityIndex+λ₀ a.arityIndex)) ≤ chord (carried a).value := by
  let b := a.arityIndex
  have hf := c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg
  have he : (𝟙+ -r b)*(𝟙+ -λ₀ b) = (𝟙+ -(r b+λ₀ b))+r b*λ₀ b := by
    let z := PE.var o
    let l := PE.var (s o)
    exact polyCheck_sound (lookup [r b,λ₀ b])
      (show polyCheck ((PE.one+ -z)*(PE.one+ -l)) ((PE.one+ -(z+l))+z*l) = true from by decide +kernel)
  have hh := TreeR.add_le_add_left (𝟙+ -(r b+λ₀ b)) (c109_mul_nonneg (inverse_nonneg b) (lambda_nonneg b))
  rw [add_zero,← he] at hh
  rw [chord_factor]
  exact TreeR.mul_le_mul_of_nonneg_left (c109_mul_nonneg hf (inverse_nonneg b))
    (TreeR.le_trans hh (root_factor_lower b))

theorem chord_error (a : Stage) :
    four*r a.arityIndex ≤ chord (carried a).value + (four+four)*(r a.arityIndex*r a.arityIndex) := by
  let b := a.arityIndex
  have hf := c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg
  have he : four*r b =
      (four*r b)*(𝟙+ -(r b+λ₀ b))+(four*r b)*(r b+λ₀ b) := by
    rw [← left_distrib,add_assoc,neg_add_cancel,add_zero,mul_one]
  have h := TreeR.mul_le_mul_of_nonneg_left (c109_mul_nonneg hf (inverse_nonneg b))
    (TreeR.add_le_add_left (r b) (lambda_le_inverse b))
  have he2 : (four*r b)*(r b+r b) = (four+four)*(r b*r b) := by
    let z := PE.var o
    let f := PE.var (s o)
    exact polyCheck_sound (lookup [r b,four])
      (show polyCheck ((f*z)*(z+z)) ((f+f)*(z*z)) = true from by decide +kernel)
  rw [he2] at h
  change four*r b ≤ _
  rw [he]
  exact TreeR.add_le_add (chord_lower a) h

def harmonic : List Stage → F
  | [] => 𝟘
  | a :: xs => r a.arityIndex + harmonic xs

theorem harmonic_upper (xs : List Stage) : totalChord (xs.map carried) ≤ four*harmonic xs := by
  induction xs with
  | nil =>
    change (𝟘 : F) ≤ four*𝟘
    rw [mul_zero]
    exact TreeR.le_refl _
  | cons a xs ih =>
    change chord (carried a).value+totalChord (xs.map carried) ≤ four*(r a.arityIndex+harmonic xs)
    rw [left_distrib]
    exact TreeR.add_le_add (chord_bound a) ih

set_option maxHeartbeats 2000000 in
theorem harmonic_lower (i : TreeN) (xs : List Stage) (h : ∀ a ∈ xs, TreeN.PathLE i a.arityIndex) :
    four*harmonic xs ≤ totalChord (xs.map carried) + ((four+four)*r i)*harmonic xs := by
  induction xs with
  | nil =>
    change four*𝟘 ≤ 𝟘+((four+four)*r i)*𝟘
    rw [mul_zero,mul_zero,zero_add]
    exact TreeR.le_refl _
  | cons a xs ih =>
    let b := a.arityIndex
    have hf := c109_mul_nonneg omegaRealTwo_nonneg omegaRealTwo_nonneg
    have hr := inverse_mono i b (h a List.mem_cons_self)
    have h1 := TreeR.mul_le_mul_of_nonneg_left (inverse_nonneg b) hr
    rw [mul_comm (r b) (r i)] at h1
    have h2 : (four+four)*(r b*r b) ≤ ((four+four)*r i)*r b := by
      rw [mul_assoc (four+four) (r i) (r b)]
      exact TreeR.mul_le_mul_of_nonneg_left (c109_add_nonneg hf hf) h1
    have h3 : four*r b ≤ chord (carried a).value + ((four+four)*r i)*r b :=
      TreeR.le_trans (chord_error a) (TreeR.add_le_add_left (chord (carried a).value) h2)
    have h4 := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change four*(r b+harmonic xs) ≤
      (chord (carried a).value+totalChord (xs.map carried)) + ((four+four)*r i)*(r b+harmonic xs)
    rw [left_distrib,left_distrib,add_add_add_comm]
    exact TreeR.add_le_add h3 h4

theorem harmonic_chord_limit (xs : TreeN → List Stage) (h : F)
    (hg : ∀ i a, a ∈ xs i → TreeN.PathLE i a.arityIndex)
    (hh : ConvergesTo (fun i => harmonic (xs i)) h) :
    ConvergesTo (fun i => totalChord ((xs i).map carried)) (four*h) := by
  have hc := TreeR.converges_mul (omegaRealConverges_constant (four : F)) hh
  have hscale := TreeR.converges_mul (omegaRealConverges_constant (four+four : F)) native_inverse_arity_converges
  rw [mul_zero] at hscale
  have herror := TreeR.converges_mul hscale hh
  rw [zero_mul] at herror
  intro k
  obtain ⟨j,hj⟩ := hc (s k)
  obtain ⟨m,hm⟩ := herror (s k)
  refine ⟨TreeN.maxN j m,fun i hi => ?_⟩
  have hs := hj i (TreeN.le_trans (TreeN.le_maxN_left j m) hi)
  have he := (hm i (TreeN.le_trans (TreeN.le_maxN_right j m) hi)).1
  rw [zero_add] at he
  constructor
  · apply TreeR.le_trans (harmonic_upper (xs i))
    apply TreeR.le_trans hs.1
    exact TreeR.add_le_add_left _ (ofQ_le_ofQ (eps_le_eps (TreeN.le_succ k)))
  · apply TreeR.le_trans hs.2
    have hl := TreeR.le_trans (harmonic_lower i (xs i) (hg i))
      (TreeR.add_le_add_left _ he)
    apply TreeR.le_trans (TreeR.add_le_add_right _ hl)
    rw [add_assoc,CNNA.NativePhaseLimit.eps_half]
    exact TreeR.le_refl _

theorem actual_harmonic_read_limit (p : OmegaNode o) (a b : TreeN → Stage)
    (xs : TreeN → List Stage) (h : F)
    (hg : ∀ i z, z ∈ xs i → TreeN.PathLE i z.arityIndex)
    (hh : ConvergesTo (fun i => harmonic (xs i)) h) :
    ∃ l, PhaseLimit (four*h) l ∧ ConvergesTo (fun i =>
      (SuccessorClock.read p (b i)
        (SuccessorClock.run p (a i) (b i) (xs i) (SuccessorClock.chart p (a i) U))).1) l :=
  actual_read_limit p a b xs (four*h) hg (harmonic_chord_limit xs h hg hh)

end CNNA.ActualAdjacentMesh
