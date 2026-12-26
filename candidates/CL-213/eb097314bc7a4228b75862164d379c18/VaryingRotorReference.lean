import VaryingRotorBudget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.NativePhaseMetric
open CNNA.NativePhaseLinear CNNA.NativePhaseCayley LocalStar.Rootless.NativeChord
open CNNA.NativePhaseCompare CNNA.NativePhaseLimit CNNA.VaryingRotorBudget

namespace CNNA.VaryingRotorReference

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "P" => r240Powers
local notation "A" => c106Add
local notation "D" => c106Diff
local notation "N" => r86D_complexModulus
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "E" => (fun j => ofQ (eps (K := QStar) j))
local notation "t" => omegaRealTwo

def smallProduct (e : F) : List Rotor → C
  | [] => U
  | x :: xs => M (phase (chord x.value * e)) (smallProduct e xs)

def splitProduct (j : TreeN) : List Rotor → C
  | [] => U
  | x :: xs => M (reference (chord x.value) j) (splitProduct j xs)

def squares : List Rotor → F
  | [] => 𝟘
  | x :: xs => chord x.value * chord x.value + squares xs

theorem total_nonneg (xs : List Rotor) : 𝟘 ≤ totalChord xs := by
  induction xs with
  | nil => exact TreeR.le_refl _
  | cons x xs ih => exact c109_add_nonneg (chord_nonneg x.value) ih

theorem small_unit (e : F) (xs : List Rotor) : r173RotationUnit (smallProduct e xs) := by
  induction xs with
  | nil => exact r173Rotation_one_unit
  | cons x xs ih => exact r173Rotation_mul_unit _ _ (phase_unit _) ih

theorem split_unit (j : TreeN) (xs : List Rotor) : r173RotationUnit (splitProduct j xs) := by
  induction xs with
  | nil => exact r173Rotation_one_unit
  | cons x xs ih => exact r173Rotation_mul_unit _ _ (reference_unit _ _) ih

theorem small_chord (e : F) (he : 𝟘 ≤ e) (xs : List Rotor) :
    dist (smallProduct e xs) U ≤ totalChord xs * e := by
  induction xs with
  | nil =>
    change dist U U ≤ 𝟘 * e
    rw [dist_self,zero_mul]
    exact TreeR.le_refl _
  | cons x xs ih =>
    change dist (M (phase (chord x.value * e)) (smallProduct e xs)) U ≤
      (chord x.value + totalChord xs) * e
    apply TreeR.le_trans (dist_triangle _ (smallProduct e xs) _)
    have h := dist_mul_right (phase (chord x.value * e)) U (smallProduct e xs) (small_unit e xs)
    rw [r173Rotation_mul_comm U (smallProduct e xs), r173Rotation_mul_one] at h
    rw [h,right_distrib]
    exact TreeR.add_le_add (phase_dist _ (c109_mul_nonneg (chord_nonneg _) he)) ih

theorem product_defect_identity (z w : C) (a b : F) :
    D (M z w) (tangent (a+b)) =
      A (A (D z (tangent a)) (D w (tangent b))) (M (D z U) (D w U)) := by
  apply Prod.ext
  · change z.1*w.1 + -(z.2*w.2) + -𝟙 =
      (z.1+ -𝟙+(w.1+ -𝟙)) + ((z.1+ -𝟙)*(w.1+ -𝟙) + -((z.2+ -𝟘)*(w.2+ -𝟘)))
    let z₁ := PE.var o
    let z₂ := PE.var (s o)
    let w₁ := PE.var (s (s o))
    let w₂ := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [z.1,z.2,w.1,w.2])
      (show polyCheck (z₁*w₁ + -(z₂*w₂) + -PE.one)
        ((z₁+ -PE.one+(w₁+ -PE.one)) +
          ((z₁+ -PE.one)*(w₁+ -PE.one) + -((z₂+ -PE.zero)*(w₂+ -PE.zero)))) = true from by decide +kernel)
  · change z.2*w.1+z.1*w.2 + -(a+b) =
      (z.2+ -a+(w.2+ -b)) + ((z.2+ -𝟘)*(w.1+ -𝟙)+(z.1+ -𝟙)*(w.2+ -𝟘))
    let z₁ := PE.var o
    let z₂ := PE.var (s o)
    let w₁ := PE.var (s (s o))
    let w₂ := PE.var (s (s (s o)))
    let p := PE.var (s (s (s (s o))))
    let q := PE.var (s (s (s (s (s o)))))
    exact polyCheck_sound (lookup [z.1,z.2,w.1,w.2,a,b])
      (show polyCheck (z₂*w₁+z₁*w₂ + -(p+q))
        ((z₂+ -p+(w₂+ -q)) + ((z₂+ -PE.zero)*(w₁+ -PE.one)+(z₁+ -PE.one)*(w₂+ -PE.zero))) = true from by decide +kernel)

theorem product_defect (z w : C) (a b : F) :
    dist (M z w) (tangent (a+b)) ≤
      (dist z (tangent a)+dist w (tangent b)) + dist z U * dist w U := by
  unfold CNNA.NativePhaseMetric.dist
  rw [product_defect_identity]
  apply TreeR.le_trans (mod_add _ _)
  rw [mod_mul]
  exact TreeR.add_le_add_right _ (mod_add _ _)

theorem sum_square_bound (a b : F) (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) :
    (a*a+b*b)+a*b ≤ (a+b)*(a+b) := by
  have he : (a+b)*(a+b) = ((a*a+b*b)+a*b)+a*b := by
    let p := PE.var o
    let q := PE.var (s o)
    exact polyCheck_sound (lookup [a,b])
      (show polyCheck ((p+q)*(p+q)) (((p*p+q*q)+p*q)+p*q) = true from by decide +kernel)
  rw [he]
  have h := TreeR.add_le_add_left ((a*a+b*b)+a*b) (c109_mul_nonneg ha hb)
  rw [add_zero] at h
  exact h

theorem small_defect (e : F) (he : 𝟘 ≤ e) (xs : List Rotor) :
    dist (smallProduct e xs) (tangent (totalChord xs * e)) ≤
      (totalChord xs * e) * (totalChord xs * e) := by
  induction xs with
  | nil =>
    change dist U (tangent (𝟘 * e)) ≤ (𝟘*e)*(𝟘*e)
    rw [zero_mul,zero_mul]
    change dist U U ≤ 𝟘
    rw [dist_self]
    exact TreeR.le_refl _
  | cons x xs ih =>
    let a := chord x.value * e
    let b := totalChord xs * e
    have ha := c109_mul_nonneg (chord_nonneg x.value) he
    have hb := c109_mul_nonneg (total_nonneg xs) he
    change dist (M (phase a) (smallProduct e xs))
      (tangent ((chord x.value + totalChord xs)*e)) ≤
      ((chord x.value + totalChord xs)*e)*((chord x.value+totalChord xs)*e)
    rw [right_distrib]
    change dist (M (phase a) (smallProduct e xs)) (tangent (a+b)) ≤ (a+b)*(a+b)
    apply TreeR.le_trans (product_defect _ _ a b)
    have hm : dist (phase a) U * dist (smallProduct e xs) U ≤ a*b := by
      apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (dist_nonneg _ _) (small_chord e he xs))
      rw [mul_comm (dist (phase a) U) b,mul_comm a b]
      exact TreeR.mul_le_mul_of_nonneg_left hb (phase_dist a ha)
    apply TreeR.le_trans (TreeR.add_le_add (TreeR.add_le_add (phase_defect a ha) ih) hm)
    exact sum_square_bound a b ha hb

theorem small_phase_error (e : F) (he : 𝟘 ≤ e) (xs : List Rotor) :
    dist (smallProduct e xs) (phase (totalChord xs * e)) ≤
      (totalChord xs*e)*(totalChord xs*e) + (totalChord xs*e)*(totalChord xs*e) := by
  apply TreeR.le_trans (dist_triangle _ (tangent (totalChord xs*e)) _)
  rw [dist_symm (tangent (totalChord xs*e)) (phase (totalChord xs*e))]
  exact TreeR.add_le_add (small_defect e he xs) (phase_defect _ (c109_mul_nonneg (total_nonneg xs) he))

theorem split_power (j : TreeN) (xs : List Rotor) :
    splitProduct j xs = P (smallProduct (E j) xs) (twoPow j) := by
  induction xs with
  | nil => exact (power_one (twoPow j)).symm
  | cons x xs ih =>
    change M (reference (chord x.value) j) (splitProduct j xs) =
      P (M (phase (chord x.value*E j)) (smallProduct (E j) xs)) (twoPow j)
    rw [CNNA.PaperFNativeSampling.power_mul, ← ih]
    rfl

theorem single_split (x : Rotor) (j : TreeN) :
    dist x.value (reference (chord x.value) j) ≤ (𝟙+t)*(chord x.value*chord x.value) := by
  have he := power_phase_error (chord x.value*E j)
    (c109_mul_nonneg (chord_nonneg x.value) (eps_nonnegR j)) (twoPow j)
  rw [count_scaled] at he
  change dist (reference (chord x.value) j) (tangent (chord x.value)) ≤ _ at he
  apply TreeR.le_trans (dist_triangle _ (tangent (chord x.value)) _)
  rw [dist_symm (tangent (chord x.value)) (reference (chord x.value) j),right_distrib,one_mul]
  exact TreeR.add_le_add (chord_defect x.value x.unit x.oriented) he

theorem split_error (xs : List Rotor) (j : TreeN) :
    dist (rotorProduct xs) (splitProduct j xs) ≤ (𝟙+t)*squares xs := by
  induction xs with
  | nil =>
    change dist U U ≤ (𝟙+t)*𝟘
    rw [dist_self,mul_zero]
    exact TreeR.le_refl _
  | cons x xs ih =>
    change dist (M x.value (rotorProduct xs))
      (M (reference (chord x.value) j) (splitProduct j xs)) ≤
      (𝟙+t)*(chord x.value*chord x.value+squares xs)
    apply TreeR.le_trans (dist_triangle _ (M (reference (chord x.value) j) (rotorProduct xs)) _)
    rw [dist_mul_right _ _ _ (rotorProduct_unit xs),
      dist_mul_left _ _ _ (reference_unit _ _),left_distrib]
    exact TreeR.add_le_add (single_split x j) ih

theorem split_reference_error (xs : List Rotor) (j : TreeN) :
    dist (splitProduct j xs) (reference (totalChord xs) j) ≤
      t*(totalChord xs*totalChord xs)*E j := by
  rw [split_power]
  change dist (P (smallProduct (E j) xs) (twoPow j))
    (P (phase (totalChord xs*E j)) (twoPow j)) ≤ _
  apply TreeR.le_trans (power_dist _ _ (small_unit _ _) (phase_unit _) _)
  have he := TreeR.mul_le_mul_of_nonneg_left (count_nonneg (twoPow j))
    (small_phase_error (E j) (eps_nonnegR j) xs)
  rw [left_distrib,count_square_scaled] at he
  rw [show t = 𝟙+𝟙 from rfl,right_distrib,one_mul,right_distrib]
  exact he

theorem mesh_squares (δ : F) (xs : List Rotor) (h : meshBound δ xs) :
    squares xs ≤ δ*totalChord xs := by
  induction xs with
  | nil =>
    change (𝟘 : F) ≤ δ*𝟘
    rw [mul_zero]
    exact TreeR.le_refl _
  | cons x xs ih =>
    change chord x.value ≤ δ ∧ meshBound δ xs at h
    change chord x.value*chord x.value+squares xs ≤ δ*(chord x.value+totalChord xs)
    rw [left_distrib]
    have he := TreeR.mul_le_mul_of_nonneg_left (chord_nonneg x.value) h.1
    rw [mul_comm (chord x.value) δ] at he
    exact TreeR.add_le_add he (ih h.2)

theorem reference_approx (δ : F) (xs : List Rotor) (h : meshBound δ xs) (j : TreeN) :
    dist (rotorProduct xs) (reference (totalChord xs) j) ≤
      (𝟙+t)*(δ*totalChord xs) + t*(totalChord xs*totalChord xs)*E j := by
  apply TreeR.le_trans (dist_triangle _ (splitProduct j xs) _)
  have hp := TreeR.le_trans (split_error xs j)
    (TreeR.mul_le_mul_of_nonneg_left (c109_add_nonneg (TreeR.le_of_lt TreeR.zero_lt_one) omegaRealTwo_nonneg)
      (mesh_squares δ xs h))
  exact TreeR.add_le_add hp (split_reference_error xs j)

theorem reference_param (a b : F) (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) (j : TreeN) :
    dist (reference a j) (reference b j) ≤ absR (a+ -b)+(a*a+b*b)*E j := by
  change dist (P (phase (a*E j)) (twoPow j)) (P (phase (b*E j)) (twoPow j)) ≤ _
  apply TreeR.le_trans (power_dist _ _ (phase_unit _) (phase_unit _) _)
  let u := a*E j
  let v := b*E j
  have hu := c109_mul_nonneg ha (eps_nonnegR j)
  have hv := c109_mul_nonneg hb (eps_nonnegR j)
  have he : dist (phase u) (phase v) ≤ u*u+(absR (u+ -v)+v*v) := by
    apply TreeR.le_trans (dist_triangle _ (tangent u) _)
    have h := dist_triangle (tangent u) (tangent v) (phase v)
    rw [tangent_dist,dist_symm (tangent v) (phase v)] at h
    exact TreeR.add_le_add (phase_defect u hu) (TreeR.le_trans h (TreeR.add_le_add_left _ (phase_defect v hv)))
  have hp := TreeR.mul_le_mul_of_nonneg_left (count_nonneg (twoPow j)) he
  change count (twoPow j)*dist (phase (a*E j)) (phase (b*E j)) ≤
    count (twoPow j)*((a*E j)*(a*E j)+(absR (a*E j+ -(b*E j))+(b*E j)*(b*E j))) at hp
  rw [left_distrib,left_distrib,count_square_scaled,count_abs_scaled,count_square_scaled] at hp
  rw [add_left_comm,← right_distrib] at hp
  exact hp

theorem abs_delta_zero (f : TreeN → F) (x : F) (h : ConvergesTo f x) :
    ConvergesTo (fun i => absR (f i+ -x)) 𝟘 := by
  intro k
  obtain ⟨j,hj⟩ := h k
  refine ⟨j,fun i hi => ?_⟩
  rw [zero_add]
  exact ⟨CNNA.NativePhaseTransfer.abs_close _ _ _ (eps_nonnegR k) (hj i hi).1 (hj i hi).2,
    c109_add_nonneg (absR_nonneg _) (eps_nonnegR k)⟩

def referenceError (xs : List Rotor) (δ x : F) (j : TreeN) : F :=
    ((𝟙+t)*(δ*totalChord xs) + t*(totalChord xs*totalChord xs)*E j) +
      (absR (totalChord xs+ -x)+(totalChord xs*totalChord xs+x*x)*E j)

theorem reference_error (xs : List Rotor) (δ x : F) (hx : 𝟘 ≤ x)
    (hmesh : meshBound δ xs) (j : TreeN) :
    dist (rotorProduct xs) (reference x j) ≤ referenceError xs δ x j :=
  TreeR.le_trans (dist_triangle _ (reference (totalChord xs) j) _)
    (TreeR.add_le_add (reference_approx δ xs hmesh j) (reference_param _ _ (total_nonneg xs) hx j))

theorem reference_error_zero (xs : TreeN → List Rotor) (δ : TreeN → F) (x : F)
    (hz : ConvergesTo δ 𝟘) (hs : ConvergesTo (fun j => totalChord (xs j)) x) :
    ConvergesTo (fun j => referenceError (xs j) (δ j) x j) 𝟘 := by
  have h1 := TreeR.converges_mul hz hs
  rw [zero_mul] at h1
  have h2 := TreeR.converges_mul (omegaRealConverges_constant (𝟙+t)) h1
  rw [mul_zero] at h2
  have h3 := TreeR.converges_mul hs hs
  have h4 := TreeR.converges_mul (omegaRealConverges_constant t) h3
  have h5 := TreeR.converges_mul h4 eps_limit
  rw [mul_zero] at h5
  have h6 := TreeR.converges_add h3 (omegaRealConverges_constant (x*x))
  have h7 := TreeR.converges_mul h6 eps_limit
  rw [mul_zero] at h7
  have h8 := TreeR.converges_add h2 h5
  rw [zero_add] at h8
  have h9 := TreeR.converges_add (abs_delta_zero _ x hs) h7
  rw [zero_add] at h9
  have h10 := TreeR.converges_add h8 h9
  rw [zero_add] at h10
  exact h10

theorem varying_phase_limit (xs : TreeN → List Rotor) (δ : TreeN → F) (x l : F)
    (hx : 𝟘 ≤ x) (hmesh : ∀ i, meshBound (δ i) (xs i))
    (hz : ConvergesTo δ 𝟘) (hs : ConvergesTo (fun j => totalChord (xs j)) x)
    (hl : PhaseLimit x l) : ConvergesTo (fun j => (rotorProduct (xs j)).1) l := by
  have he := reference_error_zero xs δ x hz hs
  intro k
  obtain ⟨j,hj⟩ := he (s k)
  obtain ⟨m,hm⟩ := hl (s k)
  refine ⟨TreeN.maxN j m,fun i hi => ?_⟩
  have hd := TreeR.le_trans (reference_error (xs i) (δ i) x hx (hmesh i) i)
    ((hj i (TreeN.le_trans (TreeN.le_maxN_left j m) hi)).1)
  rw [zero_add] at hd
  have hr := hm i (TreeN.le_trans (TreeN.le_maxN_right j m) hi)
  change (reference x i).1 ≤ l+E (s k) ∧ l ≤ (reference x i).1+E (s k) at hr
  constructor
  · apply TreeR.le_trans (re_le _ _)
    apply TreeR.le_trans (TreeR.add_le_add hr.1 hd)
    rw [add_assoc,eps_half]
    exact TreeR.le_refl _
  · apply TreeR.le_trans hr.2
    have hh := TreeR.le_trans (re_ge (rotorProduct (xs i)) (reference x i))
      (TreeR.add_le_add_left _ hd)
    apply TreeR.le_trans (TreeR.add_le_add_right _ hh)
    rw [add_assoc,eps_half]
    exact TreeR.le_refl _

theorem varying_phase_exists (xs : TreeN → List Rotor) (δ : TreeN → F) (x : F)
    (hx : 𝟘 ≤ x) (hmesh : ∀ i, meshBound (δ i) (xs i))
    (hz : ConvergesTo δ 𝟘) (hs : ConvergesTo (fun j => totalChord (xs j)) x) :
    ∃ l, PhaseLimit x l ∧ ConvergesTo (fun j => (rotorProduct (xs j)).1) l := by
  obtain ⟨l,hl⟩ := phase_exists x hx
  exact ⟨l,hl,varying_phase_limit xs δ x l hx hmesh hz hs hl⟩

end CNNA.VaryingRotorReference
