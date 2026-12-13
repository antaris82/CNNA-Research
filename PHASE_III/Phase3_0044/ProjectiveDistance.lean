import Phase3_0043.LineBestApproximation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "R" => p3hPairRealize o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "h" => p3hHermitian o b x ρ
local notation "C" => p3hPairComplexScale o b x ρ
local notation "P" => p3arLineProject o b x ρ
local notation "δ" => r73HaarSqDist o
local notation "d" => (fun A B : V => r86C_haarDist o (R A) (R B))

def p3atLineDistance (A B : V) : TreeR QStar := d B (P A B)

local notation "D" => p3atLineDistance o b x ρ

theorem p3at_norm_conj (z : r173RotationCoord) : r173RotationNorm (r173RotationInv z) = r173RotationNorm z := by
  change z.1*z.1+(-z.2)*(-z.2)=z.1*z.1+z.2*z.2
  rw [neg_mul_neg]

theorem p3at_line_distance_square (A B : V) (hu : E A A = 𝟙) :
    r173RotationNorm (h A B) + D A B * D A B = E B B := by
  change r173RotationNorm (h A B) + r86C_haarDist o (R B) (R (P A B)) * r86C_haarDist o (R B) (R (P A B)) = E B B
  rw [r86C_haarDist_square,p3as_difference_energy]
  exact p3ar_line_energy_split o b x ρ A hu B

theorem p3at_line_distance_nonneg (A B : V) : 𝟘 ≤ D A B :=
  r86C_haarDist_nonneg o _ _

theorem p3at_line_distance_best (A B : V) (hu : E A A = 𝟙) (z : r173RotationCoord) :
    D A B ≤ d B (C z A) := by
  change r86C_haarDist o (R B) (R (P A B)) ≤ r86C_haarDist o (R B) (R (C z A))
  apply (r88C_metric_sq_threshold o (R B) (R (P A B)) _ (r86C_haarDist_nonneg o (R B) (R (C z A)))).2
  rw [r86C_haarDist_square]
  exact p3as_line_best o b x ρ A B hu z

theorem p3at_line_distance_symm (A B : V) (hu : E A A = 𝟙) (hv : E B B = 𝟙) : D A B = D B A := by
  have ha := p3at_line_distance_square o b x ρ A B hu
  have hb := p3at_line_distance_square o b x ρ B A hv
  rw [hv] at ha
  rw [hu,p3h_hermitian_conjugate o b x ρ A B,p3at_norm_conj] at hb
  have hs := CRing.add_left_cancel (ha.trans hb.symm)
  exact TreeR.le_antisymm (r67C_le_of_sq_le _ _ (p3at_line_distance_nonneg o b x ρ B A) (by rw [hs] <;> exact TreeR.le_refl _))
    (r67C_le_of_sq_le _ _ (p3at_line_distance_nonneg o b x ρ A B) (by rw [← hs] <;> exact TreeR.le_refl _))

theorem p3at_line_distance_zero_iff (A B : V) (hu : E A A = 𝟙) (hv : E B B = 𝟙) :
    D A B = 𝟘 ↔ ∃ z : r173RotationCoord, r173RotationUnit z ∧ B = C z A := by
  constructor
  · intro hd
    have he := p3at_line_distance_square o b x ρ A B hu
    rw [hd,mul_zero,add_zero,hv] at he
    exact ⟨h A B,he,(p3as_dist_zero_iff o b x ρ B (P A B)).1 hd⟩
  · intro hz
    obtain ⟨z,_,he⟩ := hz
    change r86C_haarDist o (R B) (R (P A B)) = 𝟘
    rw [he]
    exact (p3as_dist_zero_iff o b x ρ (C z A) (P A (C z A))).2 (by
      unfold p3arLineProject
      rw [p3ar_line_read o b x ρ A hu])

theorem p3at_complex_distance_contraction (z : r173RotationCoord) (hz : r173RotationNorm z ≤ 𝟙) (A B : V) :
    d (C z A) (C z B) ≤ d A B := by
  change r86C_haarDist o (R (C z A)) (R (C z B)) ≤ r86C_haarDist o (R A) (R B)
  apply (r88C_metric_sq_threshold o (R (C z A)) (R (C z B)) _ (r86C_haarDist_nonneg o (R A) (R B))).2
  rw [r86C_haarDist_square,p3aq_phase_distance_scale]
  have he := TreeR.mul_le_mul_of_nonneg_left (r73_sqDist_nonneg o (R A) (R B)) hz
  rw [mul_comm (δ (R A) (R B)) (r173RotationNorm z),mul_one] at he
  exact he

theorem p3at_line_distance_triangle (A B F : V) (hu : E A A = 𝟙) (hv : E B B = 𝟙) (hw : E F F = 𝟙) :
    D A F ≤ D A B + D B F := by
  let z := h B F
  have hcontract := p3at_complex_distance_contraction o b x ρ z (p3ar_line_overlap_le_one o b x ρ B hv F hw) B (P A B)
  have hbest := p3at_line_distance_best o b x ρ A F hu (r173RotationMul z (h A B))
  have he : C z (P A B) = C (r173RotationMul z (h A B)) A := p3i_complex_action_mul o b x ρ z (h A B) A
  rw [← he] at hbest
  have htri := r87C_haarDist_triangle o (R F) (R (C z B)) (R (C z (P A B)))
  have hsum := TreeR.add_le_add_left (d F (C z B)) hcontract
  have ht := TreeR.le_trans hbest (TreeR.le_trans htri hsum)
  change D A F ≤ D B F + D A B at ht
  rw [add_comm (D B F) (D A B)] at ht
  exact ht

def p3atUnitState := {A : V // E A A = 𝟙}

local notation "S" => p3atUnitState o b x ρ

def p3atPhaseSetoid : Setoid S where
  r A B := D A.val B.val = 𝟘
  iseqv := {
    refl := fun A => (p3at_line_distance_zero_iff o b x ρ A.val A.val A.property A.property).2
      ⟨r173RotationOne,r173Rotation_one_unit,(p3i_complex_action_one o b x ρ A.val).symm⟩
    symm := fun {A B} he => by
      change D B.val A.val = 𝟘
      rw [p3at_line_distance_symm o b x ρ B.val A.val B.property A.property]
      exact he
    trans := fun {A B F} hab hbf => by
      have ht := p3at_line_distance_triangle o b x ρ A.val B.val F.val A.property B.property F.property
      change D A.val B.val = 𝟘 at hab
      change D B.val F.val = 𝟘 at hbf
      rw [hab,hbf,add_zero] at ht
      exact TreeR.le_antisymm ht (p3at_line_distance_nonneg o b x ρ A.val F.val) }

theorem p3at_distance_congr_left (A B F : S) (he : D A.val B.val = 𝟘) :
    D A.val F.val = D B.val F.val := by
  have h1 := p3at_line_distance_triangle o b x ρ A.val B.val F.val A.property B.property F.property
  have h2 := p3at_line_distance_triangle o b x ρ B.val A.val F.val B.property A.property F.property
  rw [he,zero_add] at h1
  rw [p3at_line_distance_symm o b x ρ B.val A.val B.property A.property,he,zero_add] at h2
  exact TreeR.le_antisymm h1 h2

theorem p3at_distance_congr_right (A B F : S) (he : D B.val F.val = 𝟘) :
    D A.val B.val = D A.val F.val := by
  rw [p3at_line_distance_symm o b x ρ A.val B.val A.property B.property,
    p3at_line_distance_symm o b x ρ A.val F.val A.property F.property]
  exact p3at_distance_congr_left o b x ρ B F A he

def p3atProjectiveSpace := Quotient (p3atPhaseSetoid o b x ρ)

local notation "Q" => p3atProjectiveSpace o b x ρ

def p3atRay (A : S) : Q := Quotient.mk (p3atPhaseSetoid o b x ρ) A

def p3atProjectiveDistance : Q → Q → TreeR QStar :=
  Quotient.lift (fun A : S => Quotient.lift (fun B : S => D A.val B.val)
    (fun B F he => p3at_distance_congr_right o b x ρ A B F he))
    (fun A B he => by
      funext q
      induction q using Quotient.ind with
      | _ F => exact p3at_distance_congr_left o b x ρ A B F he)

local notation "DP" => p3atProjectiveDistance o b x ρ
local notation "ray" => p3atRay o b x ρ

def p3atUnitAt (i : TreeN) : S := ⟨p3iPairUnit o b x ρ i,p3i_pair_unit_energy o b x ρ i⟩

theorem p3at_projective_nonempty : Nonempty Q := ⟨ray (p3atUnitAt o b x ρ TreeN.zero)⟩

theorem p3at_even_rays_sq (i j : TreeN) (hij : i ≠ j) :
    let A := ray (p3atUnitAt o b x ρ (p3gTwice i))
    let B := ray (p3atUnitAt o b x ρ (p3gTwice j))
    DP A B * DP A B = 𝟙 := by
  let a := p3iPairUnit o b x ρ (p3gTwice i)
  let c := p3iPairUnit o b x ρ (p3gTwice j)
  have he : p3gTwice i ≠ p3gTwice j := by
    intro eq
    have hh := congrArg (fun k => (p3gPairAddress k).1) eq
    change (p3gPairAddress (p3gTwice i)).1 = (p3gPairAddress (p3gTwice j)).1 at hh
    rw [p3g_address_even i,p3g_address_even j] at hh
    exact hij hh
  have ho : TreeN.succ (p3gTwice i) ≠ p3gTwice j := by
    intro eq
    have hh := congrArg (fun k => (p3gPairAddress k).2) eq
    change (p3gPairAddress (TreeN.succ (p3gTwice i))).2 = (p3gPairAddress (p3gTwice j)).2 at hh
    rw [p3g_address_odd,p3g_address_even] at hh
    cases hh
  have hab : h a c = (𝟘,𝟘) := by
    apply Prod.ext
    · change E a c = 𝟘
      change E (p3iPairUnit o b x ρ (p3gTwice i)) (p3iPairUnit o b x ρ (p3gTwice j)) = 𝟘
      unfold p3hPairE
      rw [p3i_pair_unit_realize,p3i_pair_unit_realize]
      exact p3f_unit_increment_pair_distinct o b (x::ρ) _ _ he
    · change E (p3hPairJ o b x ρ a) c = 𝟘
      change E (p3hPairJ o b x ρ (p3iPairUnit o b x ρ (p3gTwice i))) (p3iPairUnit o b x ρ (p3gTwice j)) = 𝟘
      rw [p3i_pair_unit_J_odd]
      unfold p3hPairE
      rw [p3i_pair_unit_realize,p3i_pair_unit_realize]
      exact p3f_unit_increment_pair_distinct o b (x::ρ) _ _ ho
  have hs := p3at_line_distance_square o b x ρ a c (p3i_pair_unit_energy o b x ρ (p3gTwice i))
  rw [hab] at hs
  change (𝟘:TreeR QStar)*𝟘+𝟘*𝟘 + D a c * D a c = E c c at hs
  simp only [zero_mul,zero_add] at hs
  change D a c * D a c = 𝟙
  exact hs.trans (p3i_pair_unit_energy o b x ρ (p3gTwice j))

theorem p3at_projective_on_reps (A B : S) : DP (ray A) (ray B) = D A.val B.val := rfl

theorem p3at_projective_nonneg (A B : Q) : 𝟘 ≤ DP A B := by
  induction A using Quotient.ind with
  | _ a =>
    induction B using Quotient.ind with
    | _ b' => exact p3at_line_distance_nonneg o b x ρ a.val b'.val

theorem p3at_projective_symm (A B : Q) : DP A B = DP B A := by
  induction A using Quotient.ind with
  | _ a =>
    induction B using Quotient.ind with
    | _ b' => exact p3at_line_distance_symm o b x ρ a.val b'.val a.property b'.property

theorem p3at_ray_eq_iff_phase (A B : S) : ray A = ray B ↔
    ∃ z : r173RotationCoord, r173RotationUnit z ∧ B.val = C z A.val := by
  constructor
  · intro he
    exact (p3at_line_distance_zero_iff o b x ρ A.val B.val A.property B.property).1 (Quotient.exact he)
  · intro he
    exact Quotient.sound ((p3at_line_distance_zero_iff o b x ρ A.val B.val A.property B.property).2 he)

theorem p3at_projective_zero_iff (A B : Q) : DP A B = 𝟘 ↔ A = B := by
  induction A using Quotient.ind with
  | _ a =>
    induction B using Quotient.ind with
    | _ b' => exact ⟨fun he => Quotient.sound he,fun he => Quotient.exact he⟩

theorem p3at_projective_triangle (A B F : Q) : DP A F ≤ DP A B + DP B F := by
  induction A using Quotient.ind with
  | _ a =>
    induction B using Quotient.ind with
    | _ b' =>
      induction F using Quotient.ind with
      | _ f => exact p3at_line_distance_triangle o b x ρ a.val b'.val f.val a.property b'.property f.property

end
end LocalStar.Rootless



#print axioms LocalStar.Rootless.p3atLineDistance
#print axioms LocalStar.Rootless.p3at_norm_conj
#print axioms LocalStar.Rootless.p3at_line_distance_square
#print axioms LocalStar.Rootless.p3at_line_distance_nonneg
#print axioms LocalStar.Rootless.p3at_line_distance_best
#print axioms LocalStar.Rootless.p3at_line_distance_symm
#print axioms LocalStar.Rootless.p3at_line_distance_zero_iff
#print axioms LocalStar.Rootless.p3at_complex_distance_contraction
#print axioms LocalStar.Rootless.p3at_line_distance_triangle
#print axioms LocalStar.Rootless.p3atUnitState
#print axioms LocalStar.Rootless.p3atPhaseSetoid
#print axioms LocalStar.Rootless.p3at_distance_congr_left
#print axioms LocalStar.Rootless.p3at_distance_congr_right
#print axioms LocalStar.Rootless.p3atProjectiveSpace
#print axioms LocalStar.Rootless.p3atRay
#print axioms LocalStar.Rootless.p3atProjectiveDistance
#print axioms LocalStar.Rootless.p3atUnitAt
#print axioms LocalStar.Rootless.p3at_projective_nonempty
#print axioms LocalStar.Rootless.p3at_even_rays_sq
#print axioms LocalStar.Rootless.p3at_projective_on_reps
#print axioms LocalStar.Rootless.p3at_projective_nonneg
#print axioms LocalStar.Rootless.p3at_projective_symm
#print axioms LocalStar.Rootless.p3at_ray_eq_iff_phase
#print axioms LocalStar.Rootless.p3at_projective_zero_iff
#print axioms LocalStar.Rootless.p3at_projective_triangle
