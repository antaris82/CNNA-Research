import NativeSiblingWordDraft
import NativeRotatingOutletDraft
import Phase3_0212.CL108

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFSibling CNNA.PaperFSiblingWord CNNA.PaperFRotatingOutlet
namespace CNNA.PaperFSiblingRead

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "J" => r173RotationInv
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Y" k => Child (r248Arity k)
local notation "T" => c106Cross
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "G" => omegaHaarCompletion_neg
local notation "h₀" => c109Half

theorem chart_neg (p : N) {k : TreeN} (i j : Y k) (c : Bool) (z : C) :
    chart p i j c (cneg z) = G p (chart p i j c z) := by
  apply omegaHaarCompletion_pair_ext p
  intro t
  unfold chart c107Chart cneg
  simp only [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,mul_neg,neg_mul,neg_add]

theorem neg_unit (z : C) (hz : r173RotationUnit z) : r173RotationUnit (cneg z) := by
  change (-z.1)*(-z.1)+(-z.2)*(-z.2) = 𝟙
  rw [neg_mul_neg,neg_mul_neg]
  exact hz

theorem neg_cross (z w : C) : T z (cneg w) = cneg (T z w) := by
  unfold c106Cross
  have he : J (cneg w) = cneg (J w) := rfl
  rw [he,cmul_neg]

theorem neg_weight (z : C) : responseWeight (cneg z) = responseWeight z := by
  change (𝟙+((-z.2)*(-z.1)+(-z.1)*(-z.2)))*h₀ = _
  rw [neg_mul_neg,neg_mul_neg]
  rfl

theorem cross_self (z : C) (hz : r173RotationUnit z) : T z z = U := r173Rotation_mul_inv z hz

theorem no_odd_port (p : N) {k : TreeN} (i j : Y k) (f : H p → C)
    (hodd : ∀ X, f (G p X) = cneg (f X)) :
    ¬ (∀ z w, r173RotationUnit z → r173RotationUnit w → f (superposition p i j z w) = T z w) := by
  intro hf
  have hs : superposition p i j (cneg U) (cneg U) = G p (superposition p i j U U) := by
    unfold superposition
    rw [chart_neg,chart_neg]
    apply omegaHaarCompletion_pair_ext p
    intro t
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,
      omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
      omegaHaarCompletion_pair_add_right,neg_add]
  have hu := neg_unit U r173Rotation_one_unit
  have hh := hf (cneg U) (cneg U) hu hu
  rw [hs,hodd,hf U U r173Rotation_one_unit r173Rotation_one_unit,
    cross_self _ r173Rotation_one_unit,cross_self _ hu] at hh
  have he : -(𝟙 : F) = 𝟙 := congrArg Prod.fst hh
  have h2 := c109_half_double
  have h1 := congrArg (fun t : F => t*h₀) he
  rw [neg_mul,one_mul] at h1
  have ht := add_neg_cancel h₀
  rw [h1,h2] at ht
  have hp := TreeR.zero_lt_one (K := QStar)
  rw [ht] at hp
  exact TreeR.lt_irrefl _ hp

def contrastEnergy (u v : C) : F :=
  r173RotationNorm (c106Add u v) + -r173RotationNorm (c106Diff u v)

def polarRead (u v : C) : C :=
  (h₀*(h₀*contrastEnergy u v),h₀*(h₀*contrastEnergy u (M quadrature v)))

theorem polar_real (u v : C) : h₀*(h₀*contrastEnergy u v) = (T u v).1 := by
  unfold contrastEnergy
  rw [c108_quadrature_difference,← mul_assoc h₀ ((𝟙+𝟙)+(𝟙+𝟙)),
    left_distrib h₀ (𝟙+𝟙),left_distrib,mul_one,c109_half_double,← mul_assoc,left_distrib,mul_one,c109_half_double,one_mul]

theorem polar_cross (u v : C) : polarRead u v = T u v := by
  unfold polarRead
  rw [polar_real,polar_real]
  apply Prod.ext
  · rfl
  · change (T u (M (𝟘,𝟙) v)).1 = (T u v).2
    rw [r179Complex_i_mul]
    change u.1*(-v.2) + -(u.2*(-v.1)) = u.2*v.1+u.1*(-v.2)
    rw [mul_neg u.2,neg_neg,add_comm]

theorem calibrated_energy_contrasts (p : N) {b : TreeN} (i j : Y (s b)) (hij : i ≠ j) :
    ∃ d : F, ∀ z w n,
      let X := c107Iter (p3psWord p (cuts p i j)) (n+n) (superposition p i j z w)
      M (creal d) (polarRead (read p i j true X) (read p i j false X)) =
        outletPhase (T z w) (siblingPhase (s b)) n := by
  obtain ⟨d,hd⟩ := calibrated_orbit p i j hij
  refine ⟨d,?_⟩
  intro z w n
  dsimp only
  rw [polar_cross]
  exact hd z w n

def Quadratic (p : N) (Q : H p → F) : Prop :=
  ∀ x y, Q (D p x y) + Q (A p x y) = (Q x+Q x)+(Q y+Q y)

def Fits (p : N) {k : TreeN} (i j : Y k) (Q : H p → F) (e : F) : Prop :=
  ∀ z w, r173RotationUnit z → r173RotationUnit w →
    responseWeight (T z w) ≤ Q (superposition p i j z w)+e ∧
    Q (superposition p i j z w) ≤ responseWeight (T z w)+e

theorem quadratic_linear_energy (p q : N) (L : H p → H q)
    (ha : ∀ x y, L (A p x y) = A q (L x) (L y))
    (hn : ∀ x, L (G p x) = G q (L x)) :
    Quadratic p (fun x => E q (L x)) := by
  intro x y
  change E q (L (D p x y)) + E q (L (A p x y)) = _
  rw [omegaHaarCompletion_difference,ha,ha,hn]
  exact omegaHaarCompletion_parallelogram q (L x) (L y)

theorem quadratic_scale (p : N) (Q : H p → F) (w : F) (hq : Quadratic p Q) :
    Quadratic p (fun x => w*Q x) := by
  intro x y
  dsimp only
  rw [← left_distrib,hq,left_distrib,left_distrib,left_distrib]

private theorem half_double (x : F) : h₀*(x+x) = x := by
  rw [left_distrib,← right_distrib,c109_half_double,one_mul]

theorem separated_fit (p : N) {k : TreeN} (i j : Y k) (Q : H p → F) (e : F)
    (hq : Quadratic p Q) (hf : Fits p i j Q e) (z w : C)
    (hz : r173RotationUnit z) (hw : r173RotationUnit w) :
    let a := Q (chart p i j true z)
    let b := Q (chart p i j false w)
    responseWeight (T z w) ≤ (a+b)+e ∧ (a+b) ≤ responseWeight (T z w)+e := by
  have hm := hf z (cneg w) hz (neg_unit _ hw)
  have hp := hf z w hz hw
  have he : superposition p i j z (cneg w) = D p (chart p i j true z) (chart p i j false w) := by
    unfold superposition
    rw [chart_neg]
    rfl
  rw [neg_cross,neg_weight,he] at hm
  let a := Q (chart p i j true z)
  let b := Q (chart p i j false w)
  have hs : Q (D p (chart p i j true z) (chart p i j false w)) + Q (superposition p i j z w) =
      (a+a)+(b+b) := hq _ _
  have hl := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (TreeR.add_le_add hm.1 hp.1)
  have hr := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) (TreeR.add_le_add hm.2 hp.2)
  rw [half_double,add_add_add_comm _ e _ e,hs,left_distrib,half_double,left_distrib,half_double,half_double] at hl
  rw [hs,half_double,left_distrib,half_double,half_double] at hr
  exact ⟨hl,hr⟩

theorem axis_weight (z : C) : responseWeight (T z U) = responseWeight z := by
  have he : J U = U := by
    change ((𝟙 : F),-(𝟘 : F)) = (𝟙,𝟘)
    rw [neg_zero]
  unfold c106Cross
  rw [he,r173Rotation_mul_one]

theorem quarter_turn_weight (z : C) : responseWeight (T z quadrature) = complementaryWeight z := by
  have he : J quadrature = cneg quadrature := by
    change ((𝟘 : F),-(𝟙 : F)) = (-(𝟘 : F),-𝟙)
    rw [neg_zero]
  unfold c106Cross
  rw [he,cmul_neg,neg_weight,r173Rotation_mul_comm,(quadrature_weights _).1]

theorem uniform_error_lower (p : N) {k : TreeN} (i j : Y k) (Q : H p → F) (e : F)
    (hq : Quadratic p Q) (hf : Fits p i j Q e) : h₀ ≤ e := by
  have hs := separated_fit p i j Q e hq hf
  have hd := r173Rotation_inv_unit _ diagonal_unit
  have h1 := (hs diagonal U diagonal_unit r173Rotation_one_unit).1
  have h2 := (hs (J diagonal) quadrature hd quadrature_unit).1
  have h3 := (hs diagonal quadrature diagonal_unit quadrature_unit).2
  have h4 := (hs (J diagonal) U hd r173Rotation_one_unit).2
  obtain ⟨ha,hb,hc,hd'⟩ := diagonal_weights
  rw [axis_weight,ha] at h1
  rw [quarter_turn_weight,hd'] at h2
  rw [quarter_turn_weight,hb,zero_add] at h3
  rw [axis_weight,hc,zero_add] at h4
  have hl := TreeR.add_le_add h1 h2
  have hr := TreeR.add_le_add h3 h4
  rw [add_add_add_comm _ e _ e,add_add_add_comm (Q (chart p i j true diagonal)) (Q (chart p i j false U)),
      add_comm (Q (chart p i j false U)),add_add_add_comm (Q (chart p i j true diagonal)) (Q (chart p i j true (J diagonal)))] at hl
  have hle := TreeR.le_trans hl (TreeR.add_le_add_right (e+e) hr)
  have h5 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hle
  rw [half_double,half_double] at h5
  have h6 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) h5
  rw [mul_one,half_double] at h6
  exact h6

theorem chart_energy (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j) (c : Bool) (z : C)
    (hz : r173RotationUnit z) : E p (chart p i j c z) = gain p i j c := by
  obtain ⟨hvx,hxx⟩ := chart_gram p i j hij c
  rw [← omegaHaarCompletion_pair_self,chart,c107_chart_energy p _ _ _ _ hvx hxx]
  change gain p i j c*r173RotationNorm z = gain p i j c
  change r173RotationNorm z = 𝟙 at hz
  rw [hz,mul_one]

theorem superposition_energy (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j) (z w : C)
    (hz : r173RotationUnit z) (hw : r173RotationUnit w) :
    E p (superposition p i j z w) = gain p i j true + gain p i j false := by
  have he : B p (chart p i j true z) (chart p i j false w) = 𝟘 := by
    have hm : B p (defect p i j true) (basis p i j false) = 𝟘 := by
      rw [omegaHaarCompletion_pair_comm,basis_defect_cross]
    unfold chart c107Chart
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
      basis_cross p i j hij,basis_defect_cross,defect_cross p i j hij,hm,mul_zero,add_zero]
  have hr : B p (chart p i j false w) (chart p i j true z) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm,he]
  rw [superposition,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
    he,hr,add_zero,zero_add,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,
    chart_energy p i j hij true z hz,chart_energy p i j hij false w hw]

theorem weight_bounds (z : C) (hz : r173RotationUnit z) :
    𝟘 ≤ responseWeight z ∧ responseWeight z ≤ 𝟙 := by
  have hn := TreeR.le_of_lt c109_half_pos
  have h1 := c109_mul_nonneg (c109_mul_self_nonneg (z.1+z.2)) hn
  have h2 := c109_mul_nonneg (c109_mul_self_nonneg (z.1+ -z.2)) hn
  rw [rotating_register_weight z hz]
  refine ⟨h1,?_⟩
  have he := TreeR.add_le_add_left (((z.1+z.2)*(z.1+z.2))*h₀) h2
  rw [add_zero,register_quadratic_pythagoras] at he
  change z.1*z.1+z.2*z.2 = 𝟙 at hz
  rwa [hz] at he

theorem sharp_uniform_error (p : N) {b : TreeN} (i j : Y (s b)) (hij : i ≠ j) :
    ∃ a : F, Quadratic p (fun X => a*E p X) ∧ Fits p i j (fun X => a*E p X) h₀ := by
  let G0 := gain p i j true + gain p i j false
  have hp : 𝟘 < G0 := c109_pos_add (TreeR.le_of_lt (gain_pos p i j hij true)) (gain_pos p i j hij false)
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
  refine ⟨h₀*d,quadratic_scale p (E p) _ (omegaHaarCompletion_parallelogram p),?_⟩
  intro z w hz hw
  have ht : r173RotationUnit (T z w) :=
    r173Rotation_mul_unit z _ hz (r173Rotation_inv_unit w hw)
  obtain ⟨hl,hr⟩ := weight_bounds _ ht
  have he : h₀*d*E p (superposition p i j z w) = h₀ := by
    rw [superposition_energy p i j hij z w hz hw]
    change h₀*d*G0 = _
    rw [mul_assoc,mul_comm d G0,hd,mul_one]
  dsimp only
  rw [he,c109_half_double]
  have hh := TreeR.add_le_add_right h₀ hl
  rw [zero_add] at hh
  exact ⟨hr,hh⟩

theorem no_exact_quadratic (p : N) {k : TreeN} (i j : Y k) (Q : H p → F) (hq : Quadratic p Q) :
    ¬ (∀ z w, r173RotationUnit z → r173RotationUnit w →
       Q (superposition p i j z w) = responseWeight (T z w)) := by
  intro he
  apply TreeR.not_lt_of_le (uniform_error_lower p i j Q 𝟘 hq _) c109_half_pos
  intro z w hz hw
  rw [he z w hz hw,add_zero]
  exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩

#print axioms no_odd_port
#print axioms calibrated_energy_contrasts
#print axioms quadratic_linear_energy
#print axioms uniform_error_lower
#print axioms superposition_energy
#print axioms sharp_uniform_error
#print axioms no_exact_quadratic
end CNNA.PaperFSiblingRead
