import Phase3_0250.CL160NativeSamplingMoment
import Phase3_0202.FoilMultiChannelSpectrum

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling
namespace CNNA.PaperFSibling

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "sqRoot" => r84C_sqrtR
local notation "Conv" => TreeR.ConvergesTo
local notation "K" => omegaRealConverges_constant
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def contrastRoot (b : TreeN) : F := ofQ (c109T b)
def gapRoot (b : TreeN) : F := sqRoot (𝟙 + -(contrastRoot b + contrastRoot b))
def collectiveRoot (b : TreeN) : F := contrastRoot b * gapRoot b
def mode (u : F) : C := (sqRoot (𝟙 + -(u*u)),u)
def ratio (b : TreeN) : C := M (mode (contrastRoot b)) (r173RotationInv (mode (collectiveRoot b)))
def siblingPhase (b : TreeN) : C := csq (csq (ratio b))

theorem contrastRoot_square (b : TreeN) :
    contrastRoot b * contrastRoot b = ofQ (inv (r249P b)*inv (r249P b)) := (ofQ_mul _ _).symm

theorem gapRoot_bound (b : TreeN) :
    (𝟘 : F) ≤ 𝟙 + -(contrastRoot b + contrastRoot b) := by
  unfold contrastRoot
  rw [← ofQ_add,← ofQ_neg,← ofQ_one,← ofQ_add,← ofQ_zero]
  exact ofQ_le_ofQ (c109_one_sub_two_t b)

theorem gapRoot_square (b : TreeN) :
    gapRoot b * gapRoot b = 𝟙 + -(contrastRoot b + contrastRoot b) :=
  r84C_sqrtR_square _ (gapRoot_bound b)

theorem collectiveRoot_factor (b : TreeN) :
    collectiveRoot b * collectiveRoot b =
      (contrastRoot b*contrastRoot b)*(𝟙 + -(contrastRoot b+contrastRoot b)) := by
  rw [← gapRoot_square, r84C_idP]
  rfl

theorem collectiveRoot_square (b : TreeN) :
    collectiveRoot b * collectiveRoot b =
      ofQ (((inv (r249P b)*inv (r249P b))*inv (r249P b)) * (r249P b + -(𝟙+𝟙))) := by
  rw [collectiveRoot_factor,contrastRoot_square]
  unfold contrastRoot
  rw [← ofQ_add,← ofQ_neg,← ofQ_one,← ofQ_add,← ofQ_mul]
  apply congrArg ofQ
  rw [mul_assoc (inv (r249P b)*inv (r249P b)),left_distrib (inv (r249P b)) (r249P b),mul_comm (inv (r249P b)) (r249P b),
    mul_neg,left_distrib (inv (r249P b)) 𝟙,mul_one]
  change _ = _ * (r249P b * c109T b + -(c109T b + c109T b))
  rw [c109_Pt]

private theorem root_bounds (b : TreeN) :
    (𝟘 : QStar) ≤ c109T b ∧ c109T b ≤ 𝟙 ∧ 𝟘 ≤ 𝟙 + -(c109T b+c109T b) ∧
      𝟙 + -(c109T b+c109T b) ≤ 𝟙 := by
  have hp := TOField.le_of_lt (c109_t_pos b)
  have hc := c109_one_sub_two_t b
  have h2 := TOField.le_of_sub_nonneg hc
  have ht := TOField.add_le_add_left (c109T b) hp
  rw [add_zero] at ht
  have hi := TOField.add_le_add_right (-(c109T b + c109T b)) (c109_q_add_nonneg hp hp)
  rw [zero_add,add_neg_cancel] at hi
  have hr := TOField.add_le_add_left (𝟙 : QStar) hi
  rw [add_zero] at hr
  exact ⟨hp,TOField.le_trans ht h2,hc,hr⟩

theorem contrastRoot_bound (b : TreeN) :
    (𝟘 : F) ≤ 𝟙 + -(contrastRoot b*contrastRoot b) := by
  obtain ⟨hp,ht,_⟩ := root_bounds b
  have hh := TOField.mul_le_mul hp ht hp ht
  rw [one_mul] at hh
  rw [contrastRoot_square,← ofQ_neg,← ofQ_one,← ofQ_add,← ofQ_zero]
  exact ofQ_le_ofQ (TOField.sub_nonneg_of_le hh)

theorem collectiveRoot_bound (b : TreeN) :
    (𝟘 : F) ≤ 𝟙 + -(collectiveRoot b*collectiveRoot b) := by
  obtain ⟨hp,ht,hc,hr⟩ := root_bounds b
  have hh := TOField.mul_le_mul (TOField.mul_nonneg hp hp) (TOField.mul_le_mul hp ht hp ht) hc hr
  rw [one_mul,one_mul] at hh
  rw [collectiveRoot_factor]
  unfold contrastRoot
  rw [← ofQ_mul,← ofQ_add,← ofQ_neg,← ofQ_one,← ofQ_add,← ofQ_mul,← ofQ_neg,← ofQ_add,← ofQ_zero]
  exact ofQ_le_ofQ (TOField.sub_nonneg_of_le hh)

theorem mode_unit (u : F) (hu : 𝟘 ≤ 𝟙 + -(u*u)) : r173RotationUnit (mode u) := by
  change sqRoot (𝟙 + -(u*u))*sqRoot (𝟙 + -(u*u)) + u*u = 𝟙
  rw [r84C_sqrtR_square _ hu,add_assoc,neg_add_cancel,add_zero]

theorem ratio_unit (b : TreeN) : r173RotationUnit (ratio b) :=
  r173Rotation_mul_unit _ _ (mode_unit _ (contrastRoot_bound b))
    (r173Rotation_inv_unit _ (mode_unit _ (collectiveRoot_bound b)))

theorem siblingPhase_unit (b : TreeN) : r173RotationUnit (siblingPhase b) :=
  r173Rotation_mul_unit _ _ (r173Rotation_mul_unit _ _ (ratio_unit b) (ratio_unit b))
    (r173Rotation_mul_unit _ _ (ratio_unit b) (ratio_unit b))

private theorem cancel_bound {a x y : F} (ha : 𝟙 ≤ a) (hh : a*x ≤ a*y) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hl
  exact TreeR.not_lt_of_le hh (TreeR.mul_lt_mul_of_pos_left
    (TreeR.lt_of_lt_of_le TreeR.zero_lt_one ha) hl)

private theorem div_zero {f d : TreeN → F} (hd : ∀ b, 𝟙 ≤ d b)
    (hf : Conv (fun b => d b * f b) 𝟘) : Conv f 𝟘 := by
  intro k
  obtain ⟨N,hN⟩ := hf k
  refine ⟨N,?_⟩
  intro b hb
  obtain ⟨h0,h1⟩ := hN b hb
  have hp : (𝟘 : F) ≤ ofQ (eps k) := by
    rw [← ofQ_zero]
    exact ofQ_le_ofQ (TOField.le_of_lt (eps_pos k))
  have hl := TreeR.mul_le_mul_of_nonneg_left hp (hd b)
  rw [mul_one,mul_comm] at hl
  rw [zero_add] at h0
  rw [zero_add]
  constructor
  · exact cancel_bound (hd b) (TreeR.le_trans h0 hl)
  · apply cancel_bound (hd b)
    rw [mul_zero,left_distrib]
    exact TreeR.le_trans h1 (TreeR.add_le_add_left _ hl)

private theorem plus_root_lower (u : F) : 𝟙 ≤ 𝟙 + sqRoot u := by
  have hh := TreeR.add_le_add_left (𝟙 : F) (r84C_sqrtR_nonneg u)
  rwa [add_zero] at hh

private theorem root_diff (u : F) (hu : 𝟘 ≤ 𝟙 + -u) :
    (𝟙 + sqRoot (𝟙 + -u)) * (𝟙 + -sqRoot (𝟙 + -u)) = u := by
  let x := sqRoot (𝟙 + -u)
  have he : (𝟙 + x)*(𝟙 + -x) = 𝟙 + -(x*x) := by
    rw [left_distrib,mul_one,mul_neg,right_distrib,one_mul,neg_add,← add_assoc,add_assoc 𝟙 x,
        add_neg_cancel,add_zero]
  rw [he,r84C_sqrtR_square _ hu,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

private theorem root_limit {f : TreeN → F} (hf : Conv f 𝟘) (hp : ∀ b, 𝟘 ≤ 𝟙 + -f b) :
    Conv (fun b => sqRoot (𝟙 + -f b)) 𝟙 := by
  let g := fun b => sqRoot (𝟙 + -f b)
  have he : (fun b => (𝟙 + g b) * (𝟙 + -g b)) = f := funext (fun b => root_diff (f b) (hp b))
  have hh : Conv (fun b => 𝟙 + -g b) 𝟘 := by
    apply div_zero (d := fun b => 𝟙 + g b) (fun b => plus_root_lower _)
    rw [he]
    exact hf
  have ht := TreeR.converges_add (K (𝟙 : F)) (TreeR.converges_neg hh)
  simp only [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add,neg_zero,add_zero] at ht
  exact ht

private theorem scaled_root_limit {f scale : TreeN → F} (hf : Conv f 𝟘)
    (hp : ∀ b, 𝟘 ≤ 𝟙 + -f b) (L : F)
    (hl : Conv (fun b => scale b * f b) ((𝟙 + 𝟙)*L)) :
    Conv (fun b => scale b * (𝟙 + -sqRoot (𝟙 + -f b))) L := by
  let g := fun b => sqRoot (𝟙 + -f b)
  let d := fun b => 𝟙 + g b
  let x := fun b => scale b*(𝟙 + -g b)
  have hd : Conv d (𝟙 + 𝟙) := TreeR.converges_add (K (𝟙 : F)) (root_limit hf hp)
  have he : (fun b => d b*(x b + -L)) = (fun b => scale b*f b + -(d b*L)) := by
    funext b
    change d b*(scale b*(𝟙 + -g b) + -L) = _
    rw [left_distrib,mul_neg,← mul_assoc,mul_comm (d b) (scale b),mul_assoc]
    have hq : d b*(𝟙 + -g b) = f b := root_diff (f b) (hp b)
    rw [hq]
  have hx : Conv (fun b => x b + -L) 𝟘 := by
    apply div_zero (d := d) (fun b => plus_root_lower _)
    rw [he]
    have hh := TreeR.converges_add hl (TreeR.converges_neg (TreeR.converges_mul hd (K L)))
    rw [add_neg_cancel] at hh
    exact hh
  have ht := TreeR.converges_add hx (K L)
  simp only [add_assoc,neg_add_cancel,add_zero,zero_add] at ht
  exact ht

theorem contrastRoot_limit : Conv contrastRoot 𝟘 := native_inverse_arity_converges

private theorem double_limit : Conv (fun b => contrastRoot b + contrastRoot b) 𝟘 := by
  have hh := TreeR.converges_add contrastRoot_limit contrastRoot_limit
  rwa [add_zero] at hh

theorem gapRoot_limit : Conv gapRoot 𝟙 := root_limit double_limit gapRoot_bound

theorem collectiveRoot_limit : Conv collectiveRoot 𝟘 := by
  have hh := TreeR.converges_mul contrastRoot_limit gapRoot_limit
  rw [zero_mul] at hh
  exact hh

private theorem arity_cancel (b : TreeN) :
    ofQ (r249P b)*contrastRoot b = 𝟙 := by
  unfold contrastRoot
  rw [← ofQ_mul,c109_Pt,ofQ_one]

theorem scale_cancel (b : TreeN) :
    scaleArity b * (contrastRoot b * contrastRoot b) = 𝟙 := by
  unfold scaleArity
  rw [ofQ_mul,r84C_idP,arity_cancel,one_mul]

private theorem gapRoot_scaled :
    Conv (fun b => ofQ (r249P b) * (𝟙 + -gapRoot b)) 𝟙 := by
  apply scaled_root_limit (scale := fun b => ofQ (r249P b)) double_limit gapRoot_bound
  have he : (fun b => ofQ (r249P b) * (contrastRoot b + contrastRoot b)) =
      (fun _ : TreeN => (𝟙 + 𝟙 : F)*𝟙) := by
    funext b
    rw [left_distrib,arity_cancel,mul_one]
  rw [he]
  exact K _

theorem root_gap_scaled :
    Conv (fun b => scaleArity b * (contrastRoot b + -collectiveRoot b)) 𝟙 := by
  have he : (fun b => scaleArity b * (contrastRoot b + -collectiveRoot b)) =
      (fun b => ofQ (r249P b) * (𝟙 + -gapRoot b)) := by
    funext b
    have eq : contrastRoot b + -collectiveRoot b = contrastRoot b*(𝟙 + -gapRoot b) := by
      rw [left_distrib,mul_one,mul_neg]
      rfl
    rw [eq,← mul_assoc,scaleArity,ofQ_mul,mul_assoc (ofQ (r249P b)) (ofQ (r249P b)),
      arity_cancel,mul_one]
  rw [he]
  exact gapRoot_scaled

private theorem mode_limit {f : TreeN → F} (hf : Conv f 𝟘)
    (hu : ∀ b, 𝟘 ≤ 𝟙 + -(f b*f b)) : CConverges (fun b => mode (f b)) U := by
  have hh := TreeR.converges_mul hf hf
  rw [zero_mul] at hh
  exact ⟨root_limit hh hu,hf⟩

private theorem mode_defect {f : TreeN → F} (hf : Conv f 𝟘)
    (hu : ∀ b, 𝟘 ≤ 𝟙 + -(f b*f b)) (hl : Conv (fun b => scaleArity b*(f b*f b)) 𝟙) :
    Conv (fun b => scaleArity b*(𝟙 + -(mode (f b)).1)) c109Half := by
  have hh := TreeR.converges_mul hf hf
  rw [zero_mul] at hh
  apply scaled_root_limit (scale := scaleArity) hh hu
  rw [right_distrib,one_mul,c109_half_double]
  exact hl

private theorem contrast_defect :
    Conv (fun b => scaleArity b*(𝟙 + -(mode (contrastRoot b)).1)) c109Half := by
  apply mode_defect contrastRoot_limit contrastRoot_bound
  have he : (fun b => scaleArity b*(contrastRoot b*contrastRoot b)) = (fun _ : TreeN => (𝟙 : F)) :=
    funext scale_cancel
  rw [he]
  exact K _

private theorem collective_defect :
    Conv (fun b => scaleArity b*(𝟙 + -(mode (collectiveRoot b)).1)) c109Half := by
  apply mode_defect collectiveRoot_limit collectiveRoot_bound
  have he : (fun b => scaleArity b*(collectiveRoot b*collectiveRoot b)) =
      (fun b => gapRoot b*gapRoot b) := by
    funext b
    rw [collectiveRoot_factor,← mul_assoc,scale_cancel,one_mul,gapRoot_square]
  rw [he]
  have hh := TreeR.converges_mul gapRoot_limit gapRoot_limit
  rwa [one_mul] at hh

private theorem scaled_real_gap :
    Conv (fun b => scaleArity b*((mode (contrastRoot b)).1 + -(mode (collectiveRoot b)).1)) 𝟘 := by
  have hh := TreeR.converges_add collective_defect (TreeR.converges_neg contrast_defect)
  rw [add_neg_cancel] at hh
  have he (a x y : F) : a*(𝟙 + -y) + -(a*(𝟙 + -x)) = a*(x + -y) := by
    rw [← mul_neg,← left_distrib,neg_add,neg_neg,add_assoc,add_left_comm (-y),← add_assoc,
        add_neg_cancel,zero_add,add_comm (-y)]
  simp only [he] at hh
  exact hh

private theorem complex_mul_limit {f g : TreeN → C} {a b : C}
    (hf : CConverges f a) (hg : CConverges g b) :
    CConverges (fun n => M (f n) (g n)) (M a b) :=
  ⟨TreeR.converges_add (TreeR.converges_mul hf.1 hg.1)
    (TreeR.converges_neg (TreeR.converges_mul hf.2 hg.2)),
    TreeR.converges_add (TreeR.converges_mul hf.2 hg.1) (TreeR.converges_mul hf.1 hg.2)⟩

private theorem complex_inv_limit {f : TreeN → C} (hf : CConverges f U) :
    CConverges (fun n => r173RotationInv (f n)) U := by
  have hh := TreeR.converges_neg hf.2
  change Conv _ (-(𝟘 : F)) at hh
  rw [neg_zero] at hh
  exact ⟨hf.1,hh⟩

private theorem contrast_mode_limit : CConverges (fun b => mode (contrastRoot b)) U :=
  mode_limit contrastRoot_limit contrastRoot_bound

private theorem collective_mode_limit : CConverges (fun b => mode (collectiveRoot b)) U :=
  mode_limit collectiveRoot_limit collectiveRoot_bound

theorem ratio_limit : CConverges ratio U := by
  have hh := complex_mul_limit contrast_mode_limit (complex_inv_limit collective_mode_limit)
  rw [r173Rotation_mul_one] at hh
  exact hh

private theorem scaled_mode_gap :
    CConverges (fun b => M (creal (scaleArity b))
      (csub (mode (contrastRoot b)) (mode (collectiveRoot b)))) (𝟘,𝟙) := by
  simp only [creal_scale]
  exact ⟨scaled_real_gap,root_gap_scaled⟩

private theorem ratio_diff (z w : C) (hw : r173RotationUnit w) :
    csub (M z (r173RotationInv w)) U = M (csub z w) (r173RotationInv w) := by
  change csub (M z (r173RotationInv w)) U = M (cadd z (cneg w)) (r173RotationInv w)
  rw [r173Rotation_mul_comm (cadd z (cneg w)),cmul_add,cmul_neg,
    r173Rotation_mul_comm (r173RotationInv w) z,r173Rotation_mul_comm (r173RotationInv w) w,
    r173Rotation_mul_inv w hw]
  rfl

theorem ratio_scaled :
    CConverges (fun b => M (creal (scaleArity b)) (csub (ratio b) U)) (𝟘,𝟙) := by
  have hh := complex_mul_limit scaled_mode_gap (complex_inv_limit collective_mode_limit)
  rw [r173Rotation_mul_one] at hh
  have he : (fun b => M (creal (scaleArity b)) (csub (ratio b) U)) =
      (fun b => M (M (creal (scaleArity b)) (csub (mode (contrastRoot b)) (mode (collectiveRoot b))))
        (r173RotationInv (mode (collectiveRoot b)))) := by
    funext b
    rw [ratio,ratio_diff _ _ (mode_unit _ (collectiveRoot_bound b)),r173Rotation_mul_assoc]
  rw [he]
  exact hh

private theorem square_limit {f : TreeN → C} (hf : CConverges f U) :
    CConverges (fun b => csq (f b)) U := by
  have hh := complex_mul_limit hf hf
  rw [r173Rotation_mul_one] at hh
  exact hh

private theorem square_diff (z : C) :
    csub (csq z) U = M (csub z U) (cadd z U) := by
  change csub (M z z) U = M (csub z U) (cadd z U)
  rw [cmul_add,r173Rotation_mul_one]
  change csub (M z z) U = cadd (M (cadd z (cneg U)) z) (csub z U)
  rw [r173Rotation_mul_comm (cadd z (cneg U)),cmul_add,cmul_neg,r173Rotation_mul_one]
  apply Prod.ext
  · change (M z z).1 + -U.1 = (M z z).1 + -z.1 + (z.1 + -U.1)
    rw [add_assoc,← add_assoc (-z.1),neg_add_cancel,zero_add]
  · change (M z z).2 + -U.2 = (M z z).2 + -z.2 + (z.2 + -U.2)
    rw [add_assoc,← add_assoc (-z.2),neg_add_cancel,zero_add]

private theorem square_scaled {f : TreeN → C} {x : F} (hf : CConverges f U)
    (hx : CConverges (fun b => M (creal (scaleArity b)) (csub (f b) U)) (𝟘,x)) :
    CConverges (fun b => M (creal (scaleArity b)) (csub (csq (f b)) U)) (𝟘,x+x) := by
  have h1 : CConverges (fun _ => U) U := ⟨K _,K _⟩
  have h2 := cconverges_add f (fun _ => U) U U hf h1
  have hh := complex_mul_limit hx h2
  have he : M (𝟘,x) (cadd U U) = (𝟘,x+x) := by
    rw [cmul_add,r173Rotation_mul_one]
    change ((𝟘 : F) + 𝟘,x+x) = _
    rw [zero_add]
  rw [he] at hh
  simp only [square_diff,← r173Rotation_mul_assoc]
  exact hh

theorem siblingPhase_limit : CConverges siblingPhase U :=
  square_limit (square_limit ratio_limit)

theorem siblingPhase_scaled :
    CConverges (fun b => M (creal (scaleArity b)) (csub (siblingPhase b) U)) (𝟘,ofQ fourQ) := by
  have hh := square_scaled (square_limit ratio_limit) (square_scaled ratio_limit ratio_scaled)
  have he : ofQ fourQ = ((𝟙 : F) + 𝟙) + (𝟙 + 𝟙) := by
    rw [fourQ,twoQ,ofQ_mul,ofQ_add,ofQ_one,right_distrib,one_mul]
  rw [he]
  exact hh

end CNNA.PaperFSibling
