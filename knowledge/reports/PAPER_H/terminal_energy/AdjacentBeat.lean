import Phase3_0250.CL160NativeOutletLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling
namespace CNNA.AdjacentBeat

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
def mode (u : F) : C := (sqRoot (𝟙 + -(u*u)),u)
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

theorem mode_unit (u : F) (hu : 𝟘 ≤ 𝟙 + -(u*u)) : r173RotationUnit (mode u) := by
  change sqRoot (𝟙 + -(u*u))*sqRoot (𝟙 + -(u*u)) + u*u = 𝟙
  rw [r84C_sqrtR_square _ hu,add_assoc,neg_add_cancel,add_zero]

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

private theorem arity_cancel (b : TreeN) :
    ofQ (r249P b)*contrastRoot b = 𝟙 := by
  unfold contrastRoot
  rw [← ofQ_mul,c109_Pt,ofQ_one]

theorem scale_cancel (b : TreeN) :
    scaleArity b * (contrastRoot b * contrastRoot b) = 𝟙 := by
  unfold scaleArity
  rw [ofQ_mul,r84C_idP,arity_cancel,one_mul]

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

private theorem ratio_diff (z w : C) (hw : r173RotationUnit w) :
    csub (M z (r173RotationInv w)) U = M (csub z w) (r173RotationInv w) := by
  change csub (M z (r173RotationInv w)) U = M (cadd z (cneg w)) (r173RotationInv w)
  rw [r173Rotation_mul_comm (cadd z (cneg w)),cmul_add,cmul_neg,
    r173Rotation_mul_comm (r173RotationInv w) z,r173Rotation_mul_comm (r173RotationInv w) w,
    r173Rotation_mul_inv w hw]
  rfl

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

theorem conv_mul {f g : TreeN → C} {a b : C} (hf : CConverges f a) (hg : CConverges g b) :
    CConverges (fun n => M (f n) (g n)) (M a b) :=
  ⟨TreeR.converges_add (TreeR.converges_mul hf.1 hg.1)
     (TreeR.converges_neg (TreeR.converges_mul hf.2 hg.2)),
    TreeR.converges_add (TreeR.converges_mul hf.2 hg.1) (TreeR.converges_mul hf.1 hg.2)⟩

private theorem conv_sub {f g : TreeN → C} {a b : C} (hf : CConverges f a) (hg : CConverges g b) :
    CConverges (fun n => csub (f n) (g n)) (csub a b) :=
  ⟨TreeR.converges_add hf.1 (TreeR.converges_neg hg.1),
    TreeR.converges_add hf.2 (TreeR.converges_neg hg.2)⟩

private theorem mul_sub (a b c : C) : M a (csub b c) = csub (M a b) (M a c) := by
  change M a (cadd b (cneg c)) = cadd (M a b) (cneg (M a c))
  rw [cmul_add,cmul_neg]

private theorem sub_mul (a b c : C) : M (csub a b) c = csub (M a c) (M b c) := by
  rw [r173Rotation_mul_comm (csub a b),mul_sub,r173Rotation_mul_comm c a,r173Rotation_mul_comm c b]

private theorem difference_of_squares (z : C) : M (csub z U) (cadd z U) = csub (csq z) U := by
  rw [sub_mul,cmul_add,r173Rotation_mul_comm U,r173Rotation_mul_one,r173Rotation_mul_one]
  apply Prod.ext
  · change ((csq z).1+z.1) + -(z.1+U.1) = _
    rw [neg_add,← add_assoc,add_assoc (csq z).1,add_neg_cancel,add_zero]
    rfl
  · change ((csq z).2+z.2) + -(z.2+U.2) = _
    rw [neg_add,← add_assoc,add_assoc (csq z).2,add_neg_cancel,add_zero]
    rfl

private theorem denominator_split (r : F) (z : C) :
    momentDenominator r z =
      csub (M (creal (𝟙 + -r)) (csq z)) (M (csub z U) (cadd z U)) := by
  have he : creal (𝟙 + -r) = csub U (creal r) := by
    unfold csub c106Diff r173RotationOne creal
    rw [neg_zero,zero_add]
  rw [he,sub_mul,difference_of_squares,r173Rotation_mul_comm U,r173Rotation_mul_one]
  let w := M (creal r) (csq z)
  have hc (a b c : F) : (a + -b) + -(a + -c) = c + -b := by
    rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm]
  exact Prod.ext (hc (csq z).1 w.1 U.1).symm (hc (csq z).2 w.2 U.2).symm

private theorem scaled_denominator_split (t r : F) (z : C) :
    M (creal t) (momentDenominator r z) =
      csub (M (creal (t*(𝟙 + -r))) (csq z))
        (M (M (creal t) (csub z U)) (cadd z U)) := by
  rw [denominator_split,mul_sub,← r173Rotation_mul_assoc,← creal_mul,← r173Rotation_mul_assoc]

private theorem scaled_denominator_limit (z : TreeN → C) (hz : CConverges z U)
    (hs : CConverges (fun b => M (creal (scaleArity b)) (csub (z b) U)) (𝟘,ofQ fourQ)) :
    CConverges (fun b => M (creal (scaleArity b))
      (momentDenominator (nativeOutletSurvival b) (z b))) limitD := by
  have hA : CConverges (fun b => creal (scaleArity b*(𝟙 + -nativeOutletSurvival b)))
      (creal (ofQ sixteenQ)) := ⟨native_scaled_emission_limit,K 𝟘⟩
  have hB := conv_mul hz hz
  have hC := cconverges_add z (fun _ => U) U U hz ⟨K 𝟙,K 𝟘⟩
  have hD := conv_sub (conv_mul hA hB) (conv_mul hs hC)
  have val : csub (M (creal (ofQ sixteenQ)) (M U U))
      (M (𝟘, ofQ fourQ) (cadd U U)) = limitD := by
    rw [r173Rotation_mul_one,r173Rotation_mul_one]
    apply Prod.ext
    · change ofQ sixteenQ + -(𝟘*(𝟙+𝟙) + -(ofQ fourQ*(𝟘+𝟘))) = ofQ sixteenQ
      rw [zero_add,mul_zero,zero_mul,neg_zero,add_zero,neg_zero,add_zero]
    · change (𝟘 : F) + -(ofQ fourQ*(𝟙+𝟙) + 𝟘*(𝟘+𝟘)) = -ofQ eightQ
      rw [zero_mul,add_zero,zero_add,mul_comm,← ofQ_one,← ofQ_add,← ofQ_mul]
      rfl
  rw [val] at hD
  have hf : (fun b => M (creal (scaleArity b)) (momentDenominator (nativeOutletSurvival b) (z b))) =
      fun b => csub (M (creal (scaleArity b*(𝟙 + -nativeOutletSurvival b))) (csq (z b)))
        (M (M (creal (scaleArity b)) (csub (z b) U)) (cadd (z b) U)) :=
    funext (fun b => scaled_denominator_split _ _ _)
  rw [hf]
  exact hD

def h (b : TreeN) := sqRoot (𝟙 + -contrastRoot b)
def u (b : TreeN) := contrastRoot b * h b
def w (b : TreeN) := mode (u b)
def z (b : TreeN) := M (w b) (r173RotationInv (w (s b)))
def adjacent (b : TreeN) := csq (csq (z b))
local notation "P" => fun b => ofQ (r249P b)
local notation "t" => contrastRoot
local notation "S" => scaleArity

theorem h_bound (b : TreeN) : (𝟘 : F) ≤ 𝟙 + -t b := by
    unfold contrastRoot
    rw [← ofQ_neg,← ofQ_one,← ofQ_add,← ofQ_zero]
    exact ofQ_le_ofQ (TOField.sub_nonneg_of_le (root_bounds b).2.1)

theorem u_square (b : TreeN) : u b*u b = ofQ (ffGapAdjacent b) := by
    rw [u,mul_mul_mul_comm,h,r84C_sqrtR_square _ (h_bound b),contrastRoot,c109_lam_t,
        ofQ_mul,ofQ_mul,ofQ_add,ofQ_neg,ofQ_one]

theorem u_bound (b : TreeN) : (𝟘 : F) ≤ 𝟙 + -(u b*u b) := by
    obtain ⟨hp,ht,_⟩ := root_bounds b
    have hu := TOField.sub_nonneg_of_le ht
    have hl := TOField.add_le_add_right (-c109T b) hp
    rw [zero_add,add_neg_cancel] at hl
    have he := TOField.add_le_add_left (𝟙 : QStar) hl
    rw [add_zero] at he
    have hx := TOField.mul_le_mul (TOField.mul_nonneg hp hp) (TOField.mul_le_mul hp ht hp ht) hu he
    rw [one_mul,one_mul] at hx
    rw [u_square,c109_lam_t,← ofQ_neg,← ofQ_one,← ofQ_add,← ofQ_zero]
    exact ofQ_le_ofQ (TOField.sub_nonneg_of_le hx)

theorem w_unit (b : TreeN) : r173RotationUnit (w b) := mode_unit _ (u_bound b)

theorem z_unit (b : TreeN) : r173RotationUnit (z b) :=
    r173Rotation_mul_unit _ _ (w_unit b) (r173Rotation_inv_unit _ (w_unit (s b)))

theorem adjacent_unit (b : TreeN) : r173RotationUnit (adjacent b) :=
    r173Rotation_mul_unit _ _ (r173Rotation_mul_unit _ _ (z_unit b) (z_unit b))
        (r173Rotation_mul_unit _ _ (z_unit b) (z_unit b))

theorem u_limit : Conv u 𝟘 := by
    have hu := TreeR.converges_mul contrastRoot_limit (root_limit contrastRoot_limit h_bound)
    rw [zero_mul] at hu
    exact hu

theorem w_limit : CConverges w U := mode_limit u_limit u_bound

private theorem next {f : TreeN → F} {a : F} (h : Conv f a) : Conv (fun b => f (s b)) a := by
    intro k
    obtain ⟨n,hn⟩ := h k
    exact ⟨n,fun b hb => hn _ (TreeN.le_trans hb (TreeN.le_succ b))⟩

private theorem Psucc (b : TreeN) :
        ofQ (r249P (s b)) = (𝟙 : F) + ofQ (r249P b) := by
    rw [← ofQ_one,← ofQ_add]
    rfl

theorem adjacent_scale (b : TreeN) :
        ofQ (r249P b) * t (s b) = 𝟙 + -t (s b) := by
    have hh := arity_cancel (s b)
    rw [Psucc,right_distrib,one_mul] at hh
    rw [← hh,add_comm (t (s b)),add_assoc,add_neg_cancel,add_zero]

theorem shift_square (b : TreeN) :
        S b = ((𝟙 + -t (s b))*(𝟙 + -t (s b))) * S (s b) := by
    rw [← adjacent_scale,mul_mul_mul_comm,scaleArity,ofQ_mul]
    rw [mul_assoc,mul_comm (t (s b)*t (s b)),scale_cancel,mul_one]

private theorem ratio_square_limit : Conv (fun b => (𝟙 + -t (s b))*(𝟙 + -t (s b))) 𝟙 := by
    have hx := TreeR.converges_add (K (𝟙 : F)) (TreeR.converges_neg (next contrastRoot_limit))
    rw [neg_zero,add_zero] at hx
    have hy := TreeR.converges_mul hx hx
    rw [one_mul] at hy
    exact hy

private theorem scaled_next {f : TreeN → F} {a : F}
        (ha : Conv (fun b => S b * f b) a) : Conv (fun b => S b * f (s b)) a := by
    have hh := TreeR.converges_mul ratio_square_limit (next ha)
    rw [one_mul] at hh
    have he : (fun b => S b * f (s b)) =
        (fun b => ((𝟙 + -t (s b))*(𝟙 + -t (s b)))*(S (s b)*f (s b))) := by
        funext b
        rw [← mul_assoc,← shift_square]
    rw [he]
    exact hh

theorem u_real_defect : Conv (fun b => S b*(𝟙 + -(w b).1)) c109Half := by
    apply mode_defect u_limit u_bound
    have he : (fun b => S b*(u b*u b)) = (fun b => 𝟙 + -t b) := by
        funext b
        rw [u,mul_mul_mul_comm,← mul_assoc,scale_cancel,one_mul,h,r84C_sqrtR_square _ (h_bound b)]
    rw [he]
    have hh := TreeR.converges_add (K (𝟙 : F)) (TreeR.converges_neg contrastRoot_limit)
    rw [neg_zero,add_zero] at hh
    exact hh

theorem u_imag_defect : Conv (fun b => S b*(t b + -u b)) c109Half := by
    have he : (fun b => S b*(t b + -u b)) =
            (fun b => ofQ (r249P b)*(𝟙 + -h b)) := by
        funext b
        have h1 : t b + -u b = t b * (𝟙 + -h b) := by
            rw [left_distrib,mul_one,mul_neg]
            rfl
        rw [h1,← mul_assoc,scaleArity,ofQ_mul,mul_assoc (ofQ (r249P b)) (ofQ (r249P b)),
            arity_cancel,mul_one]
    rw [he]
    apply scaled_root_limit (scale := fun b => ofQ (r249P b)) contrastRoot_limit h_bound
    rw [right_distrib,one_mul,c109_half_double]
    have h1 : (fun b => ofQ (r249P b)*t b) = (fun _ : TreeN => (𝟙 : F)) := funext arity_cancel
    rw [h1]
    exact K _

theorem t_difference (b : TreeN) : S b*(t b + -t (s b)) = 𝟙 + -t (s b) := by
    rw [scaleArity,ofQ_mul,mul_assoc,left_distrib,arity_cancel,mul_neg,adjacent_scale,
        neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add,adjacent_scale]

theorem mode_difference :
        CConverges (fun b => M (creal (S b)) (csub (w b) (w (s b)))) (𝟘,𝟙) := by
    have ha := scaled_next (f:=fun b => 𝟙 + -(w b).1) u_real_defect
    have hb := scaled_next (f:=fun b => t b + -u b) u_imag_defect
    have hc := TreeR.converges_add ha (TreeR.converges_neg u_real_defect)
    rw [add_neg_cancel] at hc
    have hd := TreeR.converges_add hb (TreeR.converges_neg u_imag_defect)
    rw [add_neg_cancel] at hd
    have he := TreeR.converges_add (K (𝟙 : F)) (TreeR.converges_neg (next contrastRoot_limit))
    rw [neg_zero,add_zero] at he
    have hf := TreeR.converges_add hd he
    rw [zero_add] at hf
    have real (a x y : F) : a*(𝟙 + -y) + -(a*(𝟙 + -x)) = a*(x + -y) := by
        rw [← mul_neg,← left_distrib,neg_add,neg_neg,add_assoc,add_left_comm (-y),← add_assoc,
            add_neg_cancel,zero_add,add_comm (-y)]
    have imag (a x y m n : F) :
            a*(n+ -y) + -(a*(m+ -x)) + a*(m+ -n) = a*(x+ -y) := by
        let A := PE.var o
        let X := PE.var (s o)
        let Y := PE.var (s (s o))
        let R := PE.var (s (s (s o)))
        let T := PE.var (s (s (s (s o))))
        exact polyCheck_sound (lookup [a,x,y,m,n]) (show polyCheck
            (A*(T+ -Y) + -(A*(R+ -X)) + A*(R+ -T)) (A*(X+ -Y)) = true from by decide +kernel)
    simp only [real] at hc
    have heq : (fun b => S b*(u b+ -u (s b))) =
            (fun b => S b*(t (s b)+ -u (s b)) + -(S b*(t b+ -u b)) + (𝟙 + -t (s b))) := by
        funext b
        rw [← t_difference,imag]
    simp only [creal_scale]
    refine ⟨hc,?_⟩
    change Conv (fun b => S b*(u b+ -u (s b))) 𝟙
    rw [heq]
    exact hf

private theorem next_mode : CConverges (fun b => w (s b)) U :=
    ⟨next w_limit.1,next w_limit.2⟩

theorem z_limit : CConverges z U := by
    have hh := complex_mul_limit w_limit (complex_inv_limit next_mode)
    rw [r173Rotation_mul_one] at hh
    exact hh

theorem z_scaled :
        CConverges (fun b => M (creal (S b)) (csub (z b) U)) (𝟘,𝟙) := by
    have hh := complex_mul_limit mode_difference (complex_inv_limit next_mode)
    rw [r173Rotation_mul_one] at hh
    have he : (fun b => M (creal (S b)) (csub (z b) U)) =
        (fun b => M (M (creal (S b)) (csub (w b) (w (s b)))) (r173RotationInv (w (s b)))) := by
        funext b
        rw [z,ratio_diff _ _ (w_unit (s b)),r173Rotation_mul_assoc]
    rw [he]
    exact hh

theorem adjacent_limit : CConverges adjacent U := square_limit (square_limit z_limit)

theorem adjacent_scaled :
        CConverges (fun b => M (creal (S b)) (csub (adjacent b) U)) (𝟘,ofQ fourQ) := by
    have hh := square_scaled (square_limit z_limit) (square_scaled z_limit z_scaled)
    have he : ofQ fourQ = ((𝟙 : F) + 𝟙) + (𝟙 + 𝟙) := by
        rw [fourQ,twoQ,ofQ_mul,ofQ_add,ofQ_one,right_distrib,one_mul]
    rw [he]
    exact hh

theorem adjacent_denominator :
        CConverges (fun b => M (creal (S b)) (momentDenominator (nativeOutletSurvival b) (adjacent b))) limitD :=
    scaled_denominator_limit adjacent adjacent_limit adjacent_scaled

open CNNA.PaperFOutletLimit

theorem adjacent_registers (N : TreeN → TreeN) (hn : LongWindow N) :
        Conv (fun b => leftSum b U (adjacent b) (N b)) ((𝟙 + limitMoment.2) * c109Half) ∧
        Conv (fun b => rightSum b U (adjacent b) (N b)) ((𝟙 + -limitMoment.2) * c109Half) :=
    diagonal_register_limit adjacent N adjacent_unit adjacent_denominator hn

theorem square_coordinates (b : TreeN) :
        csq (w b) = (-cl104C b,cl104S b) := by
    have hc : (csq (w b)).1 = -cl104C b := by
        change sqRoot (𝟙 + -(u b*u b))*sqRoot (𝟙 + -(u b*u b)) + -(u b*u b) = -cl104C b
        rw [r84C_sqrtR_square _ (u_bound b),u_square,cl104_c_lambda,right_distrib,one_mul,
            neg_add,neg_add,neg_neg,add_assoc,add_comm]
    have hn : (𝟘 : F) ≤ (csq (w b)).2 := by
        have hp := ofQ_le_ofQ (TOField.le_of_lt (c109_t_pos b))
        rw [ofQ_zero] at hp
        have hu : 𝟘 ≤ u b := c109_mul_nonneg hp (r84C_sqrtR_nonneg _)
        have hv : 𝟘 ≤ (w b).1 := r84C_sqrtR_nonneg (𝟙 + -(u b*u b))
        exact c109_add_nonneg (c109_mul_nonneg hu hv) (c109_mul_nonneg hv hu)
    have hs : (𝟘 : F) ≤ cl104S b := by
        have h1 : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one
        have hd := ofQ_le_ofQ (TOField.le_of_lt (ff_foil_adjacent_defect_pos b ⟨o,TreeN.zero_lt_succ _⟩))
        rw [ofQ_zero,ffAngleEnergyQ,ofQ_mul,ofQ_add,ofQ_one,ofQ_neg] at hd
        exact c109_mul_nonneg (c109_add_nonneg h1 h1)
            (c109_mul_nonneg (show 𝟘 ≤ ffFoilAdjacentNormalizer b from r84C_sqrtR_nonneg (ofQ (inv (ffAngleEnergyQ (ffGapAdjacent b))))) hd)
    have hu : (csq (w b)).1*(csq (w b)).1 + (csq (w b)).2*(csq (w b)).2 = 𝟙 :=
        r173Rotation_mul_unit _ _ (w_unit b) (w_unit b)
    rw [hc,neg_mul,mul_neg,neg_neg,← cl104_unit b] at hu
    refine Prod.ext hc (r83C_nonneg_square_root_unique _ (cl104S b) hn hs ?_)
    have h1 := congrArg (fun x => -(cl104C b*cl104C b) + x) hu
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at h1
    exact h1

theorem fourth_coordinates (b : TreeN) :
        csq (csq (w b)) = r173RotationInv (cl104A b,cl104Beta b) := by
    rw [square_coordinates]
    unfold csq r173RotationInv r173RotationMul cl104A cl104Beta
    simp only [neg_mul,mul_neg,neg_neg,neg_add]

private theorem sq_inverse (a : C) : csq (r173RotationInv a) = r173RotationInv (csq a) := by
    unfold csq r173RotationInv r173RotationMul
    simp only [neg_mul,mul_neg,neg_neg,neg_add]

private theorem sq_prod (a b : C) : csq (M a b) = M (csq a) (csq b) := by
    unfold csq
    rw [r173Rotation_mul_assoc,← r173Rotation_mul_assoc b a b,r173Rotation_mul_comm b a,
        r173Rotation_mul_assoc a b b,← r173Rotation_mul_assoc]

def comparison (b : TreeN) : C :=
    M (cl104A (s b),cl104Beta (s b)) (r173RotationInv (cl104A b,cl104Beta b))

theorem exact_rotor_ratio (b : TreeN) : adjacent b = comparison b := by
    rw [adjacent,z,sq_prod,sq_prod,sq_inverse,sq_inverse,fourth_coordinates,fourth_coordinates,
        r173Rotation_mul_comm]
    unfold comparison r173RotationInv
    rw [neg_neg]

theorem actual_denominator :
        CConverges (fun b => M (creal (S b)) (momentDenominator (nativeOutletSurvival b) (comparison b))) limitD := by
    rw [← funext exact_rotor_ratio]
    exact adjacent_denominator

theorem actual_registers (N : TreeN → TreeN) (hn : LongWindow N) :
        Conv (fun b => leftSum b U (comparison b) (N b)) ((𝟙 + limitMoment.2) * c109Half) ∧
        Conv (fun b => rightSum b U (comparison b) (N b)) ((𝟙 + -limitMoment.2) * c109Half) := by
    rw [← funext exact_rotor_ratio]
    exact adjacent_registers N hn

end CNNA.AdjacentBeat
