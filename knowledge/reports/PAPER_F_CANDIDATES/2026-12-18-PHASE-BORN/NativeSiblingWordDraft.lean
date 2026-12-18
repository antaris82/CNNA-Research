import NativeSiblingBeatDraft
import Phase3_0212.CL107Actual
import Phase3_0203.FoilSiblingChartEnergy

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFSibling
namespace CNNA.PaperFSiblingWord

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "P" => r240Powers
local notation "J" => r173RotationInv
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Y" k => Child (r248Arity k)
local notation "R" => omegaHaarCompletion_residual
local notation "T" => c106Cross

def normalizer (u : F) : F := u*(mode u).1

theorem normalizer_square (u : F) (hu : 𝟘 ≤ 𝟙 + -(u*u)) :
    normalizer u*normalizer u = u*u + -(u*u*(u*u)) := by
  change (u*r84C_sqrtR (𝟙 + -(u*u)))*(u*r84C_sqrtR (𝟙 + -(u*u))) = _
  rw [← r84C_idP,r84C_sqrtR_square _ hu,left_distrib,mul_one,mul_neg]

theorem normalized_word (u : F) (hu : 𝟘 ≤ 𝟙 + -(u*u)) :
    c107WordCoord 𝟙 (u*u) (normalizer u) = csq (mode u) := by
  apply Prod.ext
  · change 𝟙*(𝟙 + -((𝟙+𝟙)*(u*u))) =
      r84C_sqrtR (𝟙 + -(u*u))*r84C_sqrtR (𝟙 + -(u*u)) + -(u*u)
    rw [one_mul,r84C_sqrtR_square _ hu,right_distrib,one_mul,neg_add,add_assoc]
  · change 𝟙*((𝟙+𝟙)*(u*(mode u).1)) = u*(mode u).1+(mode u).1*u
    rw [one_mul,right_distrib,one_mul,mul_comm (mode u).1 u]

theorem power_double (q : C) (n : TreeN) : P q (n+n) = P (csq q) n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change P q (s n+s n) = P (csq q) (s n)
    rw [TreeN.succ_add,TreeN.add_succ,r240_power_succ,r240_power_succ,ih,
        r240_power_succ,← r173Rotation_mul_assoc]
    rfl

def step (k : TreeN) (contrast : Bool) : C :=
  csq (mode (if contrast then contrastRoot k else collectiveRoot k))

theorem relative_step (k : TreeN) :
    T (step k true) (step k false) = csq (ratio k) := by
  change T (M (mode (contrastRoot k)) (mode (contrastRoot k)))
    (M (mode (collectiveRoot k)) (mode (collectiveRoot k))) = _
  rw [c106_cross_separate]
  rfl

theorem relative_orbit (k n : TreeN) (z w : C) :
    T (M (P (step k true) (n+n)) z) (M (P (step k false) (n+n)) w) =
      outletPhase (T z w) (siblingPhase k) n := by
  rw [c106_cross_separate,c107_relative_power,relative_step,power_double,r173Rotation_mul_comm]
  rfl

def contrastCoeff {k : TreeN} (i t : Y k) : QStar := if t = i then 𝟙 else -𝟙

theorem contrast_sum {k : TreeN} (i j : Y k) (hij : i ≠ j) :
    sumL [i,j] (contrastCoeff i) = 𝟘 := by
  change contrastCoeff i i + (contrastCoeff i j + 𝟘) = 𝟘
  unfold contrastCoeff
  rw [ite_eq_left rfl,ite_eq_right (Ne.symm hij),add_zero,add_neg_cancel]

theorem two_nodup {k : TreeN} (i j : Y k) (hij : i ≠ j) : NodupL [i,j] := by
  refine ⟨?_,?_,True.intro⟩
  · intro hm
    rcases hm with he | he
    · exact hij he
    · exact he
  · intro hm
    exact hm

def basis (p : N) {k : TreeN} (i j : Y k) (c : Bool) : H p :=
  ffMCSiblingChart p k [i,j] (if c then contrastCoeff i else fun _ => 𝟙)

def defect (p : N) {k : TreeN} (i j : Y k) (c : Bool) : H p :=
  R p (r249Base p k) (ffMCSiblingSum p k [i,j] (basis p i j c))

def normFactor (k : TreeN) (c : Bool) : F :=
  normalizer (if c then contrastRoot k else collectiveRoot k)

def cuts (p : N) {k : TreeN} (i j : Y k) : List OmegaHaarAnchorIndex :=
  [i,j].map (ffMCSibCut p k) ++ [r249Base p k]

def chart (p : N) {k : TreeN} (i j : Y k) (c : Bool) (z : C) : H p :=
  c107Chart p (basis p i j c) (defect p i j c) (normFactor k c) z

def gain (p : N) {k : TreeN} (i j : Y k) (c : Bool) : F :=
  (normFactor k c*normFactor k c)*B p (basis p i j c) (basis p i j c)

def read (p : N) {k : TreeN} (i j : Y k) (c : Bool) (x : H p) : C :=
  (normFactor k c*B p (basis p i j c) x,B p (defect p i j c) x)

theorem lambda_square {k : TreeN} (i j : Y k) (c : Bool) :
    c107SiblingLambda k [i,j] c =
      (if c then contrastRoot k else collectiveRoot k)*(if c then contrastRoot k else collectiveRoot k) := by
  cases c
  · change ofQ (((inv (r249P k)*inv (r249P k))*inv (r249P k)) *
      (r249P k + -((𝟙+ (𝟙+𝟘)) : QStar))) = collectiveRoot k*collectiveRoot k
    rw [add_zero,collectiveRoot_square]
  · exact (contrastRoot_square k).symm

theorem lambda_bound (k : TreeN) (c : Bool) :
    𝟘 ≤ 𝟙 + -((if c then contrastRoot k else collectiveRoot k)*(if c then contrastRoot k else collectiveRoot k)) := by
  cases c
  · exact collectiveRoot_bound k
  · exact contrastRoot_bound k

theorem factor_square {k : TreeN} (i j : Y k) (c : Bool) :
    normFactor k c*normFactor k c = c107SiblingLambda k [i,j] c +
      -(c107SiblingLambda k [i,j] c*c107SiblingLambda k [i,j] c) := by
  rw [lambda_square]
  exact normalizer_square _ (lambda_bound k c)

theorem word_coord (p : N) {k : TreeN} (i j : Y k) (c : Bool) :
    c107WordCoord (ewWordParity ([i,j].map (ffMCSibCut p k)))
      (c107SiblingLambda k [i,j] c) (normFactor k c) = step k c := by
  change c107WordCoord (-(-𝟙)) _ _ = _
  rw [neg_neg,lambda_square]
  exact normalized_word _ (lambda_bound k c)

theorem actual_chart (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j) (c : Bool) (z : C) (n : TreeN) :
    c107Iter (p3psWord p (cuts p i j)) n (chart p i j c z) =
      chart p i j c (M (P (step k c) n) z) := by
  have hh := (c107_actual_word p k [i,j] (two_nodup i j hij) (contrastCoeff i) c
    (fun _ => contrast_sum i j hij) (normFactor k c) z n (factor_square i j c)).2
  rw [word_coord] at hh
  exact hh

theorem chart_gram (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j) (c : Bool) :
    B p (basis p i j c) (defect p i j c) = 𝟘 ∧
    B p (defect p i j c) (defect p i j c) = gain p i j c := by
  have hh := ff_ew_sibling_actual_list p k [i,j] (two_nodup i j hij) (contrastCoeff i) c
    (fun _ => contrast_sum i j hij)
  unfold gain
  rw [factor_square]
  exact ⟨hh.1,hh.2.1⟩

theorem chart_read (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j) (c : Bool) (z : C) :
    read p i j c (chart p i j c z) = M (creal (gain p i j c)) z := by
  obtain ⟨hvx,hxx⟩ := chart_gram p i j hij c
  have hxv : B p (defect p i j c) (basis p i j c) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm,hvx]
  rw [creal_scale]
  unfold read chart c107Chart r179ComplexScale
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    hvx,hxv,hxx,mul_zero,add_zero,zero_add]
  apply Prod.ext
  · change normFactor k c * ((normFactor k c * z.1) * B p (basis p i j c) (basis p i j c)) = gain p i j c*z.1
    unfold gain
    rw [← mul_assoc,← mul_assoc,mul_assoc (normFactor k c*normFactor k c),mul_comm z.1,← mul_assoc]
  · exact mul_comm _ _

def orbitRead (p : N) {k : TreeN} (i j : Y k) (c : Bool) (z : C) (n : TreeN) : C :=
  read p i j c (c107Iter (p3psWord p (cuts p i j)) n (chart p i j c z))

theorem scaled_cross (a b : F) (z w : C) : T (M (creal a) z) (M (creal b) w) =
    M (creal (a*b)) (T z w) := by
  rw [c106_cross_separate,creal_mul]
  have he : J (creal b) = creal b := by
    change (b,-(𝟘 : F)) = (b,𝟘)
    rw [neg_zero]
  unfold c106Cross
  rw [he]

theorem actual_word_cross (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j)
    (z w : C) (n : TreeN) :
    T (orbitRead p i j true z (n+n)) (orbitRead p i j false w (n+n)) =
      M (creal (gain p i j true*gain p i j false))
        (outletPhase (T z w) (siblingPhase k) n) := by
  unfold orbitRead
  rw [actual_chart p i j hij,actual_chart p i j hij,chart_read p i j hij,
    chart_read p i j hij,scaled_cross,relative_orbit]

theorem two_indices (k : TreeN) : ∃ i j : Y k, i ≠ j := by
  refine ⟨⟨o,TreeN.zero_lt_succ (s k)⟩,⟨TreeN.one,TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ k)⟩,?_⟩
  intro he
  have hh : o = TreeN.one := congrArg Child.idx he
  cases hh

theorem arity_gap_pos (b : TreeN) : (𝟘 : QStar) < r249P (s b) + -(𝟙+𝟙) := by
  have hp := TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ b)
  change 𝟘 < (𝟙+(𝟙+natCast (K := QStar) (s b))) + -(𝟙+𝟙)
  rw [← add_assoc,add_comm (𝟙+𝟙),add_assoc,add_neg_cancel,add_zero]
  exact hp

theorem basis_pos (p : N) {b : TreeN} (i j : Y (s b)) (hij : i ≠ j) (c : Bool) :
    𝟘 < B p (basis p i j c) (basis p i j c) := by
  have hi := TOField.inv_pos (TOField.natCast_pos (K := QStar) (TreeN.zero_lt_succ (s b)))
  rw [omegaHaarCompletion_pair_self,basis,ff_mc_sibling_chart_energy p _ _ (two_nodup i j hij),← ofQ_zero]
  apply ofQ_lt_ofQ
  cases c
  · simp only [Bool.false_eq_true,ite_false,sumL_cons,sumL_nil,add_zero,mul_one,one_mul]
    have hp := TOField.mul_pos hi (arity_gap_pos b)
    have hh := TOField.add_lt_add_of_lt_of_le hp (TOField.le_of_lt hp)
    rw [zero_add] at hh
    exact hh
  · simp only [ite_true,contrast_sum i j hij,neg_zero,add_zero]
    rw [sumL_cons,sumL_cons,sumL_nil,add_zero]
    have hii : contrastCoeff i i = 𝟙 := ite_eq_left rfl
    have hij' : contrastCoeff i j = -𝟙 := ite_eq_right (Ne.symm hij)
    rw [hii,hij',mul_one,one_mul,mul_neg,mul_one,mul_neg,neg_mul_neg,one_mul]
    have hp := TOField.mul_pos hi (c109_P_pos (s b))
    have hh := TOField.add_lt_add_of_lt_of_le hp (TOField.le_of_lt hp)
    rw [zero_add] at hh
    exact hh

theorem lambda_pos {b : TreeN} (i j : Y (s b)) (c : Bool) :
    𝟘 < c107SiblingLambda (s b) [i,j] c := by
  have hp := c109_t_pos (s b)
  rw [← ofQ_zero]
  cases c
  · change ofQ (𝟘 : QStar) < ofQ (((inv (r249P (s b))*inv (r249P (s b)))*inv (r249P (s b))) *
      (r249P (s b) + -((𝟙+ (𝟙+𝟘)) : QStar)))
    rw [add_zero]
    exact ofQ_lt_ofQ (TOField.mul_pos (TOField.mul_pos (TOField.mul_pos hp hp) hp) (arity_gap_pos b))
  · exact ofQ_lt_ofQ (TOField.mul_pos hp hp)

theorem lambda_lt_one {k : TreeN} (i j : Y k) (c : Bool) : c107SiblingLambda k [i,j] c < 𝟙 := by
  have hpos := c109_t_pos k
  have htwo := TOField.le_of_sub_nonneg (c109_one_sub_two_t k)
  have hlo := TOField.add_lt_add_left (c109T k) hpos
  rw [add_zero] at hlo
  have hlt := TOField.lt_of_lt_of_le hlo htwo
  have hsq := TOField.mul_lt_mul_of_pos_left hpos hlt
  rw [mul_one] at hsq
  have h1 := TOField.lt_trans hsq hlt
  rw [lambda_square]
  cases c
  · change collectiveRoot k*collectiveRoot k < 𝟙
    rw [collectiveRoot_factor]
    have hh := TOField.add_le_add_right (-(c109T k+c109T k))
      (c109_q_add_nonneg (TOField.le_of_lt hpos) (TOField.le_of_lt hpos))
    rw [zero_add,add_neg_cancel] at hh
    have h2 := TOField.add_le_add_left (𝟙 : QStar) hh
    rw [add_zero] at h2
    have h3 := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (TOField.mul_pos hpos hpos)) h2
    rw [mul_one] at h3
    unfold contrastRoot
    rw [← ofQ_mul,← ofQ_add,← ofQ_neg,← ofQ_one,← ofQ_add,← ofQ_mul]
    exact ofQ_lt_ofQ (TOField.lt_of_le_of_lt h3 h1)
  · change contrastRoot k*contrastRoot k < 𝟙
    rw [contrastRoot_square,← ofQ_one]
    exact ofQ_lt_ofQ h1

theorem gain_pos (p : N) {b : TreeN} (i j : Y (s b)) (hij : i ≠ j) (c : Bool) :
    𝟘 < gain p i j c := by
  unfold gain
  rw [factor_square]
  refine TreeR.mul_pos ?_ (basis_pos p i j hij c)
  have hl := TreeR.mul_lt_mul_of_pos_left (lambda_pos i j c) (lambda_lt_one i j c)
  rw [mul_one,TreeR.lt_def] at hl
  rw [TreeR.lt_def,neg_zero,add_zero]
  exact hl

local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "V" => ffMCSibV
local notation "W" => p3psWord
local notation "D" => omegaRealTwo

theorem basis_expansion (p : N) {k : TreeN} (i j : Y k) (c : Bool) :
    let f := if c then contrastCoeff i else fun _ => 𝟙
    basis p i j c = A p (S p (ofQ (f i)) (V p k i)) (S p (ofQ (f j)) (V p k j)) := by
  dsimp only
  unfold basis ffMCSiblingChart
  rw [← omegaHaarCompletion_add_zero p
    (S p (ofQ ((if c then contrastCoeff i else fun _ => 𝟙) j)) (V p k j))]
  rfl

theorem basis_cross (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j) :
    B p (basis p i j true) (basis p i j false) = 𝟘 := by
  rw [basis_expansion p i j true]
  have hi : contrastCoeff i i = 𝟙 := ite_eq_left rfl
  have hj : contrastCoeff i j = -𝟙 := ite_eq_right (Ne.symm hij)
  have he (l : Y k) (hl : InL l [i,j]) :
      B p (V p k l) (basis p i j false) =
        ofQ (inv (r249M k)*(r249P k*𝟙 + -sumL [i,j] (fun _ => 𝟙))) := by
    rw [omegaHaarCompletion_pair_comm]
    exact ff_mc_sibling_chart_gram_read p k [i,j] (two_nodup i j hij) (fun _ => 𝟙) l hl
  simp only [ite_true,hi,hj,ofQ_neg,ofQ_one,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_scale_left,he i (Or.inl rfl),he j (Or.inr (Or.inl rfl)),
    neg_mul,one_mul,add_neg_cancel]

theorem basis_defect_cross (p : N) {k : TreeN} (i j : Y k) (c d : Bool) :
    B p (basis p i j c) (defect p i j d) = 𝟘 := by
  have he (l : Y k) : B p (V p k l) (defect p i j d) = 𝟘 := by
    have hh := omegaHaarCompletion_reminimize_residual_pair_zero p (r249Base p k)
      (ffMCSiblingSum p k [i,j] (basis p i j d)) (V p k l)
    rw [r249_eval_fixed p k [] l] at hh
    exact hh
  rw [basis_expansion]
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,he,mul_zero,add_zero]

theorem word_on_basis (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j) (c : Bool) :
    W p (cuts p i j) (basis p i j c) =
      A p (S p (𝟙 + -(D*c107SiblingLambda k [i,j] c)) (basis p i j c))
        (S p D (defect p i j c)) := by
  have hh := (ff_ew_sibling_actual_list p k [i,j] (two_nodup i j hij) (contrastCoeff i) c
    (fun _ => contrast_sum i j hij)).2.2.1
  have ht : ewWordParity ([i,j].map (ffMCSibCut p k)) = 𝟙 := neg_neg _
  rw [ht,omegaHaarCompletion_scale_one] at hh
  exact hh

theorem word_isometry (p : N) {k : TreeN} (i j : Y k) (x y : H p) :
    B p (W p (cuts p i j) x) (W p (cuts p i j) y) = B p x y := by
  simp only [cuts,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
    p3psWord,List.foldl_cons,List.foldl_nil,omegaHaarCompletion_reflection_pair]

private theorem cancel_double (y : F) (hy : D*y = 𝟘) : y = 𝟘 := by
  have hh : c109Half*D = 𝟙 := by
    change c109Half*(𝟙+𝟙) = 𝟙
    rw [left_distrib,mul_one,c109_half_double]
  have he := congrArg (fun x => c109Half*x) hy
  rw [← mul_assoc,hh,one_mul,mul_zero] at he
  exact he

theorem defect_cross (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j) :
    B p (defect p i j true) (defect p i j false) = 𝟘 := by
  have hh := word_isometry p i j (basis p i j true) (basis p i j false)
  rw [word_on_basis p i j hij,word_on_basis p i j hij] at hh
  have hd : B p (defect p i j true) (basis p i j false) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm,basis_defect_cross]
  simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    basis_cross p i j hij,basis_defect_cross,hd,mul_zero,add_zero,zero_add] at hh
  exact cancel_double _ (cancel_double _ hh)

def superposition (p : N) {k : TreeN} (i j : Y k) (z w : C) : H p :=
  A p (chart p i j true z) (chart p i j false w)

theorem read_superposition (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j) (z w : C) :
    read p i j true (superposition p i j z w) = M (creal (gain p i j true)) z ∧
    read p i j false (superposition p i j z w) = M (creal (gain p i j false)) w := by
  have hb : B p (basis p i j false) (basis p i j true) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm,basis_cross p i j hij]
  have hd : B p (defect p i j false) (defect p i j true) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm,defect_cross p i j hij]
  have hm (c d : Bool) : B p (defect p i j c) (basis p i j d) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm,basis_defect_cross]
  rw [← chart_read p i j hij,← chart_read p i j hij]
  unfold superposition read chart c107Chart
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    basis_cross p i j hij,defect_cross p i j hij,basis_defect_cross,hm,hb,hd,
    mul_zero,add_zero,zero_add]
  exact ⟨True.intro,True.intro⟩

theorem word_iter_add (p : N) (cs : List OmegaHaarAnchorIndex) (n : TreeN) (x y : H p) :
    c107Iter (W p cs) n (A p x y) = A p (c107Iter (W p cs) n x) (c107Iter (W p cs) n y) := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    change W p cs (c107Iter (W p cs) n (A p x y)) =
      A p (W p cs (c107Iter (W p cs) n x)) (W p cs (c107Iter (W p cs) n y))
    rw [ih,p3ps_word_existing,r181ResponseEval_add,p3ps_word_existing,p3ps_word_existing]

def actualCross (p : N) {k : TreeN} (i j : Y k) (z w : C) (n : TreeN) : C :=
  let X := c107Iter (W p (cuts p i j)) (n+n) (superposition p i j z w)
  T (read p i j true X) (read p i j false X)

theorem actual_superposition_cross (p : N) {k : TreeN} (i j : Y k) (hij : i ≠ j) (z w : C) (n : TreeN) :
    actualCross p i j z w n = M (creal (gain p i j true*gain p i j false))
        (outletPhase (T z w) (siblingPhase k) n) := by
  have he : c107Iter (W p (cuts p i j)) (n+n) (superposition p i j z w) =
      superposition p i j (M (P (step k true) (n+n)) z) (M (P (step k false) (n+n)) w) := by
    unfold superposition
    rw [word_iter_add,actual_chart p i j hij,actual_chart p i j hij]
  unfold actualCross
  dsimp only
  rw [he,(read_superposition p i j hij _ _).1,(read_superposition p i j hij _ _).2,
    scaled_cross,relative_orbit]

theorem calibrated_orbit (p : N) {b : TreeN} (i j : Y (s b)) (hij : i ≠ j) :
    ∃ d : F, ∀ z w n, M (creal d) (actualCross p i j z w n) =
      outletPhase (T z w) (siblingPhase (s b)) n := by
  have hp := TreeR.mul_pos (gain_pos p i j hij true) (gain_pos p i j hij false)
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr hp)
  refine ⟨d,?_⟩
  intro z w n
  rw [actual_superposition_cross p i j hij,← r173Rotation_mul_assoc,← creal_mul,mul_comm d,hd]
  change M U _ = _
  rw [r173Rotation_mul_comm U,r173Rotation_mul_one]

#print axioms actual_word_cross
#print axioms gain_pos
#print axioms actual_superposition_cross
#print axioms calibrated_orbit
end CNNA.PaperFSiblingWord
