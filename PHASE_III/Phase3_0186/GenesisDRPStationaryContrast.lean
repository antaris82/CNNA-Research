import Phase3_0186.GenesisDRPHomometric
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "drpN4" => (TreeN.succ (TreeN.succ TreeN.two))
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut
local notation "I" => cnnaMemory_iter
local notation "Y" => ffLateralIn
local notation "U" => ffRecordMixedStep
local notation "F" => ffBufferRead

structure FFDRPSymmetricRead (p : N) where
    eval : H p → H p → R
    symm : ∀ x y, eval x y = eval y x
    add_left : ∀ x y z, eval (A p x y) z = eval x z + eval y z
    scale_left : ∀ t x y, eval (S p t x) y = t * eval x y

theorem ff_drp_symmetric_read_add_right (p : N) (q : FFDRPSymmetricRead p) (x y z : H p) :
    q.eval x (A p y z) = q.eval x y + q.eval x z := by
    rw [q.symm x, q.add_left, q.symm y x, q.symm z x]

theorem ff_drp_symmetric_read_scale_right (p : N) (q : FFDRPSymmetricRead p) (t : R) (x y : H p) :
    q.eval x (S p t y) = t * q.eval x y := by
    rw [q.symm x, q.scale_left, q.symm y x]

def ffDRPSymmetricCut (p : N) (i : OmegaHaarAnchorIndex) : FFDRPSymmetricRead p where
    eval := fun x y => B p (P p i x) (P p i y)
    symm := fun x y => omegaHaarCompletion_pair_comm p _ _
    add_left := by
        intro x y z
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_pair_add_left]
    scale_left := by
        intro t x y
        rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_pair_scale_left]

private theorem drp_stationary_step_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    U p g f (A p x y) = A p (U p g f x) (U p g f y) := by
    unfold ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) (A p x y) =
      A p (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) x)
        (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) y) from
      r247_iter_add_vec p _ _ TreeN.one x y,ff_lateral_limit_add]

private theorem drp_stationary_step_scale (p : N) (g : FFLateralSite) (f : TreeN) (t : R) (x : H p) :
    U p g f (S p t x) = S p t (U p g f x) := by
    unfold ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) (S p t x) =
      S p t (omegaHaarCompletion_responseStep p (F g.node g.arity g.out) (ffRecordForeign g f) x) from
      r247_iter_scale p _ _ TreeN.one x t,ff_lateral_limit_scale]

private theorem drp_stationary_iter_add (p : N) (g : FFLateralSite) (f n : TreeN) (x y : H p) :
    I p (U p g f) n (A p x y) = A p (I p (U p g f) n x) (I p (U p g f) n y) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change U p g f (I p (U p g f) n (A p x y)) =
          A p (U p g f (I p (U p g f) n x)) (U p g f (I p (U p g f) n y))
        rw [ih,drp_stationary_step_add]

private theorem drp_stationary_iter_scale (p : N) (g : FFLateralSite) (f n : TreeN) (t : R) (x : H p) :
    I p (U p g f) n (S p t x) = S p t (I p (U p g f) n x) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change U p g f (I p (U p g f) n (S p t x)) = S p t (U p g f (I p (U p g f) n x))
        rw [ih,drp_stationary_step_scale]

private theorem drp_stationary_iter_comm (p : N) (g : FFLateralSite) (f n : TreeN) (x : H p) :
    I p (U p g f) n (U p g f x) = I p (U p g f) (s n) x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change U p g f (I p (U p g f) n (U p g f x)) = U p g f (I p (U p g f) (s n) x)
        rw [ih]

private theorem drp_stationary_orbit (p : N) (g : FFLateralSite) (f n : TreeN) (a b : R) :
    I p (U p g f) n (ffDRPHomometricSource p g a b) =
      A p (A p (S p a (I p (U p g f) n (Y p g o))) (S p (-a) (I p (U p g f) n (Y p g i2))))
        (S p b (I p (U p g f) n (Y p g i1))) := by
    unfold ffDRPHomometricSource
    simp only [ffDRPTrain,omegaHaarCompletion_add_zero,drp_stationary_iter_add,drp_stationary_iter_scale]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_add_right,add_comm,add_left_comm]

private theorem drp_stationary_quad (p : N) (q : FFDRPSymmetricRead p) (x y : H p) (b : R) :
    q.eval (A p x (S p b y)) (A p x (S p b y)) =
      (q.eval x x + (b*b)*q.eval y y) + omegaRealTwo*(b*q.eval x y) := by
    rw [q.add_left,ff_drp_symmetric_read_add_right,ff_drp_symmetric_read_add_right,
        ff_drp_symmetric_read_scale_right,ff_drp_symmetric_read_scale_right,q.scale_left,q.scale_left,q.symm y x,
        ←mul_assoc]
    change q.eval x x + b*q.eval x y + (b*q.eval x y + (b*b)*q.eval y y) =
        q.eval x x + (b*b)*q.eval y y + (𝟙+𝟙)*(b*q.eval x y)
    rw [right_distrib,one_mul]
    simp only [add_assoc,add_comm,add_left_comm]

private theorem drp_stationary_signed_diff (p : N) (q : FFDRPSymmetricRead p) (x y : H p) (b : R) :
    q.eval (A p x (S p b y)) (A p x (S p b y)) +
      -q.eval (A p x (S p (-b) y)) (A p x (S p (-b) y)) =
        (omegaRealTwo*omegaRealTwo)*(b*q.eval x y) := by
    rw [drp_stationary_quad,drp_stationary_quad,neg_mul, mul_neg,neg_neg,neg_mul,mul_neg,
        add_sub_add_left,neg_neg, mul_assoc]
    change omegaRealTwo*(b*q.eval x y)+omegaRealTwo*(b*q.eval x y) =
        (𝟙+𝟙)*(omegaRealTwo*(b*q.eval x y))
    rw [right_distrib,one_mul]

def ffDRPStationaryDifference (p : N) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (a b : R) (n : TreeN) : R :=
    let x := I p (U p g f) n (ffDRPHomometricSource p g a b)
    let y := I p (U p g f) n (ffDRPHomometricSource p g a (-b))
    q.eval x x + -q.eval y y

def ffDRPStationaryAdjacent (p : N) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (a b : R) (n : TreeN) : R :=
    ((omegaRealTwo*omegaRealTwo)*(b*a)) *
      q.eval (I p (U p g f) n (Y p g i2)) (I p (U p g f) n (Y p g i1))

theorem ff_drp_stationary_difference_is_boundary (p : N) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (a b : R) (n : TreeN) :
    ffDRPStationaryDifference p g f q a b n =
      ffDRPStationaryAdjacent p g f q a b (s n) + -ffDRPStationaryAdjacent p g f q a b n := by
    unfold ffDRPStationaryDifference ffDRPStationaryAdjacent
    rw [drp_stationary_orbit,drp_stationary_orbit,drp_stationary_signed_diff,q.add_left,q.scale_left,q.scale_left,
        neg_mul,← mul_neg,← left_distrib,← mul_assoc,← mul_assoc,left_distrib,mul_neg,
        ← drp_stationary_iter_comm p g f n (Y p g i2),← drp_stationary_iter_comm p g f n (Y p g i1),
        (ff_drp_inlet_transport p g f i1).2,(ff_drp_inlet_transport p g f o).2,q.symm]
    simp only [mul_assoc (omegaRealTwo*omegaRealTwo) b a]

def ffDRPStationarySum (r : TreeN → R) : TreeN → TreeN → R
    | _, [] => 𝟘
    | j, _ :: ns => r j + ffDRPStationarySum r (s j) ns

private theorem drp_stationary_telescope (r : TreeN → R) (start len : TreeN) :
    ffDRPStationarySum (fun n => r (s n) + -r n) start len = r (len+start) + -r start := by
    induction len generalizing start with
    | nil => exact (add_neg_cancel _).symm
    | cons h len ih =>
        cases h
        change r (s start) + -r start + ffDRPStationarySum (fun n => r (s n) + -r n) (s start) len =
            r ((s len)+start) + -r start
        rw [ih,TreeN.succ_add,← TreeN.add_succ]
        simp only [add_assoc,add_comm,add_left_comm,add_neg_cancel,zero_add]

theorem ff_drp_stationary_sum_boundary (p : N) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (a b : R) (start len : TreeN) :
    ffDRPStationarySum (ffDRPStationaryDifference p g f q a b) start len =
      ffDRPStationaryAdjacent p g f q a b (len+start) + -ffDRPStationaryAdjacent p g f q a b start := by
    have h := funext (ff_drp_stationary_difference_is_boundary p g f q a b)
    rw [h,drp_stationary_telescope]

theorem ff_drp_stationary_sum_mono (r t : TreeN → R) (h : ∀ n, r n ≤ t n)
    (start len : TreeN) :
    ffDRPStationarySum r start len ≤ ffDRPStationarySum t start len := by
    induction len generalizing start with
    | nil => exact TreeR.le_refl _
    | cons h' len ih =>
        cases h'
        exact TreeR.add_le_add (h start) (ih (s start))

theorem ff_drp_stationary_margin_budget (p : N) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (a b eps : R) (start len : TreeN)
    (h : ∀ n, eps ≤ ffDRPStationaryDifference p g f q a b n) :
    ffDRPStationarySum (fun _ => eps) start len ≤
      ffDRPStationaryAdjacent p g f q a b (len+start) + -ffDRPStationaryAdjacent p g f q a b start := by
    rw [← ff_drp_stationary_sum_boundary]
    exact ff_drp_stationary_sum_mono _ _ h start len

def ffDRPStationaryTriplet (p : N) (z : TreeN → H p) (a b : R) (n : TreeN) : H p :=
    A p (A p (S p a (z (s (s n)))) (S p (-a) (z n))) (S p b (z (s n)))

theorem ff_drp_stationary_triplet_boundary (p : N) (q : FFDRPSymmetricRead p) (z : TreeN → H p)
    (a b : R) (start len : TreeN) :
    let t := fun n => ((omegaRealTwo*omegaRealTwo)*(b*a))*q.eval (z n) (z (s n))
    let df := fun n =>
        let xa := ffDRPStationaryTriplet p z a b n
        let xb := ffDRPStationaryTriplet p z a (-b) n
        q.eval xa xa + -q.eval xb xb
    ffDRPStationarySum df start len = t (len+start) + -t start := by
    dsimp only
    have h (n : TreeN) :
        q.eval (ffDRPStationaryTriplet p z a b n) (ffDRPStationaryTriplet p z a b n) +
          -q.eval (ffDRPStationaryTriplet p z a (-b) n) (ffDRPStationaryTriplet p z a (-b) n) =
        ((omegaRealTwo*omegaRealTwo)*(b*a))*q.eval (z (s n)) (z (s (s n))) +
          -(((omegaRealTwo*omegaRealTwo)*(b*a))*q.eval (z n) (z (s n))) := by
        unfold ffDRPStationaryTriplet
        rw [drp_stationary_signed_diff,q.add_left,q.scale_left,q.scale_left,neg_mul,← mul_neg,
            ← left_distrib,← mul_assoc,← mul_assoc,left_distrib,mul_neg,
            q.symm (z (s (s n))) (z (s n))]
        simp only [mul_assoc (omegaRealTwo*omegaRealTwo) b a]
    rw [funext h]
    exact drp_stationary_telescope
      (fun n => ((omegaRealTwo*omegaRealTwo)*(b*a))*q.eval (z n) (z (s n))) start len

theorem ff_drp_stationary_binary_has_mark (p : N) (g : FFLateralSite) (hg : g.arity = o) :
    let a := ffDRPHomometricA g i1
    let b := ffDRPHomometricB g i1
    B p (X p g i1) (ffDRPRun p g i1 drpN4 (ffDRPHomometricSource p g a b)) = 𝟘 ∧
    B p (X p g i1) (ffDRPRun p g i1 drpN4 (ffDRPHomometricSource p g a (-b))) ≠ 𝟘 := by
    dsimp only
    obtain ⟨hl,hr⟩ := ff_drp_homometric_quiet_bright p g i1 (hg ▸ TreeN.zero_le i1)
    exact ⟨hl,hr ▸ ff_drp_homometric_binary_contrast_nonzero p g hg⟩

private theorem drp_stationary_constant_sum (eps : R) (start len : TreeN) :
    ffDRPStationarySum (fun _ => eps) start len = eps * natR len := by
    induction len generalizing start with
    | nil =>
        change (𝟘 : R) = eps * ofQ (𝟘 : QStar)
        rw [ofQ_zero,mul_zero]
    | cons h n ih =>
        cases h
        change eps + ffDRPStationarySum (fun _ => eps) (s start) n = eps * natR (s n)
        rw [ih,← TreeN.add_one,natR_add,natR_one,left_distrib,mul_one,add_comm]

theorem ff_drp_stationary_no_uniform_margin (p : N) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (a b M eps : R) (start : TreeN)
    (he : (𝟘 : R) < eps)
    (hM : ∀ len, ffDRPStationaryAdjacent p g f q a b (len+start) +
      -ffDRPStationaryAdjacent p g f q a b start ≤ M) :
    ¬ (∀ n, TreeN.PathLE start n → eps ≤ ffDRPStationaryDifference p g f q a b n) := by
    intro hp
    have hm (r t : TreeN → R) (j len : TreeN) (h : ∀ k, TreeN.PathLE j k → r k ≤ t k) :
        ffDRPStationarySum r j len ≤ ffDRPStationarySum t j len := by
        induction len generalizing j with
        | nil => exact TreeR.le_refl _
        | cons i len ih =>
            cases i
            exact TreeR.add_le_add (h j (TreeN.le_refl _))
              (ih (s j) (fun k hk => h k (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) hk)))
    obtain ⟨d,hda,hdb⟩ := TreeR.exists_rat_between he
    have hd : (𝟘 : QStar) < d := TreeR.lt_of_ofQ_lt (by rw [ofQ_zero]; exact hda)
    obtain ⟨m,hm'⟩ := TreeR.archimedean M
    let j := archBound (inv d * (natCast m : QStar))
    have hj : (natCast m : QStar) ≤ d * natCast j := by
        have h := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hd)
          (le_archBound (inv d * (natCast m : QStar)))
        rw [← mul_assoc,mul_inv_cancel' (Ne.symm (TOField.ne_of_lt hd)),one_mul] at h
        exact h
    have hs := hm (fun _ => ofQ d) (ffDRPStationaryDifference p g f q a b) start j
      (fun k hk => TreeR.le_trans (TreeR.le_of_lt hdb) (hp k hk))
    rw [drp_stationary_constant_sum,ff_drp_stationary_sum_boundary] at hs
    have hb : natR m ≤ ofQ d * natR j := by
        unfold natR
        rw [← ofQ_mul]
        exact TreeR.ofQ_le_ofQ hj
    exact TreeR.not_lt_of_le (TreeR.le_trans hb (TreeR.le_trans hs (hM j))) hm'

private theorem drp_stationary_iter_pair (p : N) (g : FFLateralSite) (f n : TreeN) (x y : H p) :
    B p (I p (U p g f) n x) (I p (U p g f) n y) = B p x y := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p (U p g f (I p (U p g f) n x)) (U p g f (I p (U p g f) n y)) = B p x y
        unfold ffRecordMixedStep
        rw [ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]
        exact ih

theorem ff_drp_stationary_adjacent_orthonormal (p : N) (g : FFLateralSite) (f n : TreeN) :
    let x := I p (U p g f) n (Y p g i2)
    let y := I p (U p g f) n (Y p g i1)
    B p x x = 𝟙 ∧ B p y y = 𝟙 ∧ B p x y = 𝟘 := by
    dsimp only
    simp only [drp_stationary_iter_pair]
    have hn : i2 ≠ i1 := fun h =>
        (TreeN.lt_irrefl _) ((congrArg (fun z => TreeN.PathLT (s o) z) h).mp (TreeN.lt_succ_self _))
    let g₀ := ff_buffer_arm_gram p g.node g.arity g.inlet
    exact ⟨g₀.1 i2,g₀.1 i1,g₀.2 i2 i1 hn⟩

#print axioms LocalStar.Rootless.ff_drp_symmetric_read_add_right
#print axioms LocalStar.Rootless.ff_drp_symmetric_read_scale_right
#print axioms LocalStar.Rootless.ffDRPSymmetricCut
#print axioms LocalStar.Rootless.ff_drp_stationary_difference_is_boundary
#print axioms LocalStar.Rootless.ff_drp_stationary_sum_boundary
#print axioms LocalStar.Rootless.ff_drp_stationary_sum_mono
#print axioms LocalStar.Rootless.ff_drp_stationary_margin_budget
#print axioms LocalStar.Rootless.ff_drp_stationary_triplet_boundary
#print axioms LocalStar.Rootless.ff_drp_stationary_binary_has_mark
#print axioms LocalStar.Rootless.ff_drp_stationary_no_uniform_margin
#print axioms LocalStar.Rootless.ff_drp_stationary_adjacent_orthonormal
end LocalStar.Rootless
