import Phase3_0186.GenesisDRPStationaryContrast
open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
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
local notation "Y" => ffLateralIn
local notation "I" => cnnaMemory_iter
local notation "U" => ffRecordMixedStep
local notation "w" => omegaRealTwo

private theorem drp_reference_signed (p : N) (q : FFDRPSymmetricRead p) (x y : H p) (b : R) :
    q.eval (A p x (S p b y)) (A p x (S p b y)) +
      -q.eval (A p x (S p (-b) y)) (A p x (S p (-b) y)) =
        (w*w)*(b*q.eval x y) := by
    have quad (v : R) :
        q.eval (A p x (S p v y)) (A p x (S p v y)) =
          (q.eval x x + (v*v)*q.eval y y) + w*(v*q.eval x y) := by
        rw [q.add_left,ff_drp_symmetric_read_add_right,ff_drp_symmetric_read_add_right,
          ff_drp_symmetric_read_scale_right,ff_drp_symmetric_read_scale_right,q.scale_left,q.scale_left,q.symm y x,
          ←mul_assoc]
        change q.eval x x + v*q.eval x y + (v*q.eval x y + (v*v)*q.eval y y) =
          q.eval x x + (v*v)*q.eval y y + (𝟙+𝟙)*(v*q.eval x y)
        rw [right_distrib,one_mul]
        simp only [add_assoc,add_comm,add_left_comm]
    rw [quad,quad,neg_mul,mul_neg,neg_neg,neg_mul,mul_neg,add_sub_add_left,neg_neg,mul_assoc]
    change w*(b*q.eval x y)+w*(b*q.eval x y) = (𝟙+𝟙)*(w*(b*q.eval x y))
    rw [right_distrib,one_mul]

def ffDRPReferenceOrbit (p : N) (g : FFLateralSite) (f n : TreeN) : H p :=
    I p (U p g f) n (Y p g i2)

private theorem drp_reference_move_inlet (p : N) (g : FFLateralSite) (f n j : TreeN) :
    I p (U p g f) n (Y p g (n+j)) = Y p g j := by
    induction n generalizing j with
    | nil => rfl
    | cons h n ih =>
        cases h
        change U p g f (I p (U p g f) n (Y p g ((s n)+j))) = Y p g j
        rw [TreeN.succ_add,← TreeN.add_succ,ih (s j),(ff_drp_inlet_transport p g f j).2]

private theorem drp_reference_iter_pair (p : N) (g : FFLateralSite) (f n : TreeN) (x y : H p) :
    B p (I p (U p g f) n x) (I p (U p g f) n y) = B p x y := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p (U p g f (I p (U p g f) n x)) (U p g f (I p (U p g f) n y)) = B p x y
        unfold ffRecordMixedStep
        rw [ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]
        exact ih

private theorem drp_reference_iter_add_time (p : N) (g : FFLateralSite) (f n j : TreeN) (x : H p) :
    I p (U p g f) (n+j) x = I p (U p g f) n (I p (U p g f) j x) := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        rw [show (UnitChild.only :: n) + j = s (n+j) from TreeN.succ_add n j]
        change U p g f (I p (U p g f) (n+j) x) = U p g f (I p (U p g f) n (I p (U p g f) j x))
        rw [ih]

theorem ff_drp_reference_orbit_unit (p : N) (g : FFLateralSite) (f n : TreeN) :
    B p (ffDRPReferenceOrbit p g f n) (ffDRPReferenceOrbit p g f n) = 𝟙 := by
    unfold ffDRPReferenceOrbit
    rw [drp_reference_iter_pair]
    exact (ff_buffer_arm_gram p g.node g.arity g.inlet).1 i2

theorem ff_drp_reference_orbit_orthogonal (p : N) (g : FFLateralSite) (f j k : TreeN) :
    B p (ffDRPReferenceOrbit p g f ((s k)+j)) (ffDRPReferenceOrbit p g f j) = 𝟘 := by
    unfold ffDRPReferenceOrbit
    rw [TreeN.add_comm (s k) j,drp_reference_iter_add_time,drp_reference_iter_pair]
    calc
        B p (I p (U p g f) (s k) (Y p g i2)) (Y p g i2) =
          B p (I p (U p g f) (s k) (Y p g i2)) (I p (U p g f) (s k) (Y p g ((s k)+i2))) :=
            congrArg (B p (I p (U p g f) (s k) (Y p g i2))) (drp_reference_move_inlet p g f (s k) i2).symm
        _ = B p (Y p g i2) (Y p g ((s k)+i2)) := drp_reference_iter_pair p g f (s k) _ _
        _ = 𝟘 := by
            apply (ff_buffer_arm_gram p g.node g.arity g.inlet).2
            intro he
            have hh : TreeN.PathLT i2 ((s k)+i2) := by
                rw [TreeN.add_comm (s k) i2]
                exact TreeN.lt_add_succ _ _
            exact TreeN.lt_irrefl _ (he.symm ▸ hh)

def ffDRPReferenceTriplet (p : N) (z : TreeN → H p) (r : H p)
    (a b : R) (n : TreeN) : H p :=
    A p (A p (A p (S p a (z (s (s n)))) (S p (-a) (z n))) r) (S p b (z (s n)))

def ffDRPReferenceDifference (p : N) (q : FFDRPSymmetricRead p)
    (z : TreeN → H p) (r : H p) (a b : R) (n : TreeN) : R :=
    let x := ffDRPReferenceTriplet p z r a b n
    let y := ffDRPReferenceTriplet p z r a (-b) n
    q.eval x x + -q.eval y y

theorem ff_drp_reference_difference_split (p : N) (q : FFDRPSymmetricRead p)
    (z : TreeN → H p) (r : H p) (a b : R) (n : TreeN) :
    let t := fun j => ((w*w)*(b*a))*q.eval (z j) (z (s j))
    ffDRPReferenceDifference p q z r a b n =
      (t (s n) + -t n) + ((w*w)*b)*q.eval r (z (s n)) := by
    unfold ffDRPReferenceDifference ffDRPReferenceTriplet
    dsimp only
    rw [drp_reference_signed,q.add_left,q.add_left,q.scale_left,q.scale_left,
      q.symm (z (s (s n))) (z (s n)),neg_mul]
    simp only [left_distrib,← mul_assoc,mul_neg]

def ffDRPReferenceVectorSum (p : N) (z : TreeN → H p) : TreeN → TreeN → H p
    | _, [] => Z p
    | j, _ :: ns => A p (z (s j)) (ffDRPReferenceVectorSum p z (s j) ns)

private theorem drp_reference_zero (p : N) (q : FFDRPSymmetricRead p) (x : H p) :
    q.eval x (Z p) = 𝟘 := by
    rw [← omegaHaarCompletion_scale_zero p x,ff_drp_symmetric_read_scale_right,zero_mul]

theorem ff_drp_reference_sum (p : N) (q : FFDRPSymmetricRead p)
    (z : TreeN → H p) (r : H p) (a b : R) (start len : TreeN) :
    let t := fun j => ((w*w)*(b*a))*q.eval (z j) (z (s j))
    ffDRPStationarySum (ffDRPReferenceDifference p q z r a b) start len =
      (t (len+start) + -t start) + ((w*w)*b)*q.eval r (ffDRPReferenceVectorSum p z start len) := by
    dsimp only
    let t := fun j => ((w*w)*(b*a))*q.eval (z j) (z (s j))
    change ffDRPStationarySum (ffDRPReferenceDifference p q z r a b) start len =
      (t (len+start) + -t start) + ((w*w)*b)*q.eval r (ffDRPReferenceVectorSum p z start len)
    induction len generalizing start with
    | nil =>
        change (𝟘 : R) = (t start + -t start)+((w*w)*b)*q.eval r (Z p)
        rw [drp_reference_zero,mul_zero,add_neg_cancel,zero_add]
    | cons h len ih =>
        cases h
        change ffDRPReferenceDifference p q z r a b start +
          ffDRPStationarySum (ffDRPReferenceDifference p q z r a b) (s start) len =
          (t ((s len)+start) + -t start) + ((w*w)*b)*q.eval r
            (A p (z (s start)) (ffDRPReferenceVectorSum p z (s start) len))
        rw [ff_drp_reference_difference_split,ih,TreeN.succ_add,← TreeN.add_succ,
            ff_drp_symmetric_read_add_right,left_distrib]
        change (t (s start)+ -t start + ((w*w)*b)*q.eval r (z (s start))) +
          (t (len+s start)+ -t (s start) + ((w*w)*b)*q.eval r (ffDRPReferenceVectorSum p z (s start) len)) =
          t (len+s start)+ -t start + (((w*w)*b)*q.eval r (z (s start)) +
            ((w*w)*b)*q.eval r (ffDRPReferenceVectorSum p z (s start) len))
        simp only [add_assoc,add_comm,add_left_comm]
        rw [← add_assoc (t (s start)) (-(t (s start))),add_neg_cancel,zero_add]

private theorem drp_reference_sum_dark (p : N) (g : FFLateralSite) (f m j n : TreeN)
    (hj : TreeN.PathLE m j) :
    B p (ffDRPReferenceOrbit p g f m)
      (ffDRPReferenceVectorSum p (ffDRPReferenceOrbit p g f) j n) = 𝟘 := by
    induction n generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons h n ih =>
        cases h
        have hl : TreeN.PathLT m (s j) := TreeN.lt_succ_of_le hj
        have hb : B p (ffDRPReferenceOrbit p g f m) (ffDRPReferenceOrbit p g f (s j)) = 𝟘 := by
            obtain ⟨k,hk⟩ := TreeN.exists_of_lt hl
            have hh : s j = (s k)+m := hk.trans (TreeN.add_comm m (s k))
            rw [omegaHaarCompletion_pair_comm,hh,ff_drp_reference_orbit_orthogonal]
        rw [ffDRPReferenceVectorSum,omegaHaarCompletion_pair_add_right,hb,
            ih (s j) (TreeN.le_of_lt hl),zero_add]

theorem ff_drp_reference_sum_energy (p : N) (g : FFLateralSite) (f j n : TreeN) :
    let x := ffDRPReferenceVectorSum p (ffDRPReferenceOrbit p g f) j n
    B p x x = natR n := by
    dsimp only
    induction n generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_left p _
    | cons h n ih =>
        cases h
        let z := ffDRPReferenceOrbit p g f (s j)
        let x := ffDRPReferenceVectorSum p (ffDRPReferenceOrbit p g f) (s j) n
        have hd : B p z x = 𝟘 := drp_reference_sum_dark p g f (s j) (s j) n (TreeN.le_refl _)
        change B p (A p z x) (A p z x) = natR (s n)
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p x z,hd,
            show B p z z = 𝟙 from ff_drp_reference_orbit_unit p g f (s j),
            show B p x x = natR n from ih (s j),add_zero,zero_add,← TreeN.add_one,natR_add,natR_one,add_comm]

private theorem drp_reference_step_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    U p g f (A p x y) = A p (U p g f x) (U p g f y) := by
    unfold ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) (A p x y) =
      A p (omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) x)
        (omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) y) from
      r247_iter_add_vec p _ _ TreeN.one x y,ff_lateral_limit_add]

private theorem drp_reference_step_scale (p : N) (g : FFLateralSite) (f : TreeN) (t : R) (x : H p) :
    U p g f (S p t x) = S p t (U p g f x) := by
    unfold ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) (S p t x) =
      S p t (omegaHaarCompletion_responseStep p (ffBufferRead g.node g.arity g.out) (ffRecordForeign g f) x) from
      r247_iter_scale p _ _ TreeN.one x t,ff_lateral_limit_scale]

theorem ff_drp_reference_fixed_same_dynamics (p : N) (g : FFLateralSite) (f : TreeN)
    (r : H p) (hr : U p g f r = r) (a b : R) (n : TreeN) :
    I p (U p g f) n (ffDRPReferenceTriplet p (ffDRPReferenceOrbit p g f) r a b o) =
      ffDRPReferenceTriplet p (ffDRPReferenceOrbit p g f) r a b n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change U p g f (I p (U p g f) n (ffDRPReferenceTriplet p (ffDRPReferenceOrbit p g f) r a b o)) = _
        rw [ih]
        unfold ffDRPReferenceTriplet
        simp only [drp_reference_step_add,drp_reference_step_scale,hr]
        rfl

theorem ff_drp_reference_triplet_initial (p : N) (g : FFLateralSite) (f : TreeN)
    (r : H p) (a b : R) :
    ffDRPReferenceTriplet p (ffDRPReferenceOrbit p g f) r a b o =
      A p (ffDRPHomometricSource p g a b) r := by
    have h₀ : ffDRPReferenceOrbit p g f (s o) = Y p g i1 :=
        (ff_drp_inlet_transport p g f i1).2
    have h₁ : ffDRPReferenceOrbit p g f (s (s o)) = Y p g o := by
        change U p g f (ffDRPReferenceOrbit p g f i1) = _
        rw [h₀,(ff_drp_inlet_transport p g f o).2]
    unfold ffDRPReferenceTriplet ffDRPHomometricSource
    rw [h₀,h₁]
    simp only [ffDRPReferenceOrbit,ffDRPTrain,omegaHaarCompletion_add_zero]
    apply omegaHaarCompletion_pair_ext p
    intro x
    simp only [omegaHaarCompletion_pair_add_right,add_comm,add_left_comm]

    rfl

theorem ff_drp_reference_matched_contrast (p : N) (q : FFDRPSymmetricRead p)
    (z r : TreeN → H p) (a b eta : R) (n : TreeN)
    (hz : q.eval (z (s n)) (z (s (s n))) = q.eval (z n) (z (s n)))
    (hr : q.eval (r n) (z (s n)) = eta) :
    ffDRPReferenceDifference p q z (r n) a b n = ((w*w)*b)*eta := by
    rw [ff_drp_reference_difference_split]
    dsimp only
    rw [hz,hr,add_neg_cancel,zero_add]

theorem ff_drp_reference_actual_sum (p : N) (g : FFLateralSite) (f : TreeN)
    (q : FFDRPSymmetricRead p) (r : H p) (hr : U p g f r = r) (a b : R) (j n : TreeN) :
    let z := ffDRPReferenceOrbit p g f
    let x := fun v k => I p (U p g f) k (A p (ffDRPHomometricSource p g a v) r)
    let t := fun k => ((w*w)*(b*a))*q.eval (z k) (z (s k))
    ffDRPStationarySum (fun k => q.eval (x b k) (x b k) + -q.eval (x (-b) k) (x (-b) k)) j n =
      (t (n+j) + -t j) + ((w*w)*b)*q.eval r (ffDRPReferenceVectorSum p z j n) := by
    dsimp only
    have hh (v k : _) :
        I p (U p g f) k (A p (ffDRPHomometricSource p g a v) r) =
          ffDRPReferenceTriplet p (ffDRPReferenceOrbit p g f) r a v k := by
        rw [← ff_drp_reference_triplet_initial p g f r a v,ff_drp_reference_fixed_same_dynamics p g f r hr]
    exact (congrArg (fun h => ffDRPStationarySum h j n)
      (funext fun k => by rw [hh b k,hh (-b) k]; rfl)).trans
      (ff_drp_reference_sum p q (ffDRPReferenceOrbit p g f) r a b j n)

#print axioms LocalStar.Rootless.ff_drp_reference_orbit_unit
#print axioms LocalStar.Rootless.ff_drp_reference_orbit_orthogonal
#print axioms LocalStar.Rootless.ff_drp_reference_difference_split
#print axioms LocalStar.Rootless.ff_drp_reference_sum
#print axioms LocalStar.Rootless.ff_drp_reference_sum_energy
#print axioms LocalStar.Rootless.ff_drp_reference_fixed_same_dynamics
#print axioms LocalStar.Rootless.ff_drp_reference_triplet_initial
#print axioms LocalStar.Rootless.ff_drp_reference_matched_contrast
#print axioms LocalStar.Rootless.ff_drp_reference_actual_sum
end LocalStar.Rootless
