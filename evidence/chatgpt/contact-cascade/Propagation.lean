import Cascade

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Propagation
open CNNA.Cascade
open CNNA.AutoPhase CNNA.Lab CNNA.Contact CNNA.TransferCheck
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar
local notation "M" => ffOutletRankReflection
variable (p : N)

local notation "L" => ffLateralLimit
def packetAt (n : TreeN) := ffDRPTrain p rail n (code 𝟙 [])
def shiftBy (b : Bool) (n : TreeN) (x : H p) := UnaryPath.iterate (L p rail b) n x
def mount (v : H p) (n : TreeN) := M p gain (D p v (packetAt p n))

theorem inFeed (n : TreeN) : P p feed (packetAt p n) = packetAt p n := feedFixed p n _

theorem packetNorm (n : TreeN) : B p (packetAt p n) (packetAt p n) = B p (V p) (V p) := by
    unfold packetAt
    rw [ff_drp_train_pair,matched p,omegaHaarCompletion_scale_one]
    exact add_zero _

theorem quietR (x : H p) (hx : P p region x = x) : quiet p x := by
    have e : OmegaHaarAnchorLE region core :=
        ⟨by decide,(omegaSelectedWordReach_step_iff o site.node (s (s (s (s (s (s o)))))) _ .origin (s o)).mpr (by decide)⟩
    refine sector p region (omegaHaarAnchorLE_trans _ _ _ e covers.1) ?_ ?_ x hx
    · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node _ _ (by decide))
    · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node _ _ (by decide))

theorem free (n : TreeN) (v : H p) (h : quiet p v) : B p (packetAt p n) v = 𝟘 := by
    rw [← inFeed p n,omegaHaarCompletion_reminimize_selfAdjoint,h.2.1,omegaHaarCompletion_pair_zero_right]

theorem silent (b : Bool) (v : H p) (h : quiet p v) : L p rail b v = v := by
    apply ff_lateral_limit_off_bank
    intro i
    have e : P p drain (ffLateralOut p rail i) = ffLateralOut p rail i :=
        ff_buffer_read_same p rail.node rail.arity rail.out i
    have f : P p feed (ffLateralIn p rail i) = ffLateralIn p rail i :=
        ff_buffer_read_same p rail.node rail.arity rail.inlet i
    constructor
    · rw [← e,omegaHaarCompletion_reminimize_selfAdjoint,h.2.2,omegaHaarCompletion_pair_zero_right]
    · rw [← f,omegaHaarCompletion_reminimize_selfAdjoint,h.2.1,omegaHaarCompletion_pair_zero_right]

theorem launch (v : H p) (n : TreeN) (h : quiet p v) (e : B p v v = B p (V p) (V p)) :
    mount p v n v = packetAt p n :=
    ff_outlet_matched_swap p _ _ _ (by rw [e,Cascade.normalized]) (free p n v h)

theorem invol (v : H p) (n : TreeN) (h : quiet p v) (e : B p v v = B p (V p) (V p)) (x : H p) :
    mount p v n (mount p v n x) = x := by
    apply ff_outlet_rank_involutive
    exact ff_outlet_matched_reflection p _ _ _ (by rw [e,Cascade.normalized]) ((packetNorm p n).trans e.symm) (free p n v h)

theorem bypass (v : H p) (n : TreeN) (x : H p) (h : quiet p x) (e : B p v x = 𝟘) :
    mount p v n x = x := by
    apply ff_outlet_rank_pass
    rw [omegaHaarCompletion_pair_difference_left,e,free p n x h,neg_zero,zero_add]

theorem hop (n : TreeN) : L p rail false (packetAt p (s n)) = packetAt p n := by
    have e (i : TreeN) (xs : List R) : L p rail false (ffDRPTrain p rail (s i) xs) =
        ffDRPTrain p rail i xs := by
        induction xs generalizing i with
        | nil =>
            rw [ffDRPTrain,ffDRPTrain]
            exact silent p false _ (quietZero p)
        | cons a xs ih =>
            rw [ffDRPTrain,ffDRPTrain,ff_lateral_limit_add,ff_lateral_limit_scale,
                (ff_lateral_limit_arrows p rail i).2.2.1,ih]
    exact e n _

theorem thereAndBack (n : TreeN) :
    shiftBy p false n (packetAt p n) = packetAt p o ∧
    shiftBy p true n (packetAt p o) = packetAt p n := by
    induction n with
    | nil => exact ⟨rfl,rfl⟩
    | cons a n ih =>
        cases a
        constructor
        · change UnaryPath.iterate (L p rail false) (s n) (packetAt p (s n)) = _
          rw [cl104_orbit_succ_right p _ n,hop]
          exact ih.1
        · change L p rail true (shiftBy p true n (packetAt p o)) = _
          rw [ih.2]
          exact (congrArg (L p rail true) (hop p n).symm).trans
              (ff_lateral_limit_inverse p rail false _)

theorem unitLink (v : H p) (n : TreeN) (h : quiet p v) (e : B p v v = B p (V p) (V p))
    (x y : H p) : B p (mount p v n x) (mount p v n y) = B p x y := by
    apply ff_outlet_rank_pair
    exact ff_outlet_matched_reflection p _ _ _ (by rw [e,Cascade.normalized]) ((packetNorm p n).trans e.symm) (free p n v h)

theorem qU : quiet p (U p) := wideQuiet p _ (onLeft p)
theorem qV : quiet p (V p) := wideQuiet p _ (internal p).1
theorem qX : quiet p (X p) := quietR p _ (onRight p).1
theorem qY : quiet p (Y p) := quietR p _ (onRight p).2

def go (n : TreeN) (x : H p) :=
    mount p (Y p) o (shiftBy p false n (mount p (V p) n x))
def ret (n : TreeN) (x : H p) :=
    mount p (V p) n (shiftBy p true n (mount p (Y p) o x))

theorem shiftInverse (b : Bool) (n : TreeN) (x : H p) :
    shiftBy p (!b) n (shiftBy p b n x) = x := by
    induction n with
    | nil => rfl
    | cons a n ih =>
        cases a
        change UnaryPath.iterate (L p rail (!b)) (s n) (L p rail b (shiftBy p b n x)) = x
        rw [cl104_orbit_succ_right p _ n,ff_lateral_limit_inverse]
        exact ih

theorem inverse (n : TreeN) (x : H p) :
    ret p n (go p n x) = x ∧ go p n (ret p n x) = x := by
    unfold ret go
    constructor
    · rw [invol p _ _ (qY p) (normRight p)]
      have e (z : H p) : shiftBy p true n (shiftBy p false n z) = z := shiftInverse p false n z
      rw [e,invol p _ _ (qV p) rfl]
    · rw [invol p _ _ (qV p) rfl]
      have e (z : H p) : shiftBy p false n (shiftBy p true n z) = z := shiftInverse p true n z
      rw [e,invol p _ _ (qY p) (normRight p)]

theorem goPair (n : TreeN) (x y : H p) : B p (go p n x) (go p n y) = B p x y := by
    have e (u v : H p) : B p (shiftBy p false n u) (shiftBy p false n v) = B p u v := by
        induction n with
        | nil => rfl
        | cons a n ih =>
            cases a
            change B p (L p rail false (shiftBy p false n u)) (L p rail false (shiftBy p false n v)) = _
            rw [ff_lateral_limit_pair,ih]
    rw [go,go,unitLink p _ _ (qY p) (normRight p),e,unitLink p _ _ (qV p) rfl]

theorem retPair (n : TreeN) (x y : H p) : B p (ret p n x) (ret p n y) = B p x y := by
    rw [← goPair p n,(inverse p n x).2,(inverse p n y).2]

theorem crosses (n : TreeN) : go p n (V p) = Y p := by
    rw [go,launch p _ _ (qV p) rfl,(thereAndBack p n).1,← launch p _ o (qY p) (normRight p),
        invol p _ _ (qY p) (normRight p)]

theorem still (n : TreeN) (v : H p) (h : quiet p v) (u : B p (V p) v = 𝟘)
    (w : B p (Y p) v = 𝟘) : go p n v = v := by
    have e : shiftBy p false n v = v := by
        induction n with
        | nil => rfl
        | cons a n ih =>
            cases a
            change L p rail false (shiftBy p false n v) = _
            rw [ih,silent p _ _ h]
    rw [go,bypass p _ _ _ h u,e,bypass p _ _ _ h w]

theorem ports (n : TreeN) : go p n (U p) = U p ∧ go p n (X p) = X p := by
    exact ⟨still p n _ (qU p) (leftOrth p)
        ((omegaHaarCompletion_pair_comm p _ _).trans (cross p _ _ (onLeft p) (onRight p).2)),
        still p n _ (qX p) (cross p _ _ (internal p).1 (onRight p).1) (rightOrth p)⟩

theorem pairAction (f g : H p → H p) (iso : ∀ x y, B p (f x) (f y) = B p x y)
    (inv : ∀ x, f (g x) = x) (x y : H p) (a : R) :
    f (A p (S p a x) y) = A p (S p a (f x)) (f y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← inv z,iso,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,iso,iso]

theorem scalarAction (f g : H p → H p) (iso : ∀ x y, B p (f x) (f y) = B p x y)
    (inv : ∀ x, f (g x) = x) (x : H p) (a : R) :
    f (S p a x) = S p a (f x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← inv z,iso,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,iso]

def roundTrip (n : TreeN) (x : H p) := ret p n (second p (go p n (forward p x)))

theorem lossless (n : TreeN) (x y : H p) :
    B p (roundTrip p n x) (roundTrip p n y) = B p x y := by
    unfold roundTrip second forward
    rw [retPair,omegaHaarCompletion_responseStep_pair,goPair,omegaHaarCompletion_responseStep_pair]

theorem arrival (n : TreeN) (a b : R) :
    go p n (forward p (state p a b)) =
    A p (S p (outU a b) (U p)) (S p (outV a b) (Y p)) := by
    have e (x : H p) := (inverse p n x).2
    rw [scatter,state,pairAction p _ _ (goPair p n) e,scalarAction p _ _ (goPair p n) e,
        (ports p n).1,crosses]

theorem routed (n : TreeN) (a b : R) :
    roundTrip p n (state p a b) = triple p (outU a b) (outV a b*coupling) (outV a b*coeff) := by
    have f (x : H p) := (inverse p n x).1
    have e (x y : R) :
        second p (A p (S p x (U p)) (S p y (Y p))) =
        A p (S p x (U p)) (S p y (second p (Y p))) := by
        have h := secondPass p
        unfold second omegaHaarCompletion_responseStep at *
        rw [reflAdd,reflAdd,reflScale,reflScale,reflScale,reflScale,h]
    have g (x : H p) : ret p n (go p n x) = x := f x
    have u := g (U p)
    have v := g (V p)
    have x := g (X p)
    rw [(ports p n).1] at u
    rw [crosses] at v
    rw [(ports p n).2] at x
    rw [roundTrip,arrival,e,secondHit,omegaHaarCompletion_scale_add,
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
        pairAction p _ _ (retPair p n) f,pairAction p _ _ (retPair p n) f,
        scalarAction p _ _ (retPair p n) f,u,x,v]
    rfl

def phase := M p (gain+gain) (V p)

theorem phaseNorm : (gain+gain)*B p (V p) (V p) = 𝟙+𝟙 := by
    rw [right_distrib,Cascade.normalized]

theorem inverted (n : TreeN) (x y : H p) :
    B p (phase p (roundTrip p n x)) (phase p (roundTrip p n y)) = B p x y := by
    rw [phase,ff_outlet_rank_pair p _ _ _ _ (phaseNorm p),lossless]

theorem phaseV : phase p (V p) = S p (-𝟙) (V p) := by
    unfold phase ffOutletRankReflection
    rw [phaseNorm,omegaHaarCompletion_scale_add_scalar,omegaHaarCompletion_scale_one]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,neg_mul,one_mul,neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem phaseAction (x y z : R) : phase p (triple p x y z) = triple p x y (z*(-𝟙)) := by
    have g := phaseV p
    unfold phase at *
    unfold triple
    rw [ff_outlet_rank_add,ff_outlet_rank_add,ff_outlet_rank_scale,ff_outlet_rank_scale,
        ff_outlet_rank_scale,ff_outlet_rank_pass p _ _ _ (leftOrth p),
        ff_outlet_rank_pass p _ _ _ (cross p _ _ (internal p).1 (onRight p).1),g,
        omegaHaarCompletion_scale_mul]

theorem binding (n : TreeN) (x b : R) :
    roundTrip p n (state p x b) = circuit p 𝟙 𝟙 (state p x b) ∧
    phase p (roundTrip p n (state p x b)) = circuit p 𝟙 (-𝟙) (state p x b) := by
    rw [routed,phaseAction,circuitExact p _ _ _ _ (one_mul _),
        circuitExact p _ _ _ _ (by rw [neg_mul_neg,one_mul])]
    simp only [mul_one,and_self]

theorem measured (n : TreeN) (x b : R) :
    (B p (V p) (roundTrip p n (state p x b))*gain = b →
        B p (U p) (roundTrip p n (state p x b)) = 𝟘) ∧
    (B p (V p) (phase p (roundTrip p n (state p x b)))*gain = b →
        denominator * B p (U p) (phase p (roundTrip p n (state p x b))) = -(numerator*x)) := by
    constructor
    · rw [(binding p n x b).1]
      exact reciprocalZero p _ _ _ (one_mul _)
    · rw [(binding p n x b).2]
      exact exactRatio p _ _ _ (one_mul _)

theorem plusNe : (𝟙+c*c : QStar) ≠ 𝟘 := by
    have h : (𝟘 : QStar) < 𝟙+c*c :=
        TOField.lt_of_lt_of_le TOField.zero_lt_one (TOField.le_add_of_nonneg_right (LocalStar.mul_self_nonneg c))
    intro e
    rw [e] at h
    exact TOField.lt_irrefl _ h

theorem minusNe : (𝟙 + -(c*c) : QStar) ≠ 𝟘 := by
    have h : 𝟙 + -(c*c) = d+d := by
        rw [← unitary,add_comm (c*c),add_assoc,add_neg_cancel,add_zero]
    intro e
    rw [h] at e
    have y : omegaRealTwo*ofQ d = (𝟘 : R) := by
        rw [omegaRealTwo,right_distrib,one_mul,← ofQ_add,e,ofQ_zero]
    have z := halves (ofQ d)
    rw [y,mul_zero,← ofQ_zero] at z
    exact dne (TreeR.ofQ_injective z.symm)

theorem loadExists (t x : R) (u : QStar) (hu : u ≠ 𝟘) (hv : drive t = ofQ u) :
    ∃ b, b = -(t*outV x b) := by
    let f := x*ofQ (inv u)
    have h : drive t*f = x := by
        rw [hv,mul_comm,mul_assoc,mul_comm (ofQ (inv u)),← ofQ_mul,mul_inv_cancel _ hu,ofQ_one,mul_one]
    refine ⟨preload t*f,?_⟩
    have e : outV x (preload t*f) = outV (drive t) (preload t)*f := by
        rw [← h,outV,outV,right_distrib,neg_mul,mul_assoc,mul_assoc]
    rw [e,(witness t).1,neg_mul,mul_neg,neg_neg,preload,mul_left_comm t omegaRealTwo f,mul_assoc omegaRealTwo t f]

theorem sameDrive (n : TreeN) (x : R) :
    (∃ b, B p (V p) (roundTrip p n (state p x b))*gain = b) ∧
    (∃ b, B p (V p) (phase p (roundTrip p n (state p x b)))*gain = b) := by
    obtain ⟨b,h⟩ := loadExists (-coeff) x _ minusNe (by
        rw [drive,mul_neg,constants.1,ofQ_add,ofQ_neg,ofQ_mul,ofQ_one])
    obtain ⟨t,g⟩ := loadExists coeff x _ plusNe (by
        rw [drive,constants.1,ofQ_add,ofQ_mul,ofQ_one])
    refine ⟨⟨b,?_⟩,⟨t,?_⟩⟩
    · rw [(binding p n x b).1,circuitExact p _ _ _ _ (one_mul _),(Cascade.observed p _ _ _).2,
          mul_one,mul_one,mul_comm]
      rw [neg_mul,neg_neg] at h
      exact h.symm
    · rw [(binding p n x t).2,circuitExact p _ _ _ _ (by rw [neg_mul_neg,one_mul]),
          (Cascade.observed p _ _ _).2,mul_one,mul_neg,mul_one,mul_comm (outV x t)]
      exact g.symm

theorem cold (n : TreeN) (x : R) :
    B p (U p) (roundTrip p n (state p x 𝟘)) = coeff*x ∧
    B p (U p) (phase p (roundTrip p n (state p x 𝟘))) = coeff*x := by
    rw [(binding p n x 𝟘).2,(binding p n x 𝟘).1]
    exact ⟨firstRead p _ _ _ (one_mul _),firstRead p _ _ _ (by rw [neg_mul_neg,one_mul])⟩

end CNNA.Propagation
