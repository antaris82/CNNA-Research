import TransferCheck
import Phase3_0175.GenesisExteriorOutlet

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Cascade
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

def right : FFLateralSite := {site with out := site.inlet, inlet := site.out, separate := by decide}
def region := r249Deep right.node o TreeN.one [right.out]
def portR := ffDRPFuelVisible right
def innerR := ffRecordForeign right TreeN.one
def X := ffLateralOut p right o
def Y := ffRecordTransverse p right TreeN.one
def second := omegaHaarCompletion_responseStep p portR innerR
def gain := ofQ (inv normQ)

theorem disjoint : R251EdgeDisjoint wide region :=
    r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node o (s o) (by decide))

theorem below : OmegaHaarAnchorLE portR region ∧ OmegaHaarAnchorLE innerR region :=
    ⟨⟨by decide,.origin⟩,⟨by decide,(omegaSelectedWordReach_step_iff o region.root (s (s (s o))) _ .origin o).mpr (by decide)⟩⟩

theorem onLeft : P p wide (U p) = U p := by
    have e := omegaHaarCompletion_reminimize_nested_up p _ _ nested (U p)
    rw [incident] at e
    exact e

theorem onRight : P p region (X p) = X p ∧ P p region (Y p) = Y p := by
    have r : P p portR (X p) = X p := ff_buffer_read_same p right.node right.arity right.out o
    have e := omegaHaarCompletion_reminimize_nested_up p _ _ below.1 (X p)
    rw [r] at e
    refine ⟨e,?_⟩
    change P p region (D p (P p innerR (X p)) (S p (ffRecordAngle right TreeN.one) (X p))) = _
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_nested_up p _ _ below.2,
        omegaHaarCompletion_reminimize_scale,e]
    rfl

theorem cross (x y : H p) (h : P p wide x = x) (g : P p region y = y) : B p x y = 𝟘 := by
    rw [← h,← g]
    exact omegaHaarCompletion_reminimize_disjoint_pair_zero p _ _ _ _ disjoint

theorem leftOrth : B p (V p) (U p) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm]
    exact transverseOrth p _ ((onLeft p).trans (incident p).symm)

theorem rightOrth : B p (Y p) (X p) = 𝟘 := by
    have r : P p portR (X p) = X p := ff_buffer_read_same p right.node right.arity right.out o
    have z : P p portR (Y p) = Z p := ff_record_foreign_transverse_dark p right _ (by decide)
    rw [← r,← omegaHaarCompletion_reminimize_selfAdjoint,z,omegaHaarCompletion_pair_zero_left]

theorem normRight : B p (Y p) (Y p) = B p (V p) (V p) := by
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,transverseNorm,Y,
        ff_record_foreign_transverse_energy p right _ (by decide),ff_record_binary_ternary_angle right rfl,
        ff_record_binary_ternary_angle site rfl]

theorem normalized : gain * B p (V p) (V p) = 𝟙 := by
    rw [gain,unitV,mul_comm,← ofQ_mul,mul_inv_cancel _ normNe,ofQ_one]

theorem secondHit : second p (Y p) = A p (S p coupling (X p)) (S p coeff (Y p)) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold second portR ffDRPFuelVisible innerR Y ffRecordTransverse
    rw [r240_mode_step_Z_pair p _ _ _ _ z (ff_record_foreign_angle_mode p right TreeN.one (by decide)),
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right]
    rfl

theorem secondPass : second p (U p) = U p := by
    have h : P p region (U p) = Z p := by
        rw [← onLeft p]
        exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
            (r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node (s o) o (by decide)))
    have e (q : OmegaHaarAnchorIndex) (hq : OmegaHaarAnchorLE q region) :
        P p q (U p) = Z p := by
        rw [← omegaHaarCompletion_reminimize_nested_down p _ _ hq,h,omegaHaarCompletion_reminimize_zero]
    have f : omegaHaarCompletion_reflection p innerR (U p) = omegaHaarCompletion_reflection p portR (U p) := by
        unfold omegaHaarCompletion_reflection
        rw [e _ below.1,e _ below.2]
    rw [second,omegaHaarCompletion_responseStep,f,omegaHaarCompletion_reflection_involution]

def delta (r : R) := D p (V p) (S p r (Y p))
def link (r : R) := M p gain (delta p r)

theorem transverseApart (r : R) : B p (S p r (Y p)) (V p) = 𝟘 := by
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_comm,
        cross p _ _ (internal p).1 (onRight p).2,mul_zero]

theorem linkNorm (r : R) (h : r*r = 𝟙) : gain * B p (delta p r) (delta p r) = 𝟙+𝟙 := by
    refine ff_outlet_matched_reflection p _ _ _ (normalized p) ?_ (transverseApart p r)
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        ← mul_assoc,h,one_mul,normRight]

theorem there (r : R) : link p r (V p) = S p r (Y p) :=
    ff_outlet_matched_swap p _ _ _ (normalized p) (transverseApart p r)

theorem back (r : R) (h : r*r = 𝟙) : link p r (Y p) = S p r (V p) := by
    have e : link p r (link p r (V p)) = V p :=
        ff_outlet_rank_involutive p _ _ _ (linkNorm p r h)
    rw [there] at e
    unfold link at *
    rw [ff_outlet_rank_scale] at e
    rw [← e,omegaHaarCompletion_scale_mul,h,omegaHaarCompletion_scale_one]

theorem pass (r : R) : link p r (U p) = U p ∧ link p r (X p) = X p := by
    constructor
    · apply ff_outlet_rank_pass
      rw [delta,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,leftOrth,
          omegaHaarCompletion_pair_comm,cross p _ _ (onLeft p) (onRight p).2,mul_zero,neg_zero,zero_add]
    · apply ff_outlet_rank_pass
      rw [delta,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,rightOrth,
          cross p _ _ (internal p).1 (onRight p).1,mul_zero,neg_zero,zero_add]

def circuit (r sgn : R) (x : H p) := link p sgn (second p (link p r (forward p x)))

theorem preserves (r sgn : R) (hr : r*r = 𝟙) (hs : sgn*sgn = 𝟙) (x y : H p) :
    B p (circuit p r sgn x) (circuit p r sgn y) = B p x y := by
    unfold circuit link second forward
    rw [ff_outlet_rank_pair p _ _ _ _ (linkNorm p _ hs),omegaHaarCompletion_responseStep_pair,
        ff_outlet_rank_pair p _ _ _ _ (linkNorm p _ hr),omegaHaarCompletion_responseStep_pair]

theorem firstLeg (r x b : R) :
    link p r (forward p (state p x b)) =
    A p (S p (outU x b) (U p)) (S p (outV x b*r) (Y p)) := by
    rw [scatter,state,link,ff_outlet_rank_add,ff_outlet_rank_scale,ff_outlet_rank_scale,
        show M p gain (delta p r) (U p) = U p from (pass p r).1,
        show M p gain (delta p r) (V p) = _ from there p r,omegaHaarCompletion_scale_mul]

def triple (x y b : R) := A p (S p x (U p)) (A p (S p y (X p)) (S p b (V p)))

theorem circuitExact (r sgn x b : R) (hs : sgn*sgn = 𝟙) :
    circuit p r sgn (state p x b) =
    triple p (outU x b) (outV x b*r*coupling) (outV x b*r*coeff*sgn) := by
    have e (a z : R) :
        second p (A p (S p a (U p)) (S p z (Y p))) =
        A p (S p a (U p)) (S p z (second p (Y p))) := by
        have h := secondPass p
        unfold second omegaHaarCompletion_responseStep at *
        rw [reflAdd,reflAdd,reflScale,reflScale,reflScale,reflScale,h]
    rw [circuit,firstLeg,e,secondHit,omegaHaarCompletion_scale_add,
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
    have h := back p sgn hs
    have f := pass p sgn
    unfold link at h f ⊢
    rw [ff_outlet_rank_add,ff_outlet_rank_add,ff_outlet_rank_scale,ff_outlet_rank_scale,
        ff_outlet_rank_scale,h,f.1,f.2,omegaHaarCompletion_scale_mul]
    rfl

theorem observed (a b t : R) :
    B p (U p) (triple p a b t) = a ∧ B p (V p) (triple p a b t)*gain = t := by
    have unit : B p (U p) (U p) = 𝟙 := (ff_buffer_arm_gram p site.node site.arity site.out).1 o
    unfold triple
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        unit,cross p _ _ (onLeft p) (onRight p).1,cross p _ _ (internal p).1 (onRight p).1,
        leftOrth,(omegaHaarCompletion_pair_comm p (U p) (V p)).trans (leftOrth p),mul_zero,
        mul_one,zero_add,add_zero]
    rw [mul_assoc,mul_comm _ gain,normalized,mul_one]
    exact ⟨True.intro,rfl⟩

def closed (r sgn x b : R) :=
    B p (V p) (circuit p r sgn (state p x b))*gain = b

theorem returnLaw (r sgn x b : R) (h : sgn*sgn = 𝟙) :
    closed p r sgn x b ↔ outV x b*r*coeff*sgn = b := by
    rw [closed,circuitExact p _ _ _ _ h,(observed p _ _ _).2]

theorem firstRead (r sgn x : R) (hs : sgn*sgn = 𝟙) :
    B p (U p) (circuit p r sgn (state p x 𝟘)) = coeff*x := by
    rw [circuitExact p _ _ _ _ hs,(observed p _ _ _).1,outU,mul_zero,add_zero]

theorem addition (x b q : R) (h : b = -(q*outV x b)) :
    (𝟙 + coeff*q)*outU x b = (coeff+q)*x := by
    have e := (transferMatrix x b).1
    have f := (transferMatrix x b).2
    rw [← constants.1,← constants.2] at e f
    have k : coupling*b = -(q*(coeff*outU x b + -x)) := by
        rw [← f,mul_left_comm q,← mul_neg,← h]
    rw [k,left_distrib,mul_neg,neg_add,neg_neg] at e
    rw [right_distrib,one_mul,mul_assoc,mul_left_comm coeff q,right_distrib]
    apply add_right_cancel (c := -(coeff*x))
    rw [add_assoc,add_comm (q*(coeff*outU x b)),← add_assoc,← e,
        add_comm (-(q*(coeff*outU x b))),add_assoc,neg_add_cancel,add_zero,
        add_comm (coeff*x),add_assoc,add_neg_cancel,add_zero]

theorem effective (r sgn x b : R) (hs : sgn*sgn = 𝟙) (h : closed p r sgn x b) :
    let q := -(r*coeff*sgn)
    (𝟙 + coeff*q)*B p (U p) (circuit p r sgn (state p x b)) = (coeff+q)*x := by
    dsimp only
    rw [circuitExact p _ _ _ _ hs,(observed p _ _ _).1]
    apply addition
    rw [neg_mul,neg_neg,mul_comm _ (outV x b),← mul_assoc,← mul_assoc]
    exact ((returnLaw p _ _ _ _ hs).mp h).symm

theorem reciprocal (r x b : R) (hr : r*r = 𝟙) (h : closed p r r x b) :
    (𝟙 + -(coeff*coeff))*B p (U p) (circuit p r r (state p x b)) = 𝟘 := by
    have e := effective p r r x b hr h
    dsimp only at e
    rw [mul_comm r coeff,mul_assoc coeff r,hr,mul_one,add_neg_cancel,zero_mul,mul_neg] at e
    exact e

theorem reversed (r x b : R) (hr : r*r = 𝟙) (h : closed p r (-r) x b) :
    (𝟙 + coeff*coeff)*B p (U p) (circuit p r (-r) (state p x b)) = (coeff+coeff)*x := by
    have e := effective p r (-r) x b (by rw [neg_mul_neg,hr]) h
    dsimp only at e
    rw [mul_neg (r*coeff),neg_neg,mul_comm r coeff,mul_assoc coeff r,hr,mul_one] at e
    exact e

theorem norm : coeff*coeff + (coupling+coupling) = 𝟙 := by
    rw [constants.1,constants.2,← ofQ_mul,← ofQ_add,← ofQ_add,unitary,ofQ_one]

def drive (q : R) := 𝟙+coeff*q
def preload (q : R) := omegaRealTwo*q

theorem witness (q : R) :
    outV (drive q) (preload q) = -omegaRealTwo ∧
    outU (drive q) (preload q) = coeff+q := by
    constructor
    · rw [outV,drive,preload,mul_left_comm coeff, left_distrib,mul_one,neg_add,
        add_comm (-omegaRealTwo),← add_assoc,add_neg_cancel,zero_add]
    · rw [outU,drive,preload,left_distrib,mul_one,← mul_assoc,← mul_assoc coupling,
        omegaRealTwo,left_distrib coupling,mul_one,add_assoc,← right_distrib,norm,one_mul]

theorem realized (r sgn : R) (hs : sgn*sgn = 𝟙) :
    let q := -(r*coeff*sgn)
    closed p r sgn (drive q) (preload q) ∧
    B p (U p) (circuit p r sgn (state p (drive q) (preload q))) = coeff+q := by
    dsimp only
    rw [returnLaw p _ _ _ _ hs,circuitExact p _ _ _ _ hs,(observed p _ _ _).1,
        (witness _).1,(witness _).2,preload,mul_neg,neg_mul,neg_mul,neg_mul,mul_assoc,mul_assoc]
    exact ⟨by rw [mul_assoc r],rfl⟩

theorem reciprocalZero (r x b : R) (hr : r*r = 𝟙) (h : closed p r r x b) :
    B p (U p) (circuit p r r (state p x b)) = 𝟘 := by
    have e := reciprocal p r x b hr h
    have a : 𝟙 + -(coeff*coeff) = omegaRealTwo*ofQ d := by
        have z : 𝟙 + -(coeff*coeff) = coupling+coupling := by
            rw [← norm,add_comm (coeff*coeff),add_assoc,add_neg_cancel,add_zero]
        rw [z,constants.2,omegaRealTwo,right_distrib,one_mul]
    rw [a,mul_assoc] at e
    have k := congrArg (fun y : R => half*y) e
    rw [halves,mul_zero,mul_comm] at k
    have f := congrArg (fun y : R => y*ofQ (inv d)) k
    rw [undo d dne,zero_mul] at f
    exact f

def three : R := (𝟙+𝟙)+𝟙
def four : R := (𝟙+𝟙)*(𝟙+𝟙)
def numerator := four*three+four*three
def denominator := four*four+three*three

theorem coefficient : four*coeff = -three := by
    have e : ((𝟙+𝟙)*(𝟙+𝟙))*c = -((𝟙+𝟙)+𝟙) :=
        of_decide_eq_true (inst := decEqK _ _) rfl
    have a := congrArg ofQ e
    simp only [ofQ_mul,ofQ_add,ofQ_neg,ofQ_one] at a
    rw [constants.1]
    exact a

theorem exactRatio (r x b : R) (hr : r*r = 𝟙) (h : closed p r (-r) x b) :
    denominator * B p (U p) (circuit p r (-r) (state p x b)) = -(numerator*x) := by
    have e := reversed p r x b hr h
    have z := congrArg (fun a : R => (four*four)*a) e
    rw [← mul_assoc,← mul_assoc (four*four) (coeff+coeff),
        left_distrib,mul_one,mul_mul_mul_comm four four coeff coeff,coefficient,neg_mul_neg,
        left_distrib,mul_assoc four four,coefficient,mul_neg,← neg_add,neg_mul] at z
    exact z

theorem transferFlux (a b : R) :
    (coeff*a + -b)*(coeff*a + -b) + -((a + -(coeff*b))*(a + -(coeff*b))) =
    (𝟙 + -(coeff*coeff))*(b*b + -(a*a)) := by
    open LocalStar.PolyId in
      have h : polyCheck
          ((PE.var o*PE.var (s o) + -PE.var (s (s o)))*(PE.var o*PE.var (s o) + -PE.var (s (s o))) +
          -((PE.var (s o) + -(PE.var o*PE.var (s (s o))))*(PE.var (s o) + -(PE.var o*PE.var (s (s o))))))
          ((PE.one + -(PE.var o*PE.var o))*(PE.var (s (s o))*PE.var (s (s o)) + -(PE.var (s o)*PE.var (s o)))) = true :=
          by decide +kernel
      exact polyCheck_sound (ρ := lookup [coeff,a,b]) h

def transfer (k : R) (z : R × R) := (k*z.2 + -z.1,z.2 + -(k*z.1))
def orient (z : R × R) := (-z.1,z.2)
def boost (k : R) (z : R × R) := (z.1 + -(k*z.2),z.2 + -(k*z.1))

theorem transferBinding (x b : R) :
    transfer coeff (x,outU x b) = (coupling*outV x b,coupling*b) := by
    obtain ⟨e,f⟩ := transferMatrix x b
    rw [← constants.1,← constants.2] at e f
    exact Prod.ext f.symm e.symm

theorem oriented (k : R) (z : R × R) : orient (transfer k z) = boost k z := by
    unfold orient transfer boost
    rw [neg_add,neg_neg,add_comm]

open LocalStar.PolyId
local notation "j" => PE.var o
local notation "k₁" => PE.var (s o)
local notation "k₂" => PE.var (s (s o))
local notation "k₃" => PE.var (s (s (s o)))

theorem twice (k a b : R) :
    transfer k (transfer k (a,b)) =
    ((𝟙 + -(k*k))*a,(𝟙 + -(k*k))*b) := by
    have e : polyCheck (j*(k₂ + -(j*k₁)) + -(j*k₂ + -k₁))
        ((PE.one + -(j*j))*k₁) = true := by decide +kernel
    have f : polyCheck ((k₂ + -(j*k₁)) + -(j*(j*k₂ + -k₁)))
        ((PE.one + -(j*j))*k₂) = true := by decide +kernel
    exact Prod.ext (polyCheck_sound (ρ := lookup [k,a,b]) e)
        (polyCheck_sound (ρ := lookup [k,a,b]) f)

theorem composition (r t a b : R) :
    boost r (boost t (a,b)) =
    ((𝟙+r*t)*a + -((r+t)*b),(𝟙+r*t)*b + -((r+t)*a)) := by
    have e : polyCheck ((k₂ + -(k₁*k₃)) + -(j*(k₃ + -(k₁*k₂))))
        ((PE.one+j*k₁)*k₂ + -((j+k₁)*k₃)) = true := by decide +kernel
    exact Prod.ext (polyCheck_sound (ρ := lookup [r,t,a,b]) e)
        (polyCheck_sound (ρ := lookup [r,t,b,a]) e)

def returned (sign x b : R) := B p (V p) (circuit p 𝟙 sign (state p x b))*gain
def readout (sign x b : R) := B p (U p) (circuit p 𝟙 sign (state p x b))
def iterate (sign x : R) (n : TreeN) := UnaryPath.iterate (returned p sign x) n 𝟘

theorem sample (sign x b : R) (h : sign*sign = 𝟙) :
    readout p sign x b = outU x b ∧ returned p sign x b = outV x b*coeff*sign := by
    rw [readout,returned,circuitExact p _ _ _ _ h,(observed p _ _ _).1,(observed p _ _ _).2,mul_one]
    exact ⟨rfl,rfl⟩

theorem nextRead (sign x b : R) (h : sign*sign = 𝟙) :
    readout p sign x (returned p sign x b) =
    coeff*x + (coeff*readout p sign x b + -x)*coeff*sign := by
    have f := (transferMatrix x b).2
    rw [← constants.1,← constants.2] at f
    rw [(sample p sign x _ h).1,(sample p sign x b h).1,(sample p sign x b h).2,
        outU,← mul_assoc coupling,← mul_assoc coupling,f]

def errorTerm (sign x y : R) := (𝟙 + -(sign*(coeff*coeff)))*y + -((coeff + -(sign*coeff))*x)

theorem transient (sign x : R) (n : TreeN) (h : sign*sign = 𝟙) :
    errorTerm sign x (readout p sign x (iterate p sign x n)) =
    cl104Pow (sign*(coeff*coeff)) n * errorTerm sign x (coeff*x) := by
    induction n with
    | nil =>
        change errorTerm sign x (readout p sign x 𝟘) = 𝟙 * _
        rw [(sample p sign x 𝟘 h).1,outU,mul_zero,add_zero,one_mul]
    | cons a n ih =>
        cases a
        change errorTerm sign x (readout p sign x (returned p sign x (iterate p sign x n))) =
            (sign*(coeff*coeff)*cl104Pow (sign*(coeff*coeff)) n)*_
        rw [nextRead p _ _ _ h,mul_assoc (sign*(coeff*coeff)),← ih]
        let err (z : PE) := (PE.one + -(j*(k₁*k₁)))*z + -((k₁ + -(j*k₁))*k₂)
        have cert : polyCheck (err (k₁*k₂ + (k₁*k₃ + -k₂)*k₁*j))
            (j*(k₁*k₁)*err k₃) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [sign,coeff,x,readout p sign x (iterate p sign x n)]) cert
end CNNA.Cascade
