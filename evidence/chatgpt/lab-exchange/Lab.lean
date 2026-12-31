import AutoPhase
import Phase3_0186.GenesisDRPFixedLag
import Phase3_0185.GenesisDRPMetastability
import Phase3_0183.GenesisDRPTwoChannel
import Phase3_0184.GenesisDRPProtectedTrain
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open Energy
namespace CNNA.Lab
open CNNA.AutoPhase

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i2" => s (s o)
local notation "i4" => s (s i2)
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "W" => ffDRPProtectedRound
local notation "C" => ffDRPRegisterCut
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "k" => s (s i4)
local notation "L" => ffLateralLimit
local notation "T" => ffDRPTrain
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair

def rail : FFLateralSite where
    z := site.z
    height := site.height
    side := site.side
    address := site.address
    arity := k
    out := ⟨k, by decide⟩
    inlet := ⟨s k, by decide⟩
    separate := by decide

def lab := r249Base site.node k
def feed := inlet rail
def drain := ffDRPFuelVisible rail
def core := r249Base site.node i4

theorem covers :
    OmegaHaarAnchorLE core lab ∧ OmegaHaarAnchorLE feed lab ∧
    OmegaHaarAnchorLE drain lab ∧ OmegaHaarAnchorLE (inlet site) core ∧
    OmegaHaarAnchorLE (ffDRPFuelVisible site) core ∧
    OmegaHaarAnchorLE (ffRecordForeign site TreeN.one) core ∧
    ∀ b, OmegaHaarAnchorLE (C site b) core := by
    refine ⟨⟨by decide, .origin⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact ⟨by decide, (omegaSelectedWordReach_step_iff o site.node (s (s k)) _ .origin (s k)).mpr (by decide)⟩
    · exact ⟨by decide, (omegaSelectedWordReach_step_iff o site.node (s (s k)) _ .origin k).mpr (by decide)⟩
    · exact ⟨by decide, (omegaSelectedWordReach_step_iff o site.node k _ .origin (s o)).mpr (by decide)⟩
    · exact ⟨by decide, (omegaSelectedWordReach_step_iff o site.node k _ .origin o).mpr (by decide)⟩
    · have h := (omegaSelectedWordReach_step_iff o site.node k _ .origin o).mpr (by decide)
      exact ⟨by decide, (omegaSelectedWordReach_step_iff o site.node k _ h o).mpr (by decide)⟩
    · intro b
      cases b
      · exact ⟨by decide, (omegaSelectedWordReach_step_iff o site.node k _ .origin i2).mpr (by decide)⟩
      · exact ⟨by decide, (omegaSelectedWordReach_step_iff o site.node k _ .origin i4).mpr (by decide)⟩

variable (p : N)

theorem split : R251EdgeDisjoint feed drain :=
    r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node (s k) k (by decide))

theorem inside (a : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE a lab) (x : H p) :
    P p lab (P p a x) = P p a x := omegaHaarCompletion_reminimize_nested_up p a lab ha x

def wide := r249Deep site.node o TreeN.one [site.out]
def vis := ffDRPFuelVisible site
def V := ffRecordTransverse p site TreeN.one
def cellRead (x : H p) := D p (P p wide x) (P p vis x)
def clean (x : H p) := D p x (cellRead p x)
def addCell (x : H p) (t : R) := A p x (S p t (V p))

theorem nested : OmegaHaarAnchorLE vis wide := ⟨by decide,.origin⟩
theorem wideCore : OmegaHaarAnchorLE wide core :=
    ⟨by decide,(omegaSelectedWordReach_step_iff o site.node k _ .origin o).mpr (by decide)⟩
theorem foreignWide : OmegaHaarAnchorLE (ffRecordForeign site TreeN.one) wide :=
    ⟨by decide,(omegaSelectedWordReach_step_iff o wide.root (s i2) _ .origin o).mpr (by decide)⟩

theorem internal : P p wide (V p) = V p ∧ P p vis (V p) = Z p := by
    refine ⟨?_,ff_record_foreign_transverse_dark p site _ (by decide)⟩
    have e : P p vis (ffLateralOut p site o) = ffLateralOut p site o :=
        ff_buffer_read_same p site.node site.arity site.out o
    unfold V ffRecordTransverse omegaHaarAngleTransverse
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_nested_up p _ _ foreignWide,
        omegaHaarCompletion_reminimize_scale]
    have w := omegaHaarCompletion_reminimize_nested_up p _ _ nested (ffLateralOut p site o)
    rw [e] at w
    rw [w]

theorem cancel (x y : H p) : D p (A p x y) y = x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_assoc,add_neg_cancel,add_zero]

theorem exchange (x : H p) (hx : P p wide x = P p vis x) (m t : R) :
    cellRead p (addCell p x m) = S p m (V p) ∧
    addCell p (clean p (addCell p x m)) t = addCell p x t := by
    have e : cellRead p (addCell p x m) = S p m (V p) := by
        unfold cellRead addCell
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
            omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
            (internal p).1,(internal p).2,omegaHaarCompletion_scale_zeroVector,
            omegaHaarCompletion_add_zero,hx,omegaHaarCompletion_add_comm,cancel]
    refine ⟨e,?_⟩
    rw [clean,e]
    exact congrArg (fun z => addCell p z t) (cancel p x (S p m (V p)))

theorem transverseOrth (x : H p) (hx : P p wide x = P p vis x) : B p x (V p) = 𝟘 := by
    calc
        _ = B p x (P p wide (V p)) := by rw [(internal p).1]
        _ = B p (P p wide x) (V p) := by rw [omegaHaarCompletion_reminimize_selfAdjoint]
        _ = B p x (P p vis (V p)) := by rw [hx,omegaHaarCompletion_reminimize_selfAdjoint]
        _ = 𝟘 := by rw [(internal p).2,omegaHaarCompletion_pair_zero_right]

theorem sumEnergy (x y : H p) (h : B p x y = 𝟘) :
    E p (A p x y) = E p x + E p y := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p y x,h,zero_add,add_zero,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem cellEnergy (x : H p) (hx : P p wide x = P p vis x) (t : R) :
    E p (addCell p x t) = E p x + t*t*E p (V p) := by
    unfold addCell
    rw [sumEnergy,omegaHaarCompletion_energy_scale]
    rw [omegaHaarCompletion_pair_scale_right,transverseOrth p x hx,mul_zero]

def eighth : R := ofQ (eps (K := QStar) (s i2))
def seven (q : R) (xs : List R) := q::q::q::q::q::q::q::xs
def code (t : R) (xs : List R) := seven (eighth*t) xs
def weight (t : R) := t*t*E p (V p)

theorem sevenEighths :
    𝟙 + -eighth = eighth+(eighth+(eighth+(eighth+(eighth+(eighth+eighth))))) := by
    let q := eps (K := QStar) (s i2)
    have h : q+(q+(q+(q+(q+(q+(q+q)))))) = 𝟙 :=
        by
            have f : ((q+q)+(q+q))+((q+q)+(q+q)) = 𝟙 := by
                unfold q
                rw [eps_succ_add,eps_succ_add,eps_succ_add,eps_zero]
            simp only [add_assoc] at f
            exact f
    have e : eighth+(eighth+(eighth+(eighth+(eighth+(eighth+(eighth+eighth)))))) = 𝟙 := by
        unfold eighth
        simp only [← ofQ_add]
        exact (congrArg ofQ h).trans ofQ_one
    rw [← e,add_comm eighth,add_assoc,add_neg_cancel,add_zero]

theorem normalized (t z : R) :
    let q := (eighth*t)*(eighth*t)
    q+(q+(q+(q+(q+(q+(q+z)))))) = weight p t + z := by
    unfold weight V
    rw [ff_record_foreign_transverse_energy p site _ (by decide),ff_record_binary_ternary_angle site rfl]
    change _ = t*t*((𝟙 + -eighth)*eighth)+z
    rw [sevenEighths]
    have f (v : R) : (v*t)*(v*t) = t*t*(v*v) := by
        rw [mul_mul_mul_comm,mul_comm (v*v)]
    rw [f]
    simp only [right_distrib,left_distrib,add_assoc]

theorem trainCost (j : TreeN) (t : R) (xs : List R) :
    E p (T p rail j (code t xs)) = weight p t + E p (T p rail o xs) := by
    rw [ff_drp_train_input_energy_exact,ff_drp_train_input_energy_exact]
    exact normalized p t (ffDRPTrainInputEnergy xs)

theorem drainCost (t : R) (xs : List R) :
    E p (ffDRPBank p rail o (code t xs)) = weight p t + E p (ffDRPBank p rail o xs) := by
    rw [ff_drp_bank_energy,ff_drp_bank_energy]
    exact normalized p t (ffDRPSquareSum xs)

theorem feedFixed (j : TreeN) (xs : List R) :
    P p feed (T p rail j xs) = T p rail j xs := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons a xs ih =>
        have e : P p feed (ffLateralIn p rail j) = ffLateralIn p rail j :=
            ff_buffer_read_same p rail.node rail.arity rail.inlet j
        rw [ffDRPTrain,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,e,ih]

theorem drainFixed (j : TreeN) (xs : List R) :
    P p drain (ffDRPBank p rail j xs) = ffDRPBank p rail j xs := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons a xs ih =>
        have e : P p drain (ffLateralOut p rail (s j)) = ffLateralOut p rail (s j) :=
            ff_buffer_read_same p rail.node rail.arity rail.out (s j)
        rw [ffDRPBank,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,e,ih]

def quiet (x : H p) := P p lab x = x ∧ P p feed x = Z p ∧ P p drain x = Z p

theorem sector (a : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE a lab)
    (hf : R251EdgeDisjoint feed a) (hd : R251EdgeDisjoint drain a)
    (x : H p) (e : P p a x = x) : quiet p x := by
    unfold quiet
    rw [← e]
    exact ⟨inside p a ha x,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hf,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd⟩

theorem wideQuiet (x : H p) (h : P p wide x = x) : quiet p x := by
    apply sector p wide (omegaHaarAnchorLE_trans _ _ _ wideCore covers.1) _ _ x h
    · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node (s k) o (by decide))
    · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node k o (by decide))

theorem quietAdd {x y : H p} (hx : quiet p x) (hy : quiet p y) : quiet p (A p x y) := by
    unfold quiet
    simp only [omegaHaarCompletion_reminimize_add,hx.1,hy.1,hx.2.1,hx.2.2,hy.2.1,hy.2.2,
        omegaHaarCompletion_add_zero,and_self]

theorem quietScale {x : H p} (hx : quiet p x) (t : R) : quiet p (S p t x) := by
    unfold quiet
    simp only [omegaHaarCompletion_reminimize_scale,hx.1,hx.2.1,hx.2.2,
        omegaHaarCompletion_scale_zeroVector,and_self]

theorem quietZero : quiet p (Z p) := by
    unfold quiet
    simp only [omegaHaarCompletion_reminimize_zero,and_self]

theorem stageQuiet (a t : R) (xs bs : List R) :
    quiet p (ffDRPState p site TreeN.one a t xs bs) := by
    have q (j : TreeN) : quiet p (ffLateralOut p site j) := by
        apply wideQuiet
        have h : P p vis (ffLateralOut p site j) = ffLateralOut p site j :=
            ff_buffer_read_same p site.node site.arity site.out j
        rw [← h,omegaHaarCompletion_reminimize_nested_up p _ _ nested]
    have r (j : TreeN) : quiet p (ffLateralIn p site j) := by
        apply sector p (inlet site) (omegaHaarAnchorLE_trans _ _ _ covers.2.2.2.1 covers.1) _ _ _
            (ff_buffer_read_same p site.node site.arity site.inlet j)
        · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node (s k) (s o) (by decide))
        · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node k (s o) (by decide))
    have h (j : TreeN) : quiet p (T p site j xs) := by
        induction xs generalizing j with
        | nil => exact quietZero p
        | cons a xs ih => exact quietAdd p (quietScale p (r j) a) (ih (s j))
    have l (j : TreeN) : quiet p (ffDRPBank p site j bs) := by
        induction bs generalizing j with
        | nil => exact quietZero p
        | cons a bs ih => exact quietAdd p (quietScale p (q (s j)) a) (ih (s j))
    exact quietAdd p (quietAdd p (quietScale p (q o) a)
        (quietScale p (wideQuiet p _ (internal p).1) t)) (quietAdd p (h o) (l o))

def bare (x : H p) := quiet p x ∧ P p wide x = P p vis x

theorem bareAdd {x y : H p} (hx : bare p x) (hy : bare p y) : bare p (A p x y) := by
    refine ⟨quietAdd p hx.1 hy.1,?_⟩
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,hx.2,hy.2]

theorem bareScale {x : H p} (hx : bare p x) (t : R) : bare p (S p t x) := by
    refine ⟨quietScale p hx.1 t,?_⟩
    rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,hx.2]

theorem bareZero : bare p (Z p) := by
    exact ⟨quietZero p,by rw [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_reminimize_zero]⟩

theorem armBare (j : TreeN) : bare p (ffLateralOut p site j) := by
    have e : P p vis (ffLateralOut p site j) = ffLateralOut p site j :=
        ff_buffer_read_same p site.node site.arity site.out j
    have w := omegaHaarCompletion_reminimize_nested_up p _ _ nested (ffLateralOut p site j)
    rw [e] at w
    exact ⟨wideQuiet p _ w,w.trans e.symm⟩

theorem otherBare (a : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE a core)
    (hf : R251EdgeDisjoint feed a) (hd : R251EdgeDisjoint drain a)
    (hw : R251EdgeDisjoint wide a) (x : H p) (e : P p a x = x) : bare p x := by
    refine ⟨sector p a (omegaHaarAnchorLE_trans _ _ _ ha covers.1) hf hd x e,?_⟩
    have w : P p wide x = Z p := by
        rw [← e,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hw]
    rw [← omegaHaarCompletion_reminimize_nested_down p _ _ nested x,w,omegaHaarCompletion_reminimize_zero]

theorem trainBare (j : TreeN) (xs : List R) : bare p (T p site j xs) := by
    induction xs generalizing j with
    | nil => exact bareZero p
    | cons a xs ih =>
        refine bareAdd p (bareScale p ?_ a) (ih (s j))
        apply otherBare p (inlet site) covers.2.2.2.1 _ _ _ _
            (ff_buffer_read_same p site.node site.arity site.inlet j)
        · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node (s k) (s o) (by decide))
        · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node k (s o) (by decide))
        · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node o (s o) (by decide))

theorem recordBare (b : Bool) (j : TreeN) : bare p (ffDRPRegisterMode p site b j) := by
    let l := ffDRPRegisterLane site b
    apply otherBare p (C site b) (covers.2.2.2.2.2.2 b) _ _ _ _
        (ff_buffer_read_same p l.node l.arity l.out j)
    all_goals
        cases b <;> apply r188SeparatedCones_disjoint <;>
            exact omega_distinct_child_cones o site.node _ _ (by decide)

local notation "ST" => ffDRPStoredTrain
theorem storedBare (j : TreeN) (xs : List (R × R)) : bare p (ST p site j xs) := by
    induction xs generalizing j with
    | nil => exact bareZero p
    | cons v xs ih =>
        have e (b : Bool) := bareAdd p (recordBare p b j) (recordBare p b (s j))
        exact bareAdd p (bareAdd p (bareScale p (e false) v.1)
            (bareScale p (e true) v.2)) (ih (s (s j)))

def body (x : R) (xs bs : List R) (old : List (R × R)) :=
    A p (ffDRPState p site TreeN.one x 𝟘 xs bs) (ST p site i2 old)

theorem bodyBare (x : R) (xs bs : List R) (old : List (R × R)) :
    bare p (body p x xs bs old) := by
    have l (j : TreeN) : bare p (ffDRPBank p site j bs) := by
        induction bs generalizing j with
        | nil => exact bareZero p
        | cons a bs ih => exact bareAdd p (bareScale p (armBare p (s j)) a) (ih (s j))
    unfold body ffDRPState
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    exact bareAdd p (bareAdd p (bareScale p (armBare p o) x)
        (bareAdd p (trainBare p o xs) (l o))) (storedBare p i2 old)

theorem bodyCell (x t : R) (xs bs : List R) (old : List (R × R)) :
    addCell p (body p x xs bs old) t =
    A p (ffDRPState p site TreeN.one x t xs bs) (ST p site i2 old) := by
    unfold body addCell ffDRPState V
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    have f (a b c : H p) : A p (A p a b) c = A p (A p a c) b := by
        rw [omegaHaarCompletion_add_assoc,omegaHaarCompletion_add_assoc,omegaHaarCompletion_add_comm p b c]
    rw [f _ (ST p site i2 old),f _ (A p (T p site o xs) _)]

def world (x : H p) (xs ys : List R) :=
    A p (A p x (T p rail o xs)) (ffDRPBank p rail o ys)

theorem worldEnergy (x : H p) (hx : quiet p x) (xs ys : List R) :
    E p (world p x xs ys) = E p x + E p (T p rail o xs) + E p (ffDRPBank p rail o ys) := by
    have a : B p x (T p rail o xs) = 𝟘 := by
        rw [← feedFixed p o xs,← omegaHaarCompletion_reminimize_selfAdjoint,hx.2.1,
            omegaHaarCompletion_pair_zero_left]
    have b : B p x (ffDRPBank p rail o ys) = 𝟘 := by
        rw [← drainFixed p o ys,← omegaHaarCompletion_reminimize_selfAdjoint,hx.2.2,
            omegaHaarCompletion_pair_zero_left]
    have e : B p (T p rail o xs) (ffDRPBank p rail o ys) = 𝟘 := by
        rw [← feedFixed p o xs,← drainFixed p o ys]
        exact omegaHaarCompletion_reminimize_disjoint_pair_zero p _ _ _ _ split
    rw [world,sumEnergy,sumEnergy p _ _ a]
    rw [omegaHaarCompletion_pair_add_left,b,e,zero_add]

theorem worldInside (x : H p) (hx : quiet p x) (xs ys : List R) :
    P p lab (world p x xs ys) = world p x xs ys := by
    have f := inside p feed covers.2.1 (T p rail o xs)
    have d := inside p drain covers.2.2.1 (ffDRPBank p rail o ys)
    rw [feedFixed] at f
    rw [drainFixed] at d
    unfold world
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,hx.1,f,d]

def uniform (t : R) : Nat → List R
    | 0 => []
    | n+1 => code t (uniform t n)

theorem reverseFeed (t : R) (n : Nat) :
    omegaHaarCompletion_reflection p drain (T p rail o (uniform t n)) =
      T p rail o (uniform (-t) n) := by
    have z : P p drain (T p rail o (uniform t n)) = Z p := by
        rw [← feedFixed p o (uniform t n)]
        exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
            (r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node k (s k) (by decide)))
    unfold omegaHaarCompletion_reflection
    rw [z,omegaHaarCompletion_scale_zeroVector]
    apply omegaHaarCompletion_pair_ext p
    intro v
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,zero_add]
    clear z
    have r (j : TreeN) : B p v (T p rail j (uniform (-t) n)) =
        -(B p v (T p rail j (uniform t n))) := by
        induction n generalizing j with
        | zero => rw [uniform,uniform,ffDRPTrain,omegaHaarCompletion_pair_zero_right,neg_zero]
        | succ n ih =>
            rw [uniform,uniform]
            simp only [code,seven,ffDRPTrain,omegaHaarCompletion_pair_add_right,
                omegaHaarCompletion_pair_scale_right,mul_neg,neg_mul,ih,neg_add]
    exact (r o).symm

theorem flipEnergy (t : R) (n : Nat) :
    E p (T p rail o (uniform (-t) n)) = E p (T p rail o (uniform t n)) := by
    rw [← reverseFeed,omegaHaarCompletion_reflection_energy]

theorem balanced (x : H p) (h : bare p x) (m t : R) (n : Nat) (ys : List R) :
    E p (world p (addCell p x m) (uniform t (n+1)) ys) =
    E p (world p (addCell p x t) (uniform (-t) n) (code m ys)) := by
    have q (z : R) : quiet p (addCell p x z) := quietAdd p h.1 (quietScale p (wideQuiet p _ (internal p).1) z)
    rw [worldEnergy p _ (q m),worldEnergy p _ (q t),flipEnergy,uniform,trainCost,drainCost,
        cellEnergy p x h.2,cellEnergy p x h.2]
    unfold weight
    simp only [add_assoc]
    rw [add_left_comm (m*m*E p (V p)),add_left_comm (m*m*E p (V p))]


def half : R := ofQ (eps (K := QStar) (s o))
def mix (x y : R) := (half*(x+y),half*(x + -y))
theorem recovers (x y : R) :
    (mix x y).1 + (mix x y).2 = x ∧ (mix x y).1 + -(mix x y).2 = y := by
    have r (z : R) : half*(z+z) = z := by
        have h : half+half = 𝟙 := by
            unfold half
            rw [← ofQ_add,eps_succ_add o,eps_zero,ofQ_one]
        rw [left_distrib,← right_distrib,h,one_mul]
    change half*(x+y)+half*(x + -y) = x ∧ half*(x+y)+ -(half*(x + -y)) = y
    constructor
    · rw [← left_distrib,add_add_add_comm,add_neg_cancel,add_zero,r]
    · rw [← mul_neg,← left_distrib,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,r]

def bank (v : R × R) := [v.1+v.2,v.1 + -v.2]
def produced (x t y : R) := mix
    (ffDRPEmit site TreeN.one y (ffDRPNext site TreeN.one x t))
    (ffDRPEmit site TreeN.one x t)
def leftOver (x t y : R) := ffDRPNext site TreeN.one y (ffDRPNext site TreeN.one x t)

theorem advance (x t y z : R) (xs : List R) (v : R × R) (old : List (R × R)) :
    W p site TreeN.one (addCell p (body p x (y::z::xs) (bank v) old) t) =
    addCell p (body p z xs (bank (produced x t y)) (v::old)) (leftOver x t y) := by
    rw [bodyCell,bodyCell,ff_drp_protected_round_add,ff_drp_protected_train_advance p site rfl _ o]
    have f := ff_drp_protected_driven_block p site rfl TreeN.one (by decide) x t y z v.1 v.2 xs
    dsimp only at f
    unfold bank produced leftOver
    rw [f,(recovers _ _).1,(recovers _ _).2,omegaHaarCompletion_add_assoc]
    rfl

theorem systemEnergy (x t y z m : R) (xs : List R) (v : R × R) (old : List (R × R))
    (n : Nat) (ys : List R) :
    E p (world p (addCell p (body p x (y::z::xs) (bank v) old) m) (uniform t (n+1)) ys) =
    E p (world p (addCell p (body p z xs (bank (produced x t y)) (v::old))
        (leftOver x t y)) (uniform (-t) n) (code m ys)) := by
    rw [balanced p _ (bodyBare p _ _ _ _)]
    have q (a b : R) (us vs : List R) (rs : List (R × R)) :
        quiet p (addCell p (body p a us vs rs) b) :=
        quietAdd p (bodyBare p _ _ _ _).1 (quietScale p (wideQuiet p _ (internal p).1) b)
    rw [worldEnergy p _ (q _ _ _ _ _),worldEnergy p _ (q _ _ _ _ _),
        ← advance,conserved p site rfl]

def q8 := eps (K := QStar) (s i2)
def normQ := (𝟙 + -q8)*q8

theorem unitV : B p (V p) (V p) = ofQ normQ := by
    rw [omegaHaarCompletion_pair_self,V,ff_record_foreign_transverse_energy p site _ (by decide),
        ff_record_binary_ternary_angle site rfl,normQ,ofQ_mul,ofQ_add,ofQ_neg,ofQ_one]
    rfl

theorem q8ne : q8 ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
theorem normNe : normQ ≠ 𝟘 :=
    mul_ne_zero' (of_decide_eq_false (inst := decEqK _ _) rfl) q8ne

theorem undo (q : QStar) (h : q ≠ 𝟘) (t : R) : (t*ofQ q)*ofQ (inv q) = t := by
    rw [mul_assoc,← ofQ_mul,mul_inv_cancel q h,ofQ_one,mul_one]

def residue (x : H p) := B p (V p) x * ofQ (inv normQ)
def mouth (x : H p) := B p (ffLateralIn p rail o) x * ofQ (inv q8)

theorem residueExact (x : H p) (h : bare p x) (t : R) : residue p (addCell p x t) = t := by
    rw [residue,addCell,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p _ x,
        transverseOrth p x h.2,zero_add,omegaHaarCompletion_pair_scale_right,unitV,undo _ normNe]

theorem mouthExact (t : R) (xs : List R) : mouth p (T p rail o (code t xs)) = t := by
    have r (j : TreeN) (ys : List R) (h : TreeN.PathLT o j) :
        B p (ffLateralIn p rail o) (T p rail j ys) = 𝟘 := by
        induction ys generalizing j with
        | nil => exact omegaHaarCompletion_pair_zero_right p _
        | cons a ys ih =>
            have e : B p (ffLateralIn p rail o) (ffLateralIn p rail j) = 𝟘 :=
                (ff_buffer_arm_gram p rail.node rail.arity rail.inlet).2 o j
                    (fun he => TreeN.lt_irrefl _ (he ▸ h))
            rw [ffDRPTrain,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
                e,ih (s j) (TreeN.lt_trans h (TreeN.lt_succ_self j)),mul_zero,add_zero]
    have g : B p (ffLateralIn p rail o) (ffLateralIn p rail o) = 𝟙 :=
        (ff_buffer_arm_gram p rail.node rail.arity rail.inlet).1 o
    rw [mouth,code,seven,ffDRPTrain,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,g,mul_one,r _ _ (TreeN.lt_succ_self o),
        add_zero,mul_comm eighth]
    exact undo q8 q8ne t

def active (x : H p) := D p (D p x (P p drain x)) (P p feed x)
theorem unpack (x : H p) (hx : quiet p x) (xs ys : List R) :
    P p feed (world p x xs ys) = T p rail o xs ∧
    P p drain (world p x xs ys) = ffDRPBank p rail o ys ∧ active p (world p x xs ys) = x := by
    have f : P p feed (ffDRPBank p rail o ys) = Z p := by
        rw [← drainFixed p o ys]
        exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ split
    have d : P p drain (T p rail o xs) = Z p := by
        rw [← feedFixed p o xs]
        exact omegaHaarCompletion_reminimize_disjoint_zero p _ _ _
            (r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node k (s k) (by decide)))
    unfold active world
    simp only [omegaHaarCompletion_reminimize_add,feedFixed,drainFixed,hx.2.1,hx.2.2,
        f,d,omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero,cancel,and_self]

def move (x : H p) := ffRecordMixedStep p rail k x
def moveSeven (x : H p) := move p (move p (move p (move p (move p (move p (move p x))))))

theorem takeSeven (t : R) (xs : List R) :
    moveSeven p (D p (T p rail o (code t xs)) (T p rail o (code t []))) = T p rail o xs := by
    have f : T p rail o (code t xs) =
        A p (T p rail o (code t [])) (T p rail (s k) xs) := by
        simp only [code,seven,ffDRPTrain,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_assoc]
    rw [f,omegaHaarCompletion_add_comm,cancel]
    unfold moveSeven move
    simp only [ff_drp_train_advance]

theorem putSeven (m : R) (ys : List R) :
    A p (ffDRPBank p rail o (code m [])) (moveSeven p (ffDRPBank p rail o ys)) =
        ffDRPBank p rail o (code m ys) := by
    unfold moveSeven move
    simp only [ff_drp_bank_advance p rail k (TreeN.le_refl k)]
    simp only [code,seven,ffDRPBank,omegaHaarCompletion_add_zero,omegaHaarCompletion_add_assoc]

def dynamics (cut : OmegaHaarAnchorIndex) (w : H p) : H p :=
    let x := active p w
    let f := P p feed w
    let t := mouth p f
    let m := residue p x
    A p (A p (W p site TreeN.one (addCell p (clean p x) t))
        (omegaHaarCompletion_reflection p cut (moveSeven p (D p f (T p rail o (code t []))))))
        (A p (ffDRPBank p rail o (code m [])) (moveSeven p (P p drain w)))

def step := dynamics p drain

theorem cellQuiet (x : H p) (h : bare p x) (t : R) : quiet p (addCell p x t) :=
    quietAdd p h.1 (quietScale p (wideQuiet p _ (internal p).1) t)

theorem evolve (x : H p) (h : bare p x) (m t : R) (n : Nat) (ys : List R) :
    step p (world p (addCell p x m) (uniform t (n+1)) ys) =
    world p (W p site TreeN.one (addCell p x t)) (uniform (-t) n) (code m ys) := by
    obtain ⟨f,d,a⟩ := unpack p _ (cellQuiet p x h m) (uniform t (n+1)) ys
    unfold step dynamics
    dsimp only
    rw [a,f,d,uniform,mouthExact,residueExact p x h,(exchange p x h.2 m t).2,
        takeSeven,reverseFeed,putSeven]
    rfl

theorem exhausted (x : H p) (h : bare p x) (m : R) (ys : List R) :
    step p (world p (addCell p x m) [] ys) =
    world p (W p site TreeN.one (addCell p x 𝟘)) [] (code m ys) := by
    have e : uniform 𝟘 (0+1) = code 𝟘 [] := rfl
    have z : T p rail o (uniform 𝟘 (0+1)) = T p rail o [] := by
        rw [e]
        simp only [code,seven,mul_zero,ffDRPTrain,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_add_zero]
    have r := evolve p x h m 𝟘 0 ys
    unfold world at *
    rw [z] at r
    exact r

def frame (x m : R) (xs : List R) (v : R × R) (old : List (R × R))
    (fs ys : List R) := world p (addCell p (body p x xs (bank v) old) m) fs ys

theorem located (x m : R) (xs : List R) (v : R × R) (old : List (R × R)) (fs ys : List R) :
    P p lab (frame p x m xs v old fs ys) = frame p x m xs v old fs ys :=
    worldInside p _ (cellQuiet p _ (bodyBare p _ _ _ _) m) fs ys

theorem tick (x t y z m : R) (xs : List R) (v : R × R) (old : List (R × R))
    (n : Nat) (ys : List R) :
    step p (frame p x m (y::z::xs) v old (uniform t (n+1)) ys) =
    frame p z (leftOver x t y) xs (produced x t y) (v::old) (uniform (-t) n) (code m ys) := by
    unfold frame
    rw [evolve p _ (bodyBare p _ _ _ _),advance]

theorem conservedTick (x t y z m : R) (xs : List R) (v : R × R) (old : List (R × R))
    (n : Nat) (ys : List R) :
    let w := frame p x m (y::z::xs) v old (uniform t (n+1)) ys
    E p (step p w) = E p w := by
    dsimp only
    rw [tick]
    exact (systemEnergy p x t y z m xs v old n ys).symm

def blank : R × R := (𝟘,𝟘)

theorem idle (m : R) (v : R × R) (old : List (R × R)) (ys : List R) :
    step p (frame p 𝟘 m [] v old [] ys) =
    frame p 𝟘 𝟘 [] blank (v::old) [] (code m ys) := by
    have pad : body p 𝟘 [𝟘,𝟘] (bank v) old = body p 𝟘 [] (bank v) old := by
        simp only [body,ffDRPState,ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    have e : leftOver 𝟘 𝟘 𝟘 = 𝟘 := by
        simp only [leftOver,ffDRPNext,zero_mul,zero_add]
    have r : produced 𝟘 𝟘 𝟘 = blank := by
        simp only [produced,ffDRPNext,ffDRPEmit,mix,mul_zero,zero_mul,zero_add,neg_zero,blank]
    unfold frame
    rw [exhausted p _ (bodyBare p _ _ _ _),← pad,advance,e,r]

def letterA : R × R := (ofQ plus,𝟘)
def letterB : R × R := (𝟘,ofQ minus)

theorem equalMix (z : R) : mix z z = (z,𝟘) ∧ mix z (-z) = (𝟘,z) := by
    have h : half+half = 𝟙 := by
        unfold half
        rw [← ofQ_add,eps_succ_add o,eps_zero,ofQ_one]
    have e : half*(z+z) = z := by rw [left_distrib,← right_distrib,h,one_mul]
    simp only [mix,neg_neg,add_neg_cancel,mul_zero,e,and_self]

theorem twoSigns :
    produced (ofQ a) (ofQ c) (ofQ u) = letterA ∧
    produced (ofQ a) (-(ofQ c)) (ofQ u) = letterB := by
    have r (q : QStar) : produced (ofQ a) (ofQ q) (ofQ u) =
        mix (pairOut site q).1 (pairOut site q).2 := rfl
    rw [← ofQ_neg,r,r,(signs site rfl).1,(signs site rfl).2]
    exact ⟨(equalMix _).1,(equalMix _).2⟩

theorem idleEnergy (m : R) (v : R × R) (old : List (R × R)) (ys : List R) :
    let w := frame p 𝟘 m [] v old [] ys
    E p (step p w) = E p w := by
    have pad : frame p 𝟘 m [𝟘,𝟘] v old (uniform 𝟘 1) ys = frame p 𝟘 m [] v old [] ys := by
        simp only [frame,body,world,ffDRPState,uniform,code,seven,mul_zero,
            ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
    have h := conservedTick p 𝟘 𝟘 𝟘 𝟘 m [] v old 0 ys
    dsimp only at h
    rw [pad] at h
    exact h

def port : Nat → R
    | 0 => 𝟘
    | _+1 => ofQ a
def pulses : Nat → List R
    | 0 => []
    | n+1 => ofQ u :: port n :: pulses n
def start (n : Nat) := frame p (port n) 𝟘 (pulses n) blank [] (uniform (ofQ c) n) []
def run : Nat → H p → H p
    | 0, w => w
    | n+1, w => run n (step p w)

def isLetter (v : R × R) := v = letterA ∨ v = letterB

theorem signsClosed {t : R} (h : t = ofQ c ∨ t = -ofQ c) :
    isLetter (produced (ofQ a) t (ofQ u)) ∧ (-t = ofQ c ∨ -t = -ofQ c) := by
    cases h with
    | inl e => rw [e]; exact ⟨Or.inl twoSigns.1,Or.inr rfl⟩
    | inr e => rw [e,neg_neg]; exact ⟨Or.inr twoSigns.2,Or.inl rfl⟩

theorem single (v : R × R) (h : isLetter v) :
    (v.1 ≠ 𝟘 ∧ v.2 = 𝟘) ∨ (v.1 = 𝟘 ∧ v.2 ≠ 𝟘) := by
    have f (q : QStar) (hq : q ≠ 𝟘) : ofQ q ≠ (𝟘 : R) := by
        intro e
        have r := energyPos q hq
        rw [e,zero_mul,zero_mul] at r
        exact TreeR.lt_irrefl _ r
    cases h with
    | inl e => rw [e]; exact Or.inl ⟨f _ nonzero.1,rfl⟩
    | inr e => rw [e]; exact Or.inr ⟨rfl,f _ nonzero.2⟩

def sequenceOf (t : R) : Nat → List (R × R) → List (R × R)
    | 0, old => old
    | n+1, old => sequenceOf (-t) n (produced (ofQ a) t (ofQ u)::old)

theorem trace (n : Nat) (m t : R) (v : R × R) (old : List (R × R)) (ys : List R) :
    let w := frame p (port n) m (pulses n) v old (uniform t n) ys
    ∃ ds, run p (n+1) w =
        frame p 𝟘 𝟘 [] blank (sequenceOf t n (v::old)) [] ds ∧
        E p (run p (n+1) w) = E p w := by
    induction n generalizing m t v old ys with
    | zero =>
        exact ⟨code m ys,idle p m v old ys,idleEnergy p m v old ys⟩
    | succ n ih =>
        dsimp only [port,pulses]
        rw [run,tick]
        obtain ⟨ds,h,e⟩ := ih (leftOver (ofQ a) t (ofQ u)) (-t)
            (produced (ofQ a) t (ofQ u)) (v::old) (code m ys)
        exact ⟨ds,h,e.trans (systemEnergy p (ofQ a) t (ofQ u) (port n) m (pulses n)
            v old n ys).symm⟩

theorem pairPattern (n : Nat) (old : List (R × R)) :
    sequenceOf (ofQ c) (n+2) old = sequenceOf (ofQ c) n (letterB::letterA::old) := by
    rw [sequenceOf,sequenceOf,neg_neg,twoSigns.1,twoSigns.2]

theorem recordProjection (x m : R) (xs : List R) (v : R × R) (old : List (R × R))
    (fs ys : List R) (b : Bool) :
    P p (C site b) (frame p x m xs v old fs ys) = P p (C site b) (ST p site i2 old) := by
    have f : R251EdgeDisjoint (C site b) feed := by
        cases b <;> apply r188SeparatedCones_disjoint <;>
            exact omega_distinct_child_cones o site.node _ _ (by decide)
    have d : R251EdgeDisjoint (C site b) drain := by
        cases b <;> apply r188SeparatedCones_disjoint <;>
            exact omega_distinct_child_cones o site.node _ _ (by decide)
    have h : P p (C site b) (T p rail o fs) = Z p := by
        rw [← feedFixed p o fs,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ f]
    have r : P p (C site b) (ffDRPBank p rail o ys) = Z p := by
        rw [← drainFixed p o ys,omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ d]
    rw [frame,world,bodyCell,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_add,dark p site _ rfl,h,r,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_add_zero]

theorem experiment (n : Nat) :
    ∃ ds, run p (n+1) (start p n) = frame p 𝟘 𝟘 [] blank (sequenceOf (ofQ c) n [blank]) [] ds ∧
        E p (run p (n+1) (start p n)) = E p (start p n) :=
    trace p n 𝟘 (ofQ c) blank [] []

theorem noEcho (j : Nat) (old : List (R × R)) (ys : List R) :
    ∃ ds, run p j (frame p 𝟘 𝟘 [] blank old [] ys) =
        frame p 𝟘 𝟘 [] blank (List.replicate j blank ++ old) [] ds ∧
        E p (run p j (frame p 𝟘 𝟘 [] blank old [] ys)) = E p (frame p 𝟘 𝟘 [] blank old [] ys) := by
    induction j generalizing old ys with
    | zero => exact ⟨ys,rfl,rfl⟩
    | succ j ih =>
        rw [run,idle,List.replicate_succ']
        obtain ⟨ds,h,e⟩ := ih (blank::old) (code 𝟘 ys)
        rw [List.append_assoc,List.singleton_append]
        refine ⟨ds,h,e.trans ?_⟩
        have z := idleEnergy p 𝟘 blank old ys
        dsimp only at z
        rw [idle] at z
        exact z

theorem unchanged (xs : List R) :
    omegaHaarCompletion_reflection p feed (T p rail o xs) = T p rail o xs := by
    unfold omegaHaarCompletion_reflection
    rw [feedFixed,omegaRealTwo,omegaHaarCompletion_scale_add_scalar,omegaHaarCompletion_scale_one,cancel]

theorem alternative (x t y z m : R) (xs : List R) (v : R × R) (old : List (R × R))
    (n : Nat) (ys : List R) :
    dynamics p feed (frame p x m (y::z::xs) v old (uniform t (n+1)) ys) =
    frame p z (leftOver x t y) xs (produced x t y) (v::old) (uniform t n) (code m ys) := by
    let r := body p x (y::z::xs) (bank v) old
    have h : bare p r := bodyBare p _ _ _ _
    obtain ⟨f,d,a⟩ := unpack p _ (cellQuiet p r h m) (uniform t (n+1)) ys
    unfold dynamics frame
    dsimp only [r] at f d a ⊢
    rw [a,f,d,uniform,mouthExact,residueExact p _ (bodyBare p _ _ _ _),
        (exchange p _ (bodyBare p _ _ _ _).2 m t).2,takeSeven,unchanged,putSeven,advance]
    rfl

theorem alternativeEnergy (x t y z m : R) (xs : List R) (v : R × R) (old : List (R × R))
    (n : Nat) (ys : List R) :
    let w := frame p x m (y::z::xs) v old (uniform t (n+1)) ys
    E p (dynamics p feed w) = E p w := by
    dsimp only
    rw [alternative,← conservedTick p x t y z m xs v old n ys,tick]
    unfold frame
    rw [worldEnergy p _ (cellQuiet p _ (bodyBare p _ _ _ _) _),
        worldEnergy p _ (cellQuiet p _ (bodyBare p _ _ _ _) _),flipEnergy]

def newest (w : H p) (b : Bool) :=
    B p (ffDRPRegisterMode p site b i2) (P p (C site b) w)

theorem readHead (x m : R) (xs : List R) (v r : R × R) (old : List (R × R))
    (fs ys : List R) (b : Bool) :
    newest p (frame p x m xs v (r::old) fs ys) b = if b then r.2 else r.1 := by
    let l := ffDRPRegisterLane site b
    have g : ffCycleGram p (ffDRPRegisterMode p site b) :=
        ff_buffer_arm_gram p l.node l.arity l.out
    have h (z : R × R) (j : TreeN) :
        P p (C site b) (ffDRPStored p site z.1 z.2 j) =
        S p (if b then z.2 else z.1) (ffDRPRegisterPacket p site b j) := by
        cases b
        · exact (ff_drp_fixed_register_reads p site z.1 z.2 j).1
        · exact (ff_drp_fixed_register_reads p site z.1 z.2 j).2
    have e (j : TreeN) (hj : TreeN.PathLT i2 j) :
        B p (ffDRPRegisterMode p site b i2) (P p (C site b) (ST p site j old)) = 𝟘 := by
        induction old generalizing j with
        | nil => rw [ffDRPStoredTrain,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_pair_zero_right]
        | cons z zs ih =>
            have u := TreeN.lt_trans hj (TreeN.lt_succ_self j)
            rw [ffDRPStoredTrain,omegaHaarCompletion_reminimize_add,h z,omegaHaarCompletion_pair_add_right,
                ih _ (TreeN.lt_trans u (TreeN.lt_succ_self (s j))),
                omegaHaarCompletion_pair_scale_right,ffDRPRegisterPacket,omegaHaarCompletion_pair_add_right,
                g.2 _ _ (fun eq => TreeN.lt_irrefl _ (eq ▸ hj)),
                g.2 _ _ (fun eq => TreeN.lt_irrefl _ (eq ▸ u)),zero_add,mul_zero,zero_add]
    rw [newest,recordProjection,ffDRPStoredTrain,omegaHaarCompletion_reminimize_add,h r,
        omegaHaarCompletion_pair_add_right,e _ (by decide),omegaHaarCompletion_pair_scale_right,
        ffDRPRegisterPacket,omegaHaarCompletion_pair_add_right,g.1,g.2 _ _ (by decide),
        add_zero,add_zero,mul_one]

def sample (w : H p) := (newest p w false,newest p w true)

theorem observed (x m : R) (xs : List R) (v r : R × R) (old : List (R × R)) (fs ys : List R) :
    sample p (frame p x m xs v (r::old) fs ys) = r := by
    rw [sample,readHead,readHead]
    rfl

theorem comparison (n : Nat) :
    let w := start p (n+3)
    let f := dynamics p feed
    sample p (step p (step p w)) = letterA ∧
    sample p (step p (step p (step p w))) = letterB ∧
    sample p (f (f w)) = letterA ∧ sample p (f (f (f w))) = letterA := by
    dsimp only [start,pulses,port]
    rw [tick,tick,tick,alternative,alternative,alternative,observed,observed,observed,observed,
        twoSigns.1,twoSigns.2]
    exact ⟨rfl,rfl,rfl,rfl⟩

def drift : Nat → List R → List R
    | 0, xs => xs
    | n+1, xs => drift n (code 𝟘 xs)

def depth : Nat → TreeN → TreeN
    | 0, j => j
    | n+1, j => s (s (s (s (s (s (s (depth n j)))))))

theorem slide (n : Nat) (j : TreeN) (xs : List R) :
    ffDRPBank p rail j (drift n xs) = ffDRPBank p rail (depth n j) xs := by
    induction n generalizing xs with
    | zero => rfl
    | succ n ih =>
        rw [drift,ih,depth]
        simp only [code,seven,mul_zero,ffDRPBank,omegaHaarCompletion_scale_zero,
            omegaHaarCompletion_zero_add]

theorem after (n : Nat) (old : List (R × R)) (ys : List R) :
    P p drain (run p n (frame p 𝟘 𝟘 [] blank old [] ys)) =
        ffDRPBank p rail (depth n o) ys := by
    rw [← slide]
    induction n generalizing old ys with
    | zero =>
        exact (unpack p _ (cellQuiet p _ (bodyBare p _ _ _ _) _) [] ys).2.1
    | succ n ih =>
        rw [run,idle,ih,drift]

theorem succExtend {a b : TreeN} (h : TreeN.PathLE a b) : TreeN.PathLE a (s b) :=
    TreeN.le_of_lt (TreeN.lt_succ_of_le h)

theorem beyond (j : TreeN) :
    ∃ n : Nat, ∀ m : Nat, n ≤ m → TreeN.PathLE j (depth m o) := by
    induction j with
    | nil => exact ⟨0,fun _ _ => TreeN.zero_le _⟩
    | cons a j ih =>
        cases a
        obtain ⟨n,h⟩ := ih
        refine ⟨n+1,?_⟩
        intro m e
        cases m with
        | zero => exact False.elim (Nat.not_succ_le_zero _ e)
        | succ m =>
            have u := TreeN.succ_le_of_lt (TreeN.lt_succ_of_le (h m (Nat.le_of_succ_le_succ e)))
            rw [depth]
            exact succExtend (succExtend (succExtend
                (succExtend (succExtend (succExtend u)))))

theorem escape (j : TreeN) :
    ∃ n : Nat, ∀ m : Nat, n ≤ m → ∀ (old : List (R × R)) (ys : List R) (i : TreeN),
    TreeN.PathLE i j → B p (ffLateralOut p rail i)
        (P p drain (run p m (frame p 𝟘 𝟘 [] blank old [] ys))) = 𝟘 := by
    obtain ⟨n,h⟩ := beyond j
    refine ⟨n,?_⟩
    intro m e old ys i hi
    rw [after]
    have r (d : TreeN) (hd : TreeN.PathLE i d) :
        B p (ffLateralOut p rail i) (ffDRPBank p rail d ys) = 𝟘 := by
        induction ys generalizing d with
        | nil => exact omegaHaarCompletion_pair_zero_right p _
        | cons a ys ih =>
            have l := TreeN.lt_of_le_of_lt hd (TreeN.lt_succ_self d)
            have q : B p (ffLateralOut p rail i) (ffLateralOut p rail (s d)) = 𝟘 :=
                (ff_buffer_arm_gram p rail.node rail.arity rail.out).2 _ _
                    (fun he => TreeN.lt_irrefl _ (he ▸ l))
            rw [ffDRPBank,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
                q,mul_zero,zero_add,ih _ (TreeN.le_of_lt l)]
    exact r _ (TreeN.le_trans hi (h m e))

def globalStep (w : H p) :=
    A p (step p (P p lab w)) (omegaHaarCompletion_residual p lab w)

theorem exterior (x y : H p) (h : P p lab x = x) (g : P p lab (step p x) = step p x)
    (e : P p lab y = Z p) (u : E p (step p x) = E p x) :
    globalStep p (A p x y) = A p (step p x) y ∧
    omegaHaarCompletion_residual p lab (globalStep p (A p x y)) = y ∧
    E p (globalStep p (A p x y)) = E p (A p x y) := by
    have q (z : H p) (hz : P p lab z = z) :
        P p lab (A p z y) = z ∧ omegaHaarCompletion_residual p lab (A p z y) = y ∧
        E p (A p z y) = E p z + E p y := by
        have a : P p lab (A p z y) = z := by
            rw [omegaHaarCompletion_reminimize_add,hz,e,omegaHaarCompletion_add_zero]
        refine ⟨a,?_,sumEnergy p z y ?_⟩
        · unfold omegaHaarCompletion_residual
          rw [a,omegaHaarCompletion_add_comm p z y]
          exact cancel p y z
        · rw [← hz,omegaHaarCompletion_reminimize_selfAdjoint,e,omegaHaarCompletion_pair_zero_right]
    rw [globalStep,(q x h).1,(q x h).2.1,(q _ g).2.1,(q _ g).2.2,(q x h).2.2,u]
    exact ⟨rfl,rfl,rfl⟩

theorem matched (t u : R) (xs ys : List R) :
    ffDRPTrainPair (code t xs) (code u ys) =
    B p (S p t (V p)) (S p u (V p)) + ffDRPTrainPair xs ys := by
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        ← mul_assoc,omegaHaarCompletion_pair_self,V,ff_record_foreign_transverse_energy p site _ (by decide),
        ff_record_binary_ternary_angle site rfl]
    change _ = t*u*((𝟙 + -eighth)*eighth)+_
    rw [sevenEighths]
    have f : (eighth*t)*(eighth*u) = t*u*(eighth*eighth) := by
        rw [mul_mul_mul_comm,mul_comm (eighth*eighth)]
    simp only [code,seven,ffDRPTrainPair,f,right_distrib,left_distrib,add_assoc]

theorem pairExchange (m r t u : R) (xs ys zs ws : List R) :
    B p (S p m (V p)) (S p r (V p)) +
        B p (T p rail o (code t xs)) (T p rail o (code u ys)) +
        B p (ffDRPBank p rail o zs) (ffDRPBank p rail o ws) =
    B p (S p t (V p)) (S p u (V p)) +
        B p (omegaHaarCompletion_reflection p drain (T p rail o xs))
            (omegaHaarCompletion_reflection p drain (T p rail o ys)) +
        B p (ffDRPBank p rail o (code m zs)) (ffDRPBank p rail o (code r ws)) := by
    rw [omegaHaarCompletion_reflection_pair,ff_drp_train_pair,ff_drp_train_pair,
        ff_drp_bank_pair,ff_drp_bank_pair,matched p t u,matched p m r]
    simp only [add_assoc]
    rw [add_left_comm (B p (S p m _) _),add_left_comm (B p (S p m _) _)]

end CNNA.Lab
