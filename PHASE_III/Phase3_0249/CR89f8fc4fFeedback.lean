import Phase3_0249.CR89f8fc4fContrastBank
import Phase3_0248.CR3ae22482AutonomousWrites
import Phase3_0249.CR89f8fc4fChargeTurn

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.Feedback
open Energy ContrastBank AutonomousWrites

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => ffDRPRegisterCut
local notation "W" => ffDRPProtectedRound
local notation "F" => ffDRPRecordCoordinates
local notation "L" => ChargeTurn.Law
local notation "ch" => MemoryTrain.channel

abbrev Pair := (TreeR QStar × TreeR QStar)

def power (v : Pair) : R := v.1*v.1+v.2*v.2

def weight : List Pair → R
    | [] => 𝟘
    | v :: vs => power v + weight vs

def loadValue (xs : List Row) := weight (xs.map Prod.fst)

theorem load_nonneg (xs : List Row) : 𝟘 ≤ loadValue xs := by
    induction xs with
    | nil => exact TreeR.le_refl _
    | cons v xs ih =>
        have e := TreeR.add_le_add (TreeR.add_le_add (omegaReal_square_nonneg v.1.1)
            (omegaReal_square_nonneg v.1.2)) ih
        rw [zero_add,zero_add] at e
        exact e

def route (v : Pair) (a b : R) : Row := ((a*v.1,a*v.2),(b*v.1,b*v.2))

theorem route_zero (v : Pair) : route v 𝟙 𝟘 = (v,(𝟘,𝟘)) := by
    rw [route,one_mul,one_mul,zero_mul,zero_mul]

theorem route_full (v : Pair) : route v 𝟘 𝟙 = ((𝟘,𝟘),v) := by
    rw [route,one_mul,one_mul,zero_mul,zero_mul]

theorem exchange (v : Pair) (a b : R) :
    route v.swap a b = ((route v a b).1.swap,(route v a b).2.swap) := rfl

theorem routed_charge (v : Pair) {r a b : R} (e : L r a b) (c : Bool) :
    charge c (route v a b) = ch v c * ch v c * (𝟙+𝟙) := by
    have hc (z : R) : (a*z)*(a*z)+(b*z)*(b*z) = z*z := by
        rw [mul_mul_mul_comm a z a z,mul_mul_mul_comm b z b z,← right_distrib,ChargeTurn.norm e,one_mul]
    cases c
    · exact congrArg (fun t => t * (𝟙+𝟙)) (hc v.1)
    · exact congrArg (fun t => t * (𝟙+𝟙)) (hc v.2)

variable (p : N) (g : FFLateralSite) (f : TreeN)

def state (vs : List Pair) (xs : List Row) := A p (start p g f vs) (train p g o xs)

def Reads (x : H p) (xs : List Pair) : Prop :=
    ∀ c i, F p g x c i = MemoryTrain.profile xs c i

theorem state_cut (h : g.arity = o) (vs : List Pair) (xs : List Row) (c : Bool) :
    P p (C g c) (state p g f vs xs) = P p (C g c) (train p g o xs) := by
    rw [state,omegaHaarCompletion_reminimize_add,start_dark p g f h,omegaHaarCompletion_zero_add]

theorem state_read (h : g.arity = o) (vs : List Pair) (xs : List Row) :
    Reads p g (state p g f vs xs) (xs.map Prod.fst) := by
    intro c i
    rw [← ff_drp_record_coords_regional,state_cut p g f h,
        ff_drp_record_coords_regional,ContrastBank.read_all p g h]

theorem read_unique (x : H p) (xs ys : List Pair) (h : Reads p g x xs) (k : Reads p g x ys) :
    weight xs = weight ys := by
    have e (b : Bool) (i : TreeN) := (h b i).symm.trans (k b i)
    clear h k
    induction xs generalizing ys with
    | nil =>
        induction ys with
        | nil => rfl
        | cons a ys ih =>
            have u : (𝟘 : R) = a.1 := e false o
            have v : (𝟘 : R) = a.2 := e true o
            have t := ih (fun b i => e b (s i))
            rw [weight,weight,power,← u,← v,zero_mul,add_zero,zero_add]
            exact t
    | cons a xs ih =>
        cases ys with
        | nil =>
            have u : a.1 = 𝟘 := e false o
            have v : a.2 = 𝟘 := e true o
            have t := ih [] (fun b i => e b (s i))
            rw [weight,weight,power,u,v,zero_mul,add_zero,zero_add]
            exact t
        | cons b ys =>
            have u : a.1 = b.1 := e false o
            have v : a.2 = b.2 := e true o
            have t := ih ys (fun c i => e c (s i))
            rw [weight,weight,t,power,power,u,v]

def headPair (x : H p) : Pair :=
    (F p g (W p g f x) false o,F p g (W p g f x) true o)

def modified (x : H p) (a b : R) : H p :=
    let v := headPair p g f x
    A p (row p g o (route v a b))
        (D p (W p g f x) (row p g o (v,(𝟘,𝟘))))

def Step (x y : H p) : Prop :=
    ∃ xs a b, Reads p g x xs ∧ L (weight xs) a b ∧ y = modified p g f x a b

theorem deterministic (x y z : H p) (hy : Step p g f x y) (hz : Step p g f x z) : y = z := by
    obtain ⟨xs,a,b,h,e,rfl⟩ := hy
    obtain ⟨ys,u,v,k,d,rfl⟩ := hz
    rw [read_unique p g x xs ys h k] at e
    obtain ⟨rfl,rfl⟩ := ChargeTurn.unique e d
    rfl

theorem defined (x : H p) (xs : List Pair) (h : Reads p g x xs) : ∃ y, Step p g f x y := by
    obtain ⟨a,b,e⟩ := ChargeTurn.exists_turn (weight xs)
    exact ⟨_,xs,a,b,h,e,rfl⟩

theorem ordinary (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (v : Pair) (vs : List Pair) (xs : List Row) :
    W p g f (state p g f (v::vs) xs) = state p g f vs ((v,(𝟘,𝟘))::xs) := by
    unfold state
    rw [ff_drp_protected_round_add,ContrastBank.silent p g h,start,load,load_step p g f h hf,
        omegaHaarCompletion_add_assoc,train,row,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,omegaHaarCompletion_add_zero]
    rfl

theorem fresh (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (v : Pair) (vs : List Pair) (xs : List Row) :
    headPair p g f (state p g f (v::vs) xs) = v := by
    rw [headPair,ordinary p g f h hf,state_read p g f h vs _ false o,state_read p g f h vs _ true o]
    rfl

theorem route_step (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (v : Pair) (vs : List Pair) (xs : List Row) {a b : R} (e : L (loadValue xs) a b) :
    Step p g f (state p g f (v::vs) xs) (state p g f vs (route v a b::xs)) := by
    refine ⟨_,a,b,state_read p g f h _ _,e,?_⟩
    rw [modified,fresh p g f h hf,ordinary p g f h hf]
    dsimp only [state]
    rw [train,train]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right]
    rw [add_assoc (B p z (start p g f vs)) _ (-_), add_comm (B p z (row p g o (v,(𝟘,𝟘)))),
        add_assoc _ (B p z (row p g o (v,(𝟘,𝟘)))),add_neg_cancel,add_zero,add_left_comm]

end LocalStar.Rootless.Feedback
