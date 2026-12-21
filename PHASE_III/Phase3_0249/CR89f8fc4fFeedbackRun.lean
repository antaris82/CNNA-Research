import Phase3_0249.CR89f8fc4fFeedback

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.Feedback
open Energy ContrastBank AutonomousWrites

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => ffDRPRegisterCut
local notation "F" => ffDRPRecordCoordinates
local notation "L" => ChargeTurn.Law
local notation "ch" => MemoryTrain.channel
local notation "len" => MemoryOrigin.length

def free (v : Pair) : Row := (v,(𝟘,𝟘))
def diverted (v : Pair) : Row := ((𝟘,𝟘),v)

theorem weight_free (v : Pair) : loadValue [free v] = power v := by
    change power v + 𝟘 = _
    rw [add_zero]

theorem weight_diverted (v : Pair) (xs : List Row) :
    loadValue (diverted v::xs) = loadValue xs := by
    change (𝟘*𝟘+𝟘*𝟘) + loadValue xs = _
    rw [zero_mul,zero_add,zero_add]

theorem conserved_row (v : Pair) {r a b : R} (e : L r a b) :
    charge false (route v a b) + charge true (route v a b) =
    v.1*v.1*(𝟙+𝟙)+v.2*v.2*(𝟙+𝟙) := by
    rw [routed_charge v e,routed_charge v e]
    rfl

variable (p : N) (g : FFLateralSite) (f : TreeN)

theorem state_energy (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (vs : List Pair) (xs : List Row) :
    E p (state p g f vs xs) = cost vs + (total false xs + total true xs) := by
    let x := start p g f vs
    let z := train p g o xs
    have e : ffDRPBankProject p g x = Z p := by
        unfold ffDRPBankProject x
        rw [start_dark p g f h,start_dark p g f h,omegaHaarCompletion_add_zero]
    have eq : B p x z = 𝟘 := by
        rw [← show ffDRPBankProject p g z = z from captured p g o xs,
            ← ff_drp_bank_project_selfAdjoint,e,omegaHaarCompletion_pair_zero_left]
    have hx : E p x = cost vs := ledger p g f h hf vs o
    have hz := ContrastBank.energy p g o xs
    change E p (A p x z) = _
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_comm p z x,eq,add_zero,zero_add,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,hx]
    rw [← hz]

theorem exact_step (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (v : Pair) (vs : List Pair) (xs : List Row) (y : H p)
    (hy : Step p g f (state p g f (v::vs) xs) y) :
    E p y = E p (state p g f (v::vs) xs) ∧
    ∀ c, E p (P p (C g c) y) = ch v c * ch v c * (𝟙+𝟙) + total c xs := by
    obtain ⟨a,b,e⟩ := ChargeTurn.exists_turn (loadValue xs)
    rw [deterministic p g f _ _ _ hy (route_step p g f h hf v vs xs e)]
    constructor
    · rw [state_energy p g f h hf,state_energy p g f h hf,total,total,cost,add_add_add_comm,
        conserved_row v e,add_assoc,add_assoc (cost vs),add_assoc]
    · intro c
      rw [state_cut p g f h,cut_energy,total,routed_charge v e]

def Run : TreeN → H p → H p → Prop
    | [], x, y => x = y
    | _ :: k, x, y => ∃ z, Step p g f x z ∧ Run k z y

theorem run_unique (n : TreeN) (x y z : H p)
    (hy : Run p g f n x y) (hz : Run p g f n x z) : y = z := by
    induction n generalizing x with
    | nil => exact Eq.trans (Eq.symm hy) hz
    | cons c n ih =>
        rw [Run] at hy hz
        obtain ⟨u,hu,hy⟩ := hy
        obtain ⟨v,hv,hz⟩ := hz
        rw [deterministic p g f x u v hu hv] at hy
        exact ih v hy hz

theorem calibrated_tail (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (vs ts : List Pair) (xs : List Row) (hr : loadValue xs = 𝟙) :
    let x := state p g f (vs ++ ts) xs
    let y := state p g f ts (vs.reverse.map diverted ++ xs)
    Run p g f (len vs) x y ∧ E p x = E p y ∧ loadValue (vs.reverse.map diverted ++ xs) = 𝟙 := by
    induction vs generalizing xs with
    | nil => exact ⟨rfl,rfl,hr⟩
    | cons v vs ih =>
        have law : L (loadValue xs) 𝟘 𝟙 := by rw [hr]; exact ChargeTurn.full
        have h1 := route_step p g f h hf v (vs ++ ts) xs law
        rw [route_full] at h1
        have h2 := (exact_step p g f h hf v _ xs _ h1).1
        obtain ⟨r,e,t⟩ := ih (diverted v :: xs) ((weight_diverted v xs).trans hr)
        dsimp only
        rw [List.reverse_cons,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
        exact ⟨⟨_,h1,r⟩,h2.symm.trans e,t⟩

theorem calibrated_run (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (v : Pair) (hv : power v = 𝟙) (vs ts : List Pair) :
    let x := start p g f (v::(vs ++ ts))
    let y := state p g f ts (vs.reverse.map diverted ++ [free v])
    Run p g f (s (len vs)) x y ∧ E p x = E p y ∧
    Reads p g y ((vs.reverse.map (fun _ => (𝟘,𝟘))) ++ [v]) := by
    have h1 := route_step p g f h hf v (vs ++ ts) [] ChargeTurn.idle
    rw [route_zero] at h1
    have h2 := (exact_step p g f h hf v _ [] _ h1).1
    obtain ⟨r,e,_⟩ := calibrated_tail p g f h hf vs ts [free v] ((weight_free v).trans hv)
    have blank : state p g f (v::(vs ++ ts)) [] = start p g f (v::(vs ++ ts)) := by
        rw [state,train,omegaHaarCompletion_add_zero]
    rw [blank] at h1 h2
    refine ⟨⟨_,h1,r⟩,h2.symm.trans e,?_⟩
    have hh := state_read p g f h ts (vs.reverse.map diverted ++ [free v])
    rw [List.map_append,List.map_map,List.map_singleton] at hh
    exact hh

end LocalStar.Rootless.Feedback
