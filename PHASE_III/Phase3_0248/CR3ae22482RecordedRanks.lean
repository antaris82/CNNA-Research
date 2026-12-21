import Phase3_0248.CR3ae22482AutonomousWrites
import Phase3_0248.CR3ae22482TrainLedger

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.RecordedRanks
open Energy MemoryTrain AutonomousWrites

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode o
local notation "W" => ffDRPProtectedRounds
local notation "D" => ffDRPRecordCoordinates

def tally (b : Bool) : List Bool → TreeN
    | [] => o
    | c :: xs => if b = c then s (tally b xs) else tally b xs

def copies (b : Bool) : TreeN → List Bool
    | [] => []
    | _ :: k => b :: copies b k

def repeatWord (xs : List Bool) : TreeN → List Bool
    | [] => []
    | _ :: k => xs ++ repeatWord xs k

theorem tally_append (b : Bool) (xs ys : List Bool) :
    tally b (xs ++ ys) = tally b xs + tally b ys := by
    induction xs with
    | nil => rfl
    | cons c xs ih =>
        rw [List.cons_append,tally,tally,ih]
        by_cases e : b = c
        · rw [ite_eq_left e,ite_eq_left e,TreeN.succ_add]
        · rw [ite_eq_right e,ite_eq_right e]

theorem tally_copies (b : Bool) (k : TreeN) :
    tally b (copies b k) = k ∧ tally (!b) (copies b k) = o := by
    induction k with
    | nil => exact ⟨rfl,rfl⟩
    | cons c k ih =>
        cases c
        have hn : (!b) ≠ b := by cases b <;> decide +kernel
        rw [copies,tally,tally,ite_eq_left rfl,ite_eq_right hn,ih.1,ih.2]
        exact ⟨rfl,rfl⟩

theorem tally_repeat (b : Bool) (xs : List Bool) (k : TreeN) :
    tally b (repeatWord xs k) = k * tally b xs := by
    induction k with
    | nil => rfl
    | cons c k ih =>
        rw [repeatWord,tally_append,ih]
        rfl

variable (p : N) (g : FFLateralSite) (f : TreeN)

def record (xs : List Bool) :=
    let word := (xs.map pulse).reverse
    W p g f (start p g f word) (MemoryOrigin.length word)

def Counts (x : H p) (b : Bool) (m : TreeN) : Prop :=
    ∃ ys : List Bool, (∀ c k, D p g x c k = profile (ys.map pulse) c k) ∧ tally b ys = m

theorem recover_count (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (xs : List Bool) (b : Bool) (m : TreeN) :
    Counts p g (record p g f xs) b m ↔ m = tally b xs := by
    have e : record p g f xs = history p g xs := by
        unfold record
        rw [finish p g f h hf,List.reverse_reverse]
        rfl
    rw [e]
    constructor
    · rintro ⟨ys,hy,rfl⟩
      have hh := same_history p g h xs ys (fun c k => (hy c k).trans (read_all p g h _ c k).symm)
      rw [hh]
    · rintro rfl
      exact ⟨xs,read_all p g h _,rfl⟩

theorem conditional_frequency (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (b : Bool) (u v k : TreeN) (xs : List Bool)
    (hu : tally b xs = u) (hv : tally (!b) xs = v) :
    let x := record p g f (repeatWord xs k)
    (∀ m, Counts p g x b m ↔ m = k * u) ∧ (∀ m, Counts p g x (!b) m ↔ m = k * v) := by
    constructor
    · intro m
      rw [recover_count p g f h hf,tally_repeat,hu]
    · intro m
      rw [recover_count p g f h hf,tally_repeat,hv]

theorem realized_counts (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (b : Bool) (u v k : TreeN) :
    let x := record p g f (repeatWord (copies b u ++ copies (!b) v) k)
    (∀ m, Counts p g x b m ↔ m = k * u) ∧ (∀ m, Counts p g x (!b) m ↔ m = k * v) := by
    apply conditional_frequency p g f h hf
    · have he := (tally_copies (!b) v).2
      rw [Bool.not_not] at he
      rw [tally_append,(tally_copies b u).1,he,TreeN.add_zero]
    · rw [tally_append,(tally_copies b u).2,(tally_copies (!b) v).1,TreeN.zero_add]

theorem constant_count (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (b : Bool) (k m : TreeN) :
    Counts p g (record p g f (copies b k)) b m ↔ m = k := by
    rw [recover_count p g f h hf,(tally_copies b k).1]

theorem simultaneous (h : g.arity = o) (hf : TreeN.PathLE g.arity f)
    (ys : List (R × R)) (b : Bool) :
    TrainLedger.ProtectedWrite p g f (start p g f ((𝟙,𝟙)::ys)) o b := by
    refine ⟨𝟙,Ne.symm TreeR.zero_ne_one,fun m => ?_⟩
    rw [ff_drp_record_coords_regional,TrainLedger.retained_sample p g h]
    change ffDRPSourceCoordinate p g (start p g f ((𝟙,𝟙)::ys)) b = 𝟙
    have e := prefix_coordinates p g f h hf [(𝟙,𝟙)] ys b o
    change D p g (ffDRPProtectedRound p g f (start p g f ((𝟙,𝟙)::ys))) b o = channel (𝟙,𝟙) b at e
    rw [ff_drp_exact_regional_update p g h] at e
    change ffDRPSourceCoordinate p g (start p g f ((𝟙,𝟙)::ys)) b = channel (𝟙,𝟙) b at e
    rw [e]
    cases b <;> rfl

end LocalStar.Rootless.RecordedRanks
