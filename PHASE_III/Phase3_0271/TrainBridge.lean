import Phase3_0270.NullPair
import Phase3_0248.CR3ae22482AutonomousWrites
import Phase3_0248.CR3ae22482TrainLedger

/-!
One normalised protected writer, one finite preparation. Four physical
writer rounds per prototype block, including both silent rounds.
The rotor trajectory is used in the preparation of this finite vector.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
namespace CNNA.PaperETrain

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "g" => apparatus
local notation "L" => TreeN.PathLE
local notation "len" => MemoryOrigin.length
local notation "D" => ffDRPRecordCoordinates
local notation "W" => ffDRPProtectedRounds
local notation "Cut" => ffDRPRegisterCut g
local notation "Proj" => omegaHaarCompletion_reminimize

variable (p : N) (q : C)

/-- The signed input is obtained from the two actual source coordinates
    of the isolated calibrated writer, including the sign of arm B. -/
def token (k j : TreeN) : C :=
  let z := turn q k
  (fresh p g u z.1 (-z.2) false j, fresh p g u z.1 (-z.2) true j)

theorem signed (k j : TreeN) (i : Bool) :
    MemoryTrain.channel (token p q k j) i =
      fresh p g u (turn q k).1 (-(turn q k).2) i j := by
  cases i <;> rfl

theorem silent (k : TreeN) :
    token p q k o = (𝟘,𝟘) ∧ token p q k u = (𝟘,𝟘) := by
  have h := all_writes p g u rfl (TreeN.zero_le u) (turn q k).1 (-(turn q k).2)
  exact ⟨Prod.ext (h false).1 (h true).1,Prod.ext (h false).2.1 (h true).2.1⟩

def block (k : TreeN) : List C :=
  [token p q k o,token p q k u,token p q k two,token p q k (s two)]

def program : TreeN → List C
  | [] => []
  | _::k => program k ++ block p q k

theorem snoc (k : TreeN) : program p q (s k) = program p q k ++ block p q k := rfl

def state (horizon t : TreeN) :=
  W p g u (AutonomousWrites.start p g u (program p q horizon)) t

def tick : TreeN → TreeN
  | [] => o
  | _::k => s (s (s (s (tick k))))

theorem tick_step (k : TreeN) : tick (s k) = s (s (s (s (tick k)))) := rfl

theorem four_rounds (k : TreeN) : tick k = (k+k)+(k+k) := by
  induction k with
  | nil => rfl
  | cons d k ih =>
    cases d
    change tick (s k) = (s k+s k)+(s k+s k)
    simp only [tick_step,ih,TreeN.succ_add,TreeN.add_succ]

theorem length_add (xs ys : List C) : len (xs ++ ys) = len xs + len ys := by
  induction xs with
  | nil => exact (TreeN.zero_add _).symm
  | cons x xs ih =>
    rw [List.cons_append,MemoryOrigin.length,MemoryOrigin.length,ih,TreeN.succ_add]

theorem length_program (k : TreeN) : len (program p q k) = tick k := by
  induction k with
  | nil => rfl
  | cons d k ih =>
    cases d
    change len (program p q k ++ block p q k) = _
    rw [length_add,ih,TreeN.add_comm]
    change s (s (s (s o))) + tick k = _
    rw [TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.succ_add,TreeN.zero_add]
    rfl

theorem initial_segment {k n : TreeN} (h : L k n) :
    ∃ ys : List C, program p q n = program p q k ++ ys := by
  obtain ⟨m,rfl⟩ := TreeN.exists_of_le h
  clear h
  induction m with
  | nil => exact ⟨[],by rw [List.append_nil]; exact congrArg (program p q) (TreeN.add_zero k)⟩
  | cons d m ih =>
    cases d
    obtain ⟨ys,hy⟩ := ih
    refine ⟨ys ++ block p q (k+m),?_⟩
    change program p q (k+s m) = _
    rw [TreeN.add_succ,snoc,hy,List.append_assoc]

theorem next_block {k n : TreeN} (h : L (s k) n) :
    ∃ ys : List C, program p q n = program p q k ++ (block p q k ++ ys) := by
  obtain ⟨ys,he⟩ := initial_segment p q h
  exact ⟨ys,by rw [he,snoc,List.append_assoc]⟩

theorem dark (n : TreeN) (i : Bool) :
    Proj p (Cut i) (state p q n o) = omegaHaarCompletion_zero p :=
  AutonomousWrites.start_dark p g u rfl _ i

theorem unforced {n : TreeN} {xs ys : List C} (h : program p q n = xs ++ ys) :
    state p q n (len xs) =
      omegaHaarCompletion_add p (AutonomousWrites.start p g u ys)
        (ffDRPStoredTrain p g two xs.reverse) := by
  rw [state,h]
  exact AutonomousWrites.unforced p g u rfl (TreeN.zero_le u) xs ys

/-- An arbitrary later read returns the same signed value, including
    beyond the horizon. No intermediate initialization or input. -/
theorem kept {n : TreeN} {xs ys : List C} {v : C}
    (h : program p q n = xs ++ v::ys) (i : Bool) (a : TreeN) :
    D p g (state p q n (s (len xs) + a)) i a = MemoryTrain.channel v i := by
  have h₀ := AutonomousWrites.prefix_coordinates p g u rfl (TreeN.zero_le u)
    (xs ++ [v]) ys i o
  rw [List.append_assoc,List.singleton_append,← h,length_add,TreeN.add_comm,
      List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append] at h₀
  change D p g (state p q n (u + len xs)) i o = MemoryTrain.channel v i at h₀
  rw [TreeN.one_add] at h₀
  unfold state at h₀ ⊢
  rw [TrainLedger.retained_sample p g rfl]
  rw [← TreeN.add_zero (s (len xs)),TrainLedger.retained_sample p g rfl] at h₀
  exact h₀

theorem contacts {k n : TreeN} (h : L (s k) n) (i : Bool) (a : TreeN) :
    let readAt := fun t => D p g (state p q n (t+a)) i a
    readAt (s (tick k)) = 𝟘 ∧ readAt (s (s (tick k))) = 𝟘 ∧
    readAt (s (s (s (tick k)))) = MemoryTrain.channel (token p q k two) i ∧
    readAt (tick (s k)) = MemoryTrain.channel (token p q k (s two)) i := by
  obtain ⟨ys,he⟩ := next_block p q h
  let xs := program p q k
  let v := token p q k
  have e₀ : program p q n = xs ++ v o :: v u :: v two :: v (s two) :: ys := he
  have e₁ : program p q n = (xs ++ [v o]) ++ v u :: v two :: v (s two) :: ys := by
    rw [List.append_assoc,List.singleton_append,e₀]
  have e₂ : program p q n = (xs ++ [v o,v u]) ++ v two :: v (s two) :: ys := by
    rw [List.append_assoc,List.cons_append,List.singleton_append,e₀]
  have e₃ : program p q n = (xs ++ [v o,v u,v two]) ++ v (s two) :: ys := by
    rw [List.append_assoc,List.cons_append,List.cons_append,List.singleton_append,e₀]
  have t₀ := kept p q e₀ i a
  have t₁ := kept p q e₁ i a
  have t₂ := kept p q e₂ i a
  have t₃ := kept p q e₃ i a
  have z (x : C) (hx : x = (𝟘,𝟘)) : MemoryTrain.channel x i = 𝟘 := by
    rw [hx]
    cases i <;> rfl
  rw [z _ (silent p q k).1] at t₀
  rw [z _ (silent p q k).2] at t₁
  have hx : len xs = tick k := length_program p q k
  simp only [length_add,hx,MemoryOrigin.length,TreeN.add_succ,TreeN.add_zero] at t₀ t₁ t₂ t₃
  exact ⟨t₀,t₁,t₂,t₃⟩

/-- The two rows recovered at age a after block k in one run. -/
def rows (n k a : TreeN) : List C :=
  let r := D p g (state p q n (tick (s k) + a))
  [(r false a,r true a),(r false (s a),r true (s a))]

theorem joint_profile {k n : TreeN} (h : L (s k) n) (a : TreeN) :
    rows p q n k a = NullPair.profile p q k a := by
  have late (i : Bool) := (contacts p q h i a).2.2.2
  have early (i : Bool) := (contacts p q h i (s a)).2.2.1
  dsimp only at late early
  have shift : s (s (s (tick k))) + s a = tick (s k) + a := by
    simp only [tick_step,TreeN.add_succ,TreeN.succ_add]
  have h₁ (i : Bool) := (all_writes p g u rfl (TreeN.zero_le u)
    (turn q k).1 (-(turn q k).2) i).2.2
  unfold NullPair.profile rows
  rw [read_journey,(PacketTime.read_rows p g u rfl (TreeN.zero_le u) _ _ a).1]
  dsimp only
  rw [late,late,← shift,early,early,signed,signed,signed,signed,
    (h₁ false).1,(h₁ true).1,(h₁ false).2.1,(h₁ true).2.1]
  rfl

end CNNA.PaperETrain
