import SerialStatic

/-!
Derive two one-arm implementations of the rational priority counter for a
specific input language. Its first balanced block is silent. Every subsequent
block has total exactly one. A spends at equality and B waits at equality.
These different boundary conventions are fixed, not selected by the hardware.
No message from A to B is required to reproduce the block labels in this case.
-/
open CSR CRing TField TOField LocalStar LocalStar.Rootless CNNA.PaperFNativeBinary
namespace CNNA.PaperESerial

local notation "Q" => QStar
local notation "V" => QStar × QStar

def unitSum (x : V) := x.1+x.2 = 𝟙

def side (i : Bool) (x : V) := if i then x.2 else x.1
def label (i : Bool) (x : Option Bool) := decide (x = some i)

def localStep (i : Bool) (r w : Q) : Q × Bool :=
  let v := r+w
  let emit := if i then decide (𝟙 < v) else decide (𝟙 ≤ v)
  if emit then (v + -𝟙,true) else (v,false)

def localRun (i : Bool) (r : Q) : List Q → Q × List Bool
  | [] => (r,[])
  | w::ws =>
    let t := localStep i r w
    let tail := localRun i t.1 ws
    (tail.1,t.2::tail.2)

private theorem alone {x y : Q} (h : x+y = 𝟙+𝟙) :
    (𝟙 ≤ x ∧ ¬𝟙 < y) ∨ (¬𝟙 ≤ x ∧ 𝟙 < y) := by
  rcases TOField.lt_or_le x 𝟙 with hx|hx
  · right
    refine ⟨fun g => TOField.not_lt_of_le g hx,?_⟩
    rcases TOField.lt_or_le 𝟙 y with hy|hy
    · exact hy
    · have hlt := TOField.add_lt_add_of_lt_of_le hx hy
      rw [h] at hlt
      exact False.elim (TOField.lt_irrefl _ hlt)
  · left
    refine ⟨hx,fun hy => ?_⟩
    have hlt := TOField.add_lt_add_of_le_of_lt hx hy
    rw [h] at hlt
    exact TOField.lt_irrefl _ hlt

theorem unit_step (r w : V) (hr : unitSum r) (hw : unitSum w) :
    let t := ffDRPSerialStep r w
    unitSum t.1 ∧ (t.2=some false ∨ t.2=some true) ∧
    ∀ i, (side i t.1,label i t.2) = localStep i (side i r) (side i w) := by
  unfold unitSum at hr hw
  have two : (r.1+w.1)+(r.2+w.2) = 𝟙+𝟙 := by
    rw [add_add_add_comm,hr,hw]
  dsimp only [ffDRPSerialStep]
  rcases alone two with ⟨ha,hb⟩|⟨ha,hb⟩
  · rw [ite_eq_left ha]
    refine ⟨?_,Or.inl rfl,?_⟩
    · change r.1+w.1 + -𝟙 + (r.2+w.2) = 𝟙
      rw [add_assoc,add_comm (-𝟙:Q) (r.2+w.2),← add_assoc,two,add_assoc,add_neg_cancel,add_zero]
    · intro i
      cases i with
      | false =>
        change (r.1+w.1 + -𝟙,true) = localStep false r.1 w.1
        dsimp only [localStep]
        rw [decide_eq_true ha]
        rfl
      | true =>
        change (r.2+w.2,false) = localStep true r.2 w.2
        dsimp only [localStep]
        rw [decide_eq_false hb]
        rfl
  · rw [ite_eq_right ha,ite_eq_left (TOField.le_of_lt hb)]
    refine ⟨?_,Or.inr rfl,?_⟩
    · change r.1+w.1 + (r.2+w.2 + -𝟙) = 𝟙
      rw [← add_assoc,two,add_assoc,add_neg_cancel,add_zero]
    · intro i
      cases i with
      | false =>
        change (r.1+w.1,false) = localStep false r.1 w.1
        dsimp only [localStep]
        rw [decide_eq_false ha]
        rfl
      | true =>
        change (r.2+w.2 + -𝟙,true) = localStep true r.2 w.2
        dsimp only [localStep]
        rw [decide_eq_true hb]
        rfl

def projected (i : Bool) (v : (V) × List (Option Bool)) :=
  (side i v.1,v.2.map (label i))

theorem unit_run (i : Bool) (r : V) (xs : List (V))
    (hr : unitSum r) (h : ∀ x ∈ xs, unitSum x) :
    projected i (ffDRPSerialRun r xs) = localRun i (side i r) (xs.map (side i)) := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    have t := unit_step r x hr (h _ (List.mem_cons_self ..))
    have tl := ih _ t.1 (fun w hw => h w (List.mem_cons_of_mem _ hw))
    rw [List.map_cons,localRun,← t.2.2 i]
    unfold projected at tl
    dsimp only [projected,ffDRPSerialRun,List.map_cons]
    rw [← tl]
    rfl

theorem local_word (i : Bool) (xs : List (V)) (h : ∀ x ∈ xs, unitSum x) :
    projected i (ffDRPSerialRun empty (balanced::xs)) =
      localRun i 𝟘 ((balanced::xs).map (side i)) := by
  have z : localStep i 𝟘 (side i balanced) = (side i balanced,false) := by
    cases i
    · change localStep false 𝟘 halfQ = (halfQ,false)
      have hn : ¬ (𝟙:Q) ≤ halfQ := fun hh => TOField.not_lt_of_le hh ff_ew_half_facts.2.2
      dsimp only [localStep]
      rw [zero_add,decide_eq_false hn]
      rfl
    · change localStep true 𝟘 halfQ = (halfQ,false)
      have hn : ¬ (𝟙:Q) < halfQ := TOField.not_lt_of_le (TOField.le_of_lt ff_ew_half_facts.2.2)
      dsimp only [localStep]
      rw [zero_add,decide_eq_false hn]
      rfl
  have tl := unit_run i balanced xs half_double h
  rw [ffDRPSerialRun,initial,List.map_cons,localRun,z]
  unfold projected at tl
  dsimp only [projected,List.map_cons]
  rw [← tl]
  rfl

end CNNA.PaperESerial
