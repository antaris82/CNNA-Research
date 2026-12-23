import Phase3_0183.GenesisDRPSerialCounter
import Phase3_0261.CL288NativeBinaryPhaseCounter

/-!
The actual rational A-priority serial counter on balanced and on variable-total
inputs. The counter sees one price-normalized pair per block, without contact
labels. Its residual in B may equal the price. This differs from two maximal
independent readouts. A history obstruction below uses the broader input class
with total at most one. Under a fixed total, B's input determines A's.
-/
open CSR CRing TField TOField LocalStar LocalStar.Rootless CNNA.PaperFNativeBinary
namespace CNNA.PaperESerial

local notation "Q" => QStar
local notation "V" => QStar × QStar

def balanced : V := (halfQ,halfQ)
def empty : V := (𝟘,𝟘)
def held : V := (𝟘,𝟙)

private theorem small : ¬ (𝟙 : Q) ≤ halfQ :=
  fun h => TOField.not_lt_of_le h ff_ew_half_facts.2.2

theorem initial : ffDRPSerialStep empty balanced = (balanced,none) := by
  dsimp only [ffDRPSerialStep,balanced,empty]
  rw [zero_add,ite_eq_right small,ite_eq_right small]

theorem tie : ffDRPSerialStep balanced balanced = (held,some false) := by
  dsimp only [ffDRPSerialStep,balanced,held]
  rw [half_double,ite_eq_left (TOField.le_refl _),add_neg_cancel]

theorem spend : ffDRPSerialStep held balanced = (balanced,some true) := by
  have hp := TOField.add_le_add (TOField.le_refl (𝟙:Q)) (TOField.le_of_lt ff_ew_half_facts.2.1)
  rw [add_zero] at hp
  change (𝟙 : Q) ≤ 𝟙 + halfQ at hp
  dsimp only [ffDRPSerialStep,held,balanced]
  rw [zero_add,ite_eq_right small,ite_eq_left hp,add_comm (𝟙:Q),add_assoc,add_neg_cancel,add_zero]

def pairs : TreeN → List (V)
  | [] => []
  | _::n => balanced :: balanced :: pairs n

def alternating : TreeN → List (Option Bool)
  | [] => []
  | _::n => some false :: some true :: alternating n

theorem cycles (n : TreeN) :
    ffDRPSerialRun balanced (pairs n) = (balanced, alternating n) := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    rw [pairs,ffDRPSerialRun,tie]
    change ((ffDRPSerialRun held (balanced::pairs n)).1,
      some false::(ffDRPSerialRun held (balanced::pairs n)).2) = _
    rw [ffDRPSerialRun,spend]
    change ((ffDRPSerialRun balanced (pairs n)).1,
      some false::some true::(ffDRPSerialRun balanced (pairs n)).2) = _
    rw [ih]
    rfl

theorem static_word (n : TreeN) :
    ffDRPSerialRun empty (balanced :: pairs n) =
      (balanced, none :: alternating n) := by
  rw [ffDRPSerialRun,initial]
  change ((ffDRPSerialRun balanced (pairs n)).1,
    none::(ffDRPSerialRun balanced (pairs n)).2) = _
  rw [cycles]

def reduced : V := (𝟘,halfQ)

theorem release_b : ffDRPSerialStep balanced reduced = ((balanced.1,𝟘),some true) := by
  dsimp only [ffDRPSerialStep,balanced,reduced]
  rw [add_zero,ite_eq_right small,half_double,ite_eq_left (TOField.le_refl _),add_neg_cancel]

def bWord (xs : List (V)) :=
  (ffDRPSerialRun empty xs).2.map (ffDRPSerialLabel true)

def inBudget (xs : List (V)) : Prop :=
  ∀ a ∈ xs, 𝟘 ≤ a.1 ∧ 𝟘 ≤ a.2 ∧ a.1+a.2 ≤ 𝟙

theorem no_b_only (f : List Q → List Q) :
    ¬ ∀ xs, inBudget xs → bWord xs = f (xs.map Prod.snd) := by
  intro h
  have h0 := TOField.le_of_lt ff_ew_half_facts.2.1
  have h1 := TOField.le_of_lt ff_ew_half_facts.2.2
  have a : inBudget [balanced,balanced] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false,or_self] at hx
    rw [hx,balanced]
    exact ⟨h0,h0,TOField.le_of_eq half_double⟩
  have b : inBudget [balanced,reduced] := by
    intro x hx
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl
    · exact ⟨h0,h0,TOField.le_of_eq half_double⟩
    · exact ⟨TOField.le_refl _,h0,by change (𝟘:Q)+halfQ ≤ 𝟙; rw [zero_add]; exact h1⟩
  have he : bWord [balanced,balanced] = bWord [balanced,reduced] :=
    (h _ a).trans (h _ b).symm
  simp only [bWord,ffDRPSerialRun,initial,tie,release_b,List.map_cons,List.map_nil,
    ffDRPSerialLabel,List.cons.injEq,true_and,and_true] at he
  exact TOField.ne_of_lt TOField.zero_lt_one he

end CNNA.PaperESerial
