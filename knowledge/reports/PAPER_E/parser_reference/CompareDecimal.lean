import NativeDecimal
import DecimalSpec

namespace NativeDecimal

private def loopStep (c : Char) (state : Option Bool × Bool) :
    Id (ForInStep (Option Bool × Bool)) :=
  if c = '_' then
    if !state.2 then pure (.done (some false, state.2))
    else pure (.yield (none, false))
  else if c.isDigit then pure (.yield (none, true))
  else pure (.done (some false, state.2))

private def loopValid (cs : List Char) (prev : Bool) : Bool :=
  Id.run do
    let state ← ForIn.forIn cs (none, prev) loopStep
    let r : Option Bool := state.1
    let last := state.2
    match r with
    | some b => pure b
    | none => pure last

private theorem list_loop (cs : List Char) (prev : Bool) :
    loopValid cs prev = valid cs prev := by
  induction cs generalizing prev with
  | nil => rfl
  | cons c cs ih =>
    rw [loopValid,List.forIn_cons,valid]
    unfold loopStep
    by_cases h : c = '_'
    · simp only [ite_eq_left h]
      cases prev
      · rfl
      · exact ih false
    · simp only [ite_eq_right h]
      by_cases d : c.isDigit = true
      · simp only [ite_eq_left d]
        exact ih true
      · simp only [ite_eq_right d]
        rfl

theorem slice_valid (s : String.Slice) :
    s.isNat = valid s.copy.toList false := by
  rw [← list_loop,loopValid,← String.Slice.forIn_eq_forIn_toList,String.Slice.isNat]
  dsimp only
  generalize hx : ForIn.forIn s ((none : Option Bool), false) loopStep = pair
  unfold loopStep at hx
  rw [hx]
  change Option Bool × Bool at pair
  obtain ⟨x, y⟩ := pair
  cases x <;> rfl

theorem slice_spec (s : String.Slice) :
    s.toNat? = spec s.copy.toList 0 false := by
  rw [String.Slice.toNat?,slice_valid,String.Slice.foldl_eq_foldl_toList]
  rfl

theorem decimalUtf8_eq (s : String) : decimalUtf8? s = s.toNat? := by
  rw [String.toNat?,slice_spec,String.copy_toSlice,decimalUtf8?,String.toUTF8_eq_toByteArray,
    ← String.utf8Encode_toList,List.utf8Encode,List.toList_data_toByteArray]
  exact bytes_spec s.toList 0 false

theorem demo_eq (args : List String) :
    demoBlocks args = blocksWith String.toNat? args := by
  rw [demoBlocks, funext decimalUtf8_eq]

theorem gain_eq (args : List String) :
    gainPair args = pairWith String.toNat? args := by
  rw [gainPair, funext decimalUtf8_eq]

end NativeDecimal
