import DriverArguments

namespace NativeDecimal

def valid : List Char → Bool → Bool
  | [], prev => prev
  | c :: cs, prev =>
      if c = '_' then
        if prev then valid cs false else false
      else if c.isDigit then valid cs true else false

def accumulate (n : Nat) (c : Char) : Nat :=
  if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)

def spec (cs : List Char) (n : Nat) (prev : Bool) : Option Nat :=
  if valid cs prev then some (cs.foldl accumulate n) else none

private theorem high_head (a n : Nat) (bs : List UInt8) (prev : Bool)
    (lo : 128 ≤ a) (hi : a < 256) :
    decimalBytes (UInt8.ofNat a :: bs) n prev = none := by
  rw [decimalBytes, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hi]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem non_ascii (c : Char) (n : Nat) (bs : List UInt8) (prev : Bool)
    (h : ¬ c.toNat ≤ 127) :
    decimalBytes (String.utf8EncodeChar c ++ bs) n prev = none := by
  change ¬ c.val.toNat ≤ 127 at h
  unfold String.utf8EncodeChar
  dsimp only
  rw [ite_eq_right h]
  split
  · rw [List.cons_append]
    apply high_head <;> omega
  · split
    · rw [List.cons_append]
      apply high_head <;> omega
    · rw [List.cons_append]
      apply high_head <;> omega

theorem encoded_step (c : Char) (bs : List UInt8) (n : Nat) (prev : Bool) :
    decimalBytes (String.utf8EncodeChar c ++ bs) n prev =
      if c = '_' then
        if prev then decimalBytes bs n false else none
      else if c.isDigit then decimalBytes bs (accumulate n c) true else none := by
  have digit : c.isDigit = true ↔ 48 ≤ c.toNat ∧ c.toNat ≤ 57 :=
    Char.isDigit_iff_toNat
  have sep : c = '_' ↔ c.toNat = 95 := Char.toNat_inj.symm
  by_cases h : c.toNat ≤ 127
  · have enc : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
      unfold String.utf8EncodeChar
      dsimp only
      exact ite_eq_left h
    rw [enc,List.cons_append,List.nil_append,decimalBytes,
      UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    by_cases u : c = '_'
    · have h95 := sep.mp u
      rw [ite_eq_left u,h95,ite_eq_right (by decide)]
      cases prev <;> rfl
    · have h95 := mt sep.mpr u
      rw [ite_eq_right u,ite_eq_right (show ¬ (c.toNat = 95 ∧ prev = true) from fun e => h95 e.1)]
      by_cases d : c.isDigit = true
      · rw [ite_eq_left d,ite_eq_left (digit.mp d),accumulate,ite_eq_right u,Nat.mul_comm 10 n]
        rfl
      · rw [ite_eq_right d,ite_eq_right (mt digit.mpr d)]
  · rw [non_ascii _ _ _ _ h,ite_eq_right (fun u => h (by rw [sep.mp u]; decide)),
        ite_eq_right (fun d => h (Nat.le_trans (digit.mp d).2 (by decide)))]

theorem bytes_spec (cs : List Char) (n : Nat) (prev : Bool) :
    decimalBytes (cs.flatMap String.utf8EncodeChar) n prev = spec cs n prev := by
  induction cs generalizing n prev with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,encoded_step,spec,valid,List.foldl_cons]
    by_cases h : c = '_'
    · rw [ite_eq_left h,ite_eq_left h,accumulate,ite_eq_left h]
      cases prev
      · rfl
      · exact ih n false
    · rw [ite_eq_right h,ite_eq_right h]
      by_cases d : c.isDigit = true
      · rw [ite_eq_left d,ite_eq_left d]
        exact ih (accumulate n c) true
      · rw [ite_eq_right d,ite_eq_right d]
        rfl

theorem ofList_spec (cs : List Char) :
    decimalUtf8? (String.ofList cs) = spec cs 0 false := by
  rw [decimalUtf8?,String.toUTF8_eq_toByteArray,String.toByteArray_ofList,
    List.utf8Encode,List.toList_data_toByteArray]
  exact bytes_spec cs 0 false

theorem native_spec (s : String) :
    ∃ cs : List Char, s = String.ofList cs ∧ decimalUtf8? s = spec cs 0 false := by
  obtain ⟨cs, rfl⟩ := String.exists_eq_ofList s
  exact ⟨cs, rfl, ofList_spec cs⟩

theorem demo_spec (args : List (List Char)) :
    demoBlocks (args.map String.ofList) = blocksWith (fun cs => spec cs 0 false) args := by
  cases args with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil =>
      change (decimalUtf8? (String.ofList a)).getD 0 = (spec a 0 false).getD 0
      rw [ofList_spec]
    | cons => rfl

theorem gain_spec (args : List (List Char)) :
    gainPair (args.map String.ofList) = pairWith (fun cs => spec cs 0 false) args := by
  cases args with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      cases tail with
      | nil =>
        rw [gainPair, List.map_cons, List.map_cons, List.map_nil, pairWith, pairWith,
          ofList_spec, ofList_spec]
      | cons => rfl

end NativeDecimal
