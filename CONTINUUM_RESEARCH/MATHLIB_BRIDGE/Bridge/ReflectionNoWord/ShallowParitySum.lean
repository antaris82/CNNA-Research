import Bridge.ReflectionNoWord.TailParity
import Bridge.ReflectionNoWord.FiniteOrientation
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/ShallowParitySum.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.ShallowParitySum.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.C104Rank

open OmegaPair C104Orientation

noncomputable section

local notation "N" => OmegaNode TreeN.zero
local notation "A" => OmegaHaarAnchorIndex
local notation "V" => RealCore
local notation "C" => fun b => Child (r248Arity b)

local instance : DecidableEq A := Classical.decEq _

def arity (a : A) : ℕ := IndexPort.count (r248Arity a.b)

def oddCut (a : A) : Bool := arity a % 2 == 1

private theorem frontier_list_odd_count (a : A) (d : ℕ) :
        (frontierList a.root a.b d).countP oddCut =
            if oddCut a then arity a ^ d else 0 := by
    unfold frontierList
    rw [List.countP_map]
    change (((wordsOfLen (α := C a.b) d).toList).countP (fun _ => oddCut a)) = _
    have hc : Fintype.card (C a.b) = arity a := by
        unfold arity
        rw [Fintype.card_congr (show C a.b ≃ Fin (IndexPort.count (r248Arity a.b)) from
            ⟨IndexPort.encode, IndexPort.decode, IndexPort.decode_encode, IndexPort.encode_decode⟩),
            Fintype.card_fin]
    cases h : oddCut a
    · simp
    · rw [List.countP_true, Finset.length_toList, card_wordsOfLen, hc]
      rfl

private theorem frontier_odd_count_mod (H : ℤ) (w : List A) :
        ((w.flatMap (fun a => frontierList a.root a.b (frontierDepth H a))).countP oddCut) % 2 =
            (w.countP oddCut) % 2 := by
    induction w with
    | nil => rfl
    | cons a w ih =>
        rw [List.flatMap_cons, List.countP_append, frontier_list_odd_count, List.countP_cons]
        by_cases h : oddCut a = true
        · rw [h, ite_eq_left rfl, ite_eq_left rfl]
          have hp : (arity a ^ frontierDepth H a) % 2 = 1 := by
              have ha : arity a % 2 = 1 := by simpa [oddCut] using h
              rw [Nat.pow_mod, ha, one_pow]
              decide
          omega
        · have hf : oddCut a = false := Bool.eq_false_of_not_eq_true h
          rw [hf]
          change (0 + ((w.flatMap (fun a => frontierList a.root a.b (frontierDepth H a))).countP oddCut)) % 2 =
              (w.countP oddCut + 0) % 2
          omega

private theorem even_finset_sum {β : Type*} (s : Finset β) (f : β → ℕ)
        (h : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (h a (Finset.mem_insert_self _ _)).add (ih (fun u hu => h u (Finset.mem_insert_of_mem hu)))

theorem odd_arity_count_even (w : List A)
        (h : ∀ a, Even ((wordFrontier w).count a)) : Even (w.countP oddCut) := by
    have hs : Even ((wordFrontier w).countP oddCut) := by
        have he : (fun a => decide (oddCut a = true)) = oddCut := by
            funext a
            cases hb : oddCut a <;> simp
        rw [← he, ← Finset.sum_filter_count_eq_countP (fun a => oddCut a = true)]
        exact even_finset_sum _ _ (fun a _ => h a)
    have hm := frontier_odd_count_mod (commonHeight w) w
    change ((wordFrontier w).countP oddCut) % 2 = _ at hm
    rw [Nat.even_iff] at hs ⊢
    exact hm.symm.trans hs

def rowShallow (p : N) (H : ℤ) (a : A) : V p →ₗ[ℝ] V p :=
    actualShallowAt p a.root a.b (frontierDepth H a)

private theorem row_arity_pos (a : A) : 0 < arity a := by
    change 0 < IndexPort.count a.b + 2
    omega

private theorem shallow_ranks_mod (p : N) (H : ℤ) (w : List A)
        (hh : ∀ a ∈ w, 0 < frontierDepth H a) :
        ((w.map fun a => Module.finrank ℝ (LinearMap.range (rowShallow p H a))).sum) % 2 =
            (w.length + w.countP oddCut) % 2 := by
    induction w with
    | nil => rfl
    | cons a w ih =>
        have hp := shallow_rank_parity (row_arity_pos a) (hh a List.mem_cons_self)
        have hi := ih (fun t ht => hh t (List.mem_cons_of_mem _ ht))
        rw [List.map_cons, List.sum_cons, rowShallow, actual_shallow_rank_at,
            List.length_cons, List.countP_cons]
        change (arity a ^ frontierDepth H a - 1 +
            (w.map fun a => Module.finrank ℝ (LinearMap.range (rowShallow p H a))).sum) % 2 =
              (w.length + 1 + (w.countP oddCut + if oddCut a then 1 else 0)) % 2
        by_cases hb : oddCut a = true
        · have hq : arity a % 2 = 1 := by simpa [oddCut] using hb
          rw [hb, ite_eq_left rfl]
          omega
        · have hq : arity a % 2 ≠ 1 := by simpa [oddCut] using hb
          have hf : oddCut a = false := Bool.eq_false_of_not_eq_true hb
          rw [hf, ite_eq_right Bool.false_ne_true]
          omega

theorem shallow_ranks_even_of_tail_parities (p : N) (w : List A)
        (he : Even w.length) (ht : ∀ a, Even ((wordFrontier w).count a)) :
        Even ((w.map fun a => Module.finrank ℝ
            (LinearMap.range (rowShallow p (commonHeight w) a))).sum) := by
    rw [Nat.even_iff, shallow_ranks_mod p (commonHeight w) w (frontier_depth_positive w)]
    exact Nat.even_iff.mp (he.add (odd_arity_count_even w ht))

end

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.odd_arity_count_even
#print axioms CNNAComparison.C104Rank.shallow_ranks_even_of_tail_parities
