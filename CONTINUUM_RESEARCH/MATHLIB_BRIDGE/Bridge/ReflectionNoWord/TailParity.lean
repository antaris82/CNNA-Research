import Bridge.ReflectionNoWord.TailSignBands
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/TailParity.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.TailParity.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless

namespace CNNAComparison.C104Rank

open OmegaPair C104Orientation

noncomputable section

local notation "N" => OmegaNode TreeN.zero
local notation "A" => OmegaHaarAnchorIndex
local notation "V" => RealCore

local instance : DecidableEq A := Classical.decEq _

private theorem index_count_injective : Function.Injective IndexPort.count := by
    intro b d h
    simpa only [IndexPort.path_count] using congrArg IndexPort.path h

private theorem finset_even_sum {β : Type*} (s : Finset β) (f : β → ℕ)
        (h : ∀ i ∈ s, Even (f i)) : Even (∑ i ∈ s, f i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact (h a (Finset.mem_insert_self _ _)).add (ih (fun u hu => h u (Finset.mem_insert_of_mem hu)))

theorem band_parities_imply_point_parities (l : List A)
        (h : ∀ a ∈ l, Even (l.countP (bandIndicator a))) :
        ∀ a : A, Even (l.count a) := by
    classical
    intro a
    by_contra ha
    have ham : a ∈ l := by
        by_contra hn
        rw [List.count_eq_zero_of_not_mem hn] at ha
        exact ha (by simp)
    let s := l.toFinset.filter (fun t => t.root = a.root ∧ ¬Even (l.count t))
    have hsa : a ∈ s := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ham, rfl, ha⟩
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image s (fun t => IndexPort.count t.b) ⟨a,hsa⟩
    have hb' : b ∈ l ∧ b.root = a.root ∧ ¬Even (l.count b) := by
        simpa only [s, Finset.mem_filter, List.mem_toFinset] using hb
    let filterB (t : A) := t.root = b.root ∧ IndexPort.count b.b ≤ IndexPort.count t.b
    let S := l.toFinset.filter filterB
    have hbS : b ∈ S := Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hb'.1,rfl,le_rfl⟩
    have hrest : Even (∑ t ∈ S.erase b, l.count t) := by
        apply finset_even_sum
        intro t ht
        by_contra hnt
        obtain ⟨htn,hts⟩ := Finset.mem_erase.mp ht
        obtain ⟨htm,htr,htb⟩ := Finset.mem_filter.mp hts
        change t.root = b.root at htr
        change IndexPort.count b.b ≤ IndexPort.count t.b at htb
        have hbad : t ∈ s :=
            Finset.mem_filter.mpr ⟨htm,htr.trans hb'.2.1,hnt⟩
        have htb' : t.b = b.b := index_count_injective (le_antisymm (hmax t hbad) htb)
        exact htn (by cases t; cases b; cases htr; cases htb'; rfl)
    have hsum : Even (∑ t ∈ S, l.count t) := by
        rw [show (∑ t ∈ S, l.count t) = l.countP (bandIndicator b) from
            Finset.sum_filter_count_eq_countP filterB l]
        exact h b hb'.1
    rw [← Finset.sum_erase_add S (fun t => l.count t) hbS] at hsum
    exact hb'.2.2 ((Nat.even_add.mp hsum).mp hrest)

private theorem list_pairwise_values {β M : Type*} [Monoid M] (l : List β) (f : β → M)
        (h : ∀ a ∈ l, ∀ b ∈ l, Commute (f a) (f b)) :
        (l.map f).Pairwise Commute := by
    induction l with
    | nil => simp
    | cons a l ih =>
        rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih (fun i hi j hj => h i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))⟩
        intro z hz
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hz
        exact h a List.mem_cons_self i (List.mem_cons_of_mem _ hi)

theorem product_one_of_even_counts {β M : Type*} [DecidableEq β] [Monoid M]
        (f : β → M) (l : List β)
        (hcomm : ∀ a ∈ l, ∀ b ∈ l, Commute (f a) (f b))
        (hinv : ∀ a ∈ l, f a * f a = 1)
        (he : ∀ a, Even (l.count a)) :
        (l.map f).prod = 1 := by
    cases heq : l with
    | nil => rfl
    | cons a t =>
        rw [heq] at hcomm hinv he
        have ha : a ∈ t := by
            by_contra h
            have he' := he a
            simp only [List.count_cons_self, List.count_eq_zero_of_not_mem h] at he'
            exact (by decide : ¬ Even (0 + 1 : ℕ)) he'
        let u := t.erase a
        have hp : List.Perm (a :: t) (a :: a :: u) := (List.perm_cons_erase ha).cons a
        have hm : ∀ x ∈ u, x ∈ a :: t :=
            fun x hx => List.mem_cons_of_mem _ (List.mem_of_mem_erase hx)
        have hprod := (hp.map f).prod_eq' (list_pairwise_values _ f hcomm)
        rw [hprod, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons, ← mul_assoc,
            hinv a List.mem_cons_self, one_mul]
        apply product_one_of_even_counts f u
        · exact fun x hx y hy => hcomm x (hm x hx) y (hm y hy)
        · exact fun x hx => hinv x (hm x hx)
        · intro z
          have hz := he z
          rw [hp.count_eq] at hz
          by_cases hza : z = a
          · subst z
            rw [List.count_cons_self, List.count_cons_self] at hz
            rw [Nat.even_iff] at hz ⊢
            omega
          · simp only [List.count_cons_of_ne (Ne.symm hza)] at hz
            exact hz
    termination_by l.length
    decreasing_by
      have hh := List.length_erase_of_mem ha
      rw [heq,List.length_cons]
      omega

theorem normal_sign_involution (p : N) (a : A) :
        normalSign p a * normalSign p a = 1 := by
    ext x
    simp only [normalSign, Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_sub, map_smul, actual_cut_idempotent]
    module

theorem normal_sign_commute (p : N) (a d : A)
        (h : heightInt a.root = heightInt d.root) :
        Commute (normalSign p a) (normalSign p d) := by
    have hc := (actual_cuts_same_height_commute p a d h).eq
    show normalSign p a * normalSign p d = normalSign p d * normalSign p a
    simp only [normalSign, two_smul, sub_mul, mul_sub, _root_.one_mul, _root_.mul_one,
        add_mul, mul_add, hc]
    abel

theorem word_frontier_counts_even (p : N) (w : List A) (K : Submodule ℝ (V p))
        [FiniteDimensional ℝ K]
        (hK : ∀ x ∈ K, ((wordFrontier w).map (normalSign p)).prod x ∈ K)
        (hf : ∀ x ∈ Kᗮ, ((wordFrontier w).map (normalSign p)).prod x = x) :
        ∀ a, Even ((wordFrontier w).count a) := by
    classical
    apply band_parities_imply_point_parities
    intro a ha
    exact band_count_even_of_fixed_complement p a (wordFrontier w)
        (fun t ht => (word_frontier_height w t ht).trans (word_frontier_height w a ha).symm)
        K hK hf

theorem word_frontier_product_one (p : N) (w : List A) (K : Submodule ℝ (V p))
        [FiniteDimensional ℝ K]
        (hK : ∀ x ∈ K, ((wordFrontier w).map (normalSign p)).prod x ∈ K)
        (hf : ∀ x ∈ Kᗮ, ((wordFrontier w).map (normalSign p)).prod x = x) :
        ((wordFrontier w).map (normalSign p)).prod = 1 := by
    classical
    apply product_one_of_even_counts
    · exact fun a ha b hb => normal_sign_commute p a b
          ((word_frontier_height w a ha).trans (word_frontier_height w b hb).symm)
    · exact fun a _ => normal_sign_involution p a
    · exact word_frontier_counts_even p w K hK hf

end

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.band_parities_imply_point_parities
#print axioms CNNAComparison.C104Rank.product_one_of_even_counts
#print axioms CNNAComparison.C104Rank.word_frontier_counts_even
#print axioms CNNAComparison.C104Rank.word_frontier_product_one
