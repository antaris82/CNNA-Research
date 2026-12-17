import Bridge.ReflectionNoWord.ActualBlockPivot
import Bridge.ReflectionNoWord.FiniteFrontier
import Bridge.ReflectionNoWord.ActualOrientationCore
import Phase3_0212.CR19b74SameArityTail
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/ActualShallowRank.lean, body verbatim; integrated as comparison module Bridge.ReflectionNoWord.ActualShallowRank.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless CSR CRing TField TreeR ListOps
open scoped CNNAComparison.OmegaPair

namespace CNNAComparison.C104Rank

open OmegaPair C104Orientation

noncomputable section

local notation "N" => OmegaNode TreeN.zero
local notation "V" => RealCore
local notation "C" => fun b => Child (r248Arity b)
local notation "W" => R248Word

local instance (b : TreeN) : DecidableEq (C b) := Child.decEq

private theorem appL_eq_append {α : Type} (u w : List α) : appL u w = u ++ w := by
    induction u with
    | nil => rfl
    | cons a u ih => change a :: appL u w = a :: (u ++ w); rw [ih]

def frontierTail (v : N) (b : TreeN) (d : ℕ) : V v →ₗ[ℝ] V v :=
    ∑ π ∈ wordsOfLen (α := C b) d, actualCut v (r249Deep v b b π)

def shallowCut (v : N) (b : TreeN) (d : ℕ) : V v →ₗ[ℝ] V v :=
    actualCut v (r249Base v b) - frontierTail v b d

private theorem frontier_anchor_le (v : N) (b : TreeN) (π : W b) :
        OmegaHaarAnchorLE (r249Deep v b b π) (r249Base v b) :=
    ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨π,rfl⟩⟩

private theorem tail_symmetric (v : N) (b : TreeN) (d : ℕ) :
        (frontierTail v b d).IsSymmetric := by
    intro x y
    simp only [frontierTail, LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl (fun π _ => actual_cut_symmetric v _ x y)

theorem shallow_cut_symmetric (v : N) (b : TreeN) (d : ℕ) :
        (shallowCut v b d).IsSymmetric :=
    (actual_cut_symmetric v _).sub (tail_symmetric v b d)

theorem shallow_cut_fixed_in_sector (v : N) (b : TreeN) (d : ℕ) (x : V v) :
        actualCut v (r249Base v b) (shallowCut v b d x) = shallowCut v b d x := by
    simp only [shallowCut, LinearMap.sub_apply, map_sub, actual_cut_idempotent, frontierTail,
        LinearMap.sum_apply, map_sum]
    congr 1
    exact Finset.sum_congr rfl (fun π _ => actual_cut_on_nested v _ _ (frontier_anchor_le v b π) x)

private theorem tail_block_short (v : N) (b : TreeN) (d : ℕ) (w : W b) (hw : w.length < d)
        (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
        frontierTail v b d (r249Block v b w A) = (0 : V v) := by
    simp only [frontierTail, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro π hπ
    have hπ := (mem_wordsOfLen _ _).mp hπ
    apply cl104_same_arity_tail_kills_other_blocks v b π w A hA
    rintro ⟨u, h⟩
    rw [appL_eq_append] at h
    rw [h, List.length_append, hπ] at hw
    omega

private theorem tail_block_long (v : N) (b : TreeN) (d : ℕ) (w : W b) (hw : d ≤ w.length)
        (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
        frontierTail v b d (r249Block v b w A) = (r249Block v b w A : V v) := by
    obtain ⟨π, hπ, hp⟩ := unique_suffix_at_height d w hw
    simp only [frontierTail, LinearMap.sum_apply]
    rw [Finset.sum_eq_single π]
    · obtain ⟨u, hu⟩ := (hp π hπ).mpr rfl
      rw [← appL_eq_append] at hu
      subst w
      exact r249_block_below_fixed v b b (TreeN.le_refl _) π u A hA
    · intro z hz hn
      apply cl104_same_arity_tail_kills_other_blocks v b z w A hA
      rintro ⟨u, hu⟩
      rw [appL_eq_append] at hu
      exact hn ((hp z hz).mp ⟨u,hu⟩)
    · exact fun hn => (hn hπ).elim

theorem shallow_cut_block_short (v : N) (b : TreeN) (d : ℕ) (w : W b) (hw : w.length < d)
        (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
        shallowCut v b d (r249Block v b w A) = (r249Block v b w A : V v) := by
    rw [shallowCut, LinearMap.sub_apply, tail_block_short v b d w hw A hA, _root_.sub_zero]
    exact r249C_block_fixed v b w A

theorem shallow_cut_block_long (v : N) (b : TreeN) (d : ℕ) (w : W b) (hw : d ≤ w.length)
        (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
        shallowCut v b d (r249Block v b w A) = (0 : V v) := by
    rw [shallowCut, LinearMap.sub_apply, tail_block_long v b d w hw A hA]
    have he : actualCut v (r249Base v b) (r249Block v b w A) = (r249Block v b w A : V v) :=
        r249C_block_fixed v b w A
    rw [he, _root_.sub_self]

private theorem shallow_cut_fixed_atom (v : N) (b : TreeN) (d : ℕ) (j : C b)
        (i : AtomIndex (wordsBefore d) j) : shallowCut v b d (atom v i) = atom v i := by
    have hw := (mem_wordsBefore d _).mp i.1.property
    unfold atom blockProbe
    rw [map_sub]
    change shallowCut v b d (r249Block v b i.1.val (r249Amplitude b i.2.val)) -
        shallowCut v b d (r249Block v b i.1.val (r249Amplitude b j)) = _
    rw [shallow_cut_block_short v b d _ hw _ (r249_amp_balanced b i.2.val),
        shallow_cut_block_short v b d _ hw _ (r249_amp_balanced b j)]
    rfl

theorem short_span_le_shallow_range (v : N) (b : TreeN) (d : ℕ) (j : C b) :
        actualBlockSpan v b (wordsBefore d) j ≤ LinearMap.range (shallowCut v b d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨atom v i, shallow_cut_fixed_atom v b d j i⟩

private theorem shallow_short_orth_pair (v : N) (b : TreeN) (d : ℕ) (j : C b)
        (x : V v) (hx : x ∈ (actualBlockSpan v b (wordsBefore d) j)ᗮ)
        (w : W b) (hw : w.length < d) (A : TreeN → QStar)
        (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
        omegaHaarCompletion_pair v x (r249Block v b w A) = 𝟘 := by
    apply cl104_constant_reads_kill_balanced_block v b w x A hA
        (omegaHaarCompletion_pair v x (r249Eval v b w j))
    intro c
    by_cases h : c = j
    · subst c; rfl
    · let i : AtomIndex (wordsBefore d) j := (⟨w,(mem_wordsBefore d w).mpr hw⟩,⟨c,h⟩)
      have hi : atom v i ∈ actualBlockSpan v b (wordsBefore d) j :=
          Submodule.subset_span (Set.mem_range_self i)
      have horth := (Submodule.mem_orthogonal' _ _).mp hx _ hi
      change inner ℝ x (blockProbe v b w c - blockProbe v b w j) = 0 at horth
      rw [inner_sub_right] at horth
      apply real_injective
      exact sub_eq_zero.mp horth

theorem shallow_cut_range (v : N) (b : TreeN) (d : ℕ) (j : C b) :
        LinearMap.range (shallowCut v b d) = actualBlockSpan v b (wordsBefore d) j := by
    refine le_antisymm ?_ (short_span_le_shallow_range v b d j)
    intro y hy
    let F := actualBlockSpan v b (wordsBefore d) j
    let z := F.starProjection y
    have hz : z ∈ F := F.starProjection_apply_mem y
    have hzr : z ∈ LinearMap.range (shallowCut v b d) := short_span_le_shallow_range v b d j hz
    have hr : y - z ∈ LinearMap.range (shallowCut v b d) := Submodule.sub_mem _ hy hzr
    have ho : y - z ∈ Fᗮ := F.sub_starProjection_mem_orthogonal y
    obtain ⟨t, ht⟩ := hr
    have hf : actualCut v (r249Base v b) (y - z) = y - z := by
        rw [← ht, shallow_cut_fixed_in_sector]
    have he : (y - z : V v) = 0 := by
        apply r249_zero_of_block_orth v b (y - z) hf
        intro w A hA
        by_cases hw : w.length < d
        · exact shallow_short_orth_pair v b d j (y - z) ho w hw A hA
        · have hb : inner ℝ (y - z : V v) (r249Block v b w A : V v) = 0 := by
              rw [← ht, shallow_cut_symmetric v b d t,
                  shallow_cut_block_long v b d w (Nat.le_of_not_gt hw) A hA, inner_zero_right]
          apply real_injective
          rwa [real_zero]
    exact (sub_eq_zero.mp he) ▸ hz

theorem shallow_cut_projection (v : N) (b : TreeN) (d : ℕ) (j : C b) :
        (shallowCut v b d).IsSymmetricProjection := by
    refine ⟨?_, shallow_cut_symmetric v b d⟩
    have h : actualBlockSpan v b (wordsBefore d) j ≤
            LinearMap.ker (shallowCut v b d - LinearMap.id) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        change atom v i ∈ LinearMap.ker (shallowCut v b d - LinearMap.id)
        rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
            shallow_cut_fixed_atom v b d j i, _root_.sub_self]
    change shallowCut v b d * shallowCut v b d = shallowCut v b d
    ext x
    change shallowCut v b d (shallowCut v b d x) = shallowCut v b d x
    have hx : shallowCut v b d x ∈ LinearMap.range (shallowCut v b d) := ⟨x,rfl⟩
    rw [shallow_cut_range v b d j] at hx
    have hh := h hx
    rwa [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hh

theorem shallow_cut_rank (v : N) (b : TreeN) (d : ℕ) (j : C b) :
        Module.finrank ℝ (LinearMap.range (shallowCut v b d)) =
            IndexPort.count (r248Arity b) ^ d - 1 := by
    rw [shallow_cut_range v b d j, actual_block_span_rank]
    have hc : Fintype.card (C b) = IndexPort.count (r248Arity b) := by
        rw [Fintype.card_congr (show C b ≃ Fin (IndexPort.count (r248Arity b)) from
            ⟨IndexPort.encode, IndexPort.decode, IndexPort.decode_encode, IndexPort.encode_decode⟩),
            Fintype.card_fin]
    let : Nonempty (C b) := ⟨j⟩
    rw [← hc, card_wordsBefore_mul, shallow_dimension_eq Fintype.card_pos]

end

end CNNAComparison.C104Rank

#print axioms CNNAComparison.C104Rank.shallow_cut_symmetric
#print axioms CNNAComparison.C104Rank.shallow_cut_block_short
#print axioms CNNAComparison.C104Rank.shallow_cut_block_long
#print axioms CNNAComparison.C104Rank.shallow_cut_range
#print axioms CNNAComparison.C104Rank.shallow_cut_projection
#print axioms CNNAComparison.C104Rank.shallow_cut_rank
