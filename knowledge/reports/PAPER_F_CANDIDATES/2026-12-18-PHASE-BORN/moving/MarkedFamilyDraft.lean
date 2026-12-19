import FullMarkingDraft
import Phase3_0117.FiniteResponseWordSpan

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => p3psWord
local notation "V" => ffMCSibV
local notation "C" => ffMCSibCut
local notation "J" k => Child (r248Arity k)

def ffMarkedFamilyGenerators (p : N) (k : TreeN) (L : List (J k)) : List (H p) :=
    L.map (V p k) ++ L.map (fun i => P p (C p k i) (V p k i))

def ffMarkedFamilyAlphabet (p : N) (k : TreeN) (L : List (J k)) : List OmegaHaarAnchorIndex :=
    r249Base p k :: L.map (C p k)

private theorem family_uncompress (p : N) (a q : OmegaHaarAnchorIndex) (u v : H p)
    (hu : P p q u = u) (hv : P p q v = v)
    (h : P p q (P p a u) = P p q (P p a v)) : P p a u = P p a v := by
    let x := D p u v
    have hx : P p q x = x := by
        change P p q (D p u v) = D p u v
        rw [omegaHaarCompletion_reminimize_difference,hu,hv]
    have hz : P p q (P p a x) = Z p := by
        change P p q (P p a (D p u v)) = Z p
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_difference,h]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have hzero : P p a x = Z p := by
        apply (omegaHaarCompletion_pair_definite p _).mp
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
        rw [omegaHaarCompletion_pair_comm p (P p a x) x]
        calc
            B p x (P p a x) = B p (P p q x) (P p a x) := congrArg (fun y => B p y (P p a x)) hx.symm
            _ = 𝟘 := by rw [omegaHaarCompletion_reminimize_selfAdjoint,hz,omegaHaarCompletion_pair_zero_right]
    change P p a (D p u v) = Z p at hzero
    rw [omegaHaarCompletion_reminimize_difference] at hzero
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp hzero

theorem ff_marked_family_one_child_rank (p : N) (k : TreeN) (i j : J k) :
    P p (C p k i) (V p k j) =
        S p (ofQ (r249Amplitude k j i.idx)) (P p (C p k i) (V p k i)) := by
    let r := ofQ (r249Amplitude k j i.idx)
    have hv : P p (r249Base p k) (S p r (V p k i)) = S p r (V p k i) := by
        rw [omegaHaarCompletion_reminimize_scale,r249_eval_fixed]
    have h := family_uncompress p (C p k i) (r249Base p k) (V p k j) (S p r (V p k i))
        (r249_eval_fixed p k [] j) hv (by
            rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
                ff_mc_sibling_compressed p k i i,r249_amp_selected,mul_one,
                omegaHaarCompletion_scale_mul,ff_mc_sibling_compressed p k i j]
            change S p (ofQ (ffGapAdjacent k * r249Amplitude k j i.idx)) _ =
                S p (ofQ (r249Amplitude k j i.idx)*ofQ (ffGapAdjacent k)) _
            rw [← ofQ_mul,mul_comm (r249Amplitude k j i.idx)])
    rwa [omegaHaarCompletion_reminimize_scale] at h

private theorem family_project_span (p : N) (a : OmegaHaarAnchorIndex) (L : List (H p))
    (h : ∀ x ∈ L, CL21Span p L (P p a x)) {x : H p} (hx : CL21Span p L x) :
    CL21Span p L (P p a x) := by
    induction hx with
    | zero => rw [omegaHaarCompletion_reminimize_zero]; exact .zero
    | generator hm => exact h _ hm
    | add _ _ h₁ h₂ => rw [omegaHaarCompletion_reminimize_add]; exact .add h₁ h₂
    | neg _ ih => rw [omegaHaarCompletion_reminimize_neg]; exact .neg ih
    | scale r _ ih => rw [omegaHaarCompletion_reminimize_scale]; exact .scale r ih

theorem ff_marked_family_project_closed (p : N) (k : TreeN) (L : List (J k))
    (a : OmegaHaarAnchorIndex) (ha : a ∈ ffMarkedFamilyAlphabet p k L)
    {x : H p} (hx : CL21Span p (ffMarkedFamilyGenerators p k L) x) :
    CL21Span p (ffMarkedFamilyGenerators p k L) (P p a x) := by
    apply family_project_span p a _ _ hx
    intro y hy
    change a ∈ r249Base p k :: L.map (C p k) at ha
    change y ∈ L.map (V p k) ++ L.map (fun i => P p (C p k i) (V p k i)) at hy
    have hv (j : J k) (hj : j ∈ L) :
        CL21Span p (ffMarkedFamilyGenerators p k L) (V p k j) :=
        .generator (List.mem_append_left _ (List.mem_map_of_mem hj))
    have hu (j : J k) (hj : j ∈ L) :
        CL21Span p (ffMarkedFamilyGenerators p k L) (P p (C p k j) (V p k j)) :=
        .generator (List.mem_append_right _ (List.mem_map_of_mem hj))
    rcases List.mem_cons.mp ha with hq | ha
    · subst a
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        rw [r249_eval_fixed]
        exact hv j hj
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        rw [ff_mc_sibling_compressed,r249_amp_selected,mul_one]
        exact .scale _ (hv j hj)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
      rcases List.mem_append.mp hy with hy | hy
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
        rw [ff_marked_family_one_child_rank]
        exact .scale _ (hu i hi)
      · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
        by_cases he : i = j
        · subst j
          rw [omegaHaarCompletion_reminimize_idem]
          exact hu i hi
        · rw [omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ (ff_ew_sibling_actual_disjoint p k i j he)]
          exact .zero

theorem ff_marked_family_words_closed (p : N) (k : TreeN) (L : List (J k))
    (w : List OmegaHaarAnchorIndex) (hw : ∀ a ∈ w, a ∈ ffMarkedFamilyAlphabet p k L)
    {x : H p} (hx : CL21Span p (ffMarkedFamilyGenerators p k L) x) :
    CL21Span p (ffMarkedFamilyGenerators p k L) (W p w x) := by
    induction w generalizing x with
    | nil => exact hx
    | cons a w ih =>
        change CL21Span p _ (W p w (R p a x))
        apply ih (fun b hb => hw b (List.mem_cons_of_mem _ hb))
        unfold omegaHaarCompletion_reflection omegaHaarCompletion_difference
        exact .add (.scale _ (ff_marked_family_project_closed p k L a (hw a (List.mem_cons_self ..)) hx)) (.neg hx)

private theorem family_reflect_to_project (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    S p (ofQ (eps TreeN.one : QStar)) (A p (R p a x) x) = P p a x := by
    unfold omegaHaarCompletion_reflection
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        add_assoc,neg_add_cancel,add_zero,← mul_assoc,mul_comm (ofQ (eps TreeN.one : QStar)),
        r165Two_half,one_mul]

private theorem family_nonzero_amp (k : TreeN) (i j : J k) :
    r249Amplitude k j i.idx ≠ 𝟘 := by
    by_cases h : i = j
    · subst j
      rw [r249_amp_selected]
      exact LocalStar.ne_zero_of_pos TOField.zero_lt_one
    · rw [r249_amp_other k j i h]
      have hp : (𝟘 : QStar) < r249M k := TOField.natCast_pos (TreeN.zero_lt_succ _)
      intro he
      have hh := congrArg Neg.neg he
      rw [neg_neg,neg_zero] at hh
      exact LocalStar.ne_zero_of_pos (TOField.inv_pos hp) hh

private theorem family_nonzero_gap (k : TreeN) : ffGapAdjacent k ≠ 𝟘 := by
    have hp : (𝟘 : QStar) < r249P k := omegaNoteArity_positive (s k)
    have hm : (𝟘 : QStar) < r249M k := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have hi := TOField.inv_pos hp
    rw [ff_foil_adjacent_native_lambda]
    exact LocalStar.ne_zero_of_pos (TOField.mul_pos (TOField.mul_pos hi hi) (TOField.mul_pos hm hi))

theorem ff_marked_family_minimal (p : N) (k : TreeN) (L : List (J k))
    (j : J k) (T : H p → Prop) (hz : T (Z p))
    (ha : ∀ x y, T x → T y → T (A p x y))
    (hn : ∀ x, T x → T (omegaHaarCompletion_neg p x))
    (hs : ∀ (r : F) x, T x → T (S p r x))
    (hr : ∀ a ∈ ffMarkedFamilyAlphabet p k L, ∀ x, T x → T (R p a x))
    (hj : T (V p k j)) {x : H p} (hx : CL21Span p (ffMarkedFamilyGenerators p k L) x) : T x := by
    have hp (a : OmegaHaarAnchorIndex) (hm : a ∈ ffMarkedFamilyAlphabet p k L) (y : H p) (hy : T y) :
        T (P p a y) := by
        rw [← family_reflect_to_project]
        exact hs _ _ (ha _ _ (hr a hm y hy) hy)
    have hQ : r249Base p k ∈ ffMarkedFamilyAlphabet p k L := List.mem_cons_self ..
    have hc (i : J k) (hi : i ∈ L) : C p k i ∈ ffMarkedFamilyAlphabet p k L :=
        List.mem_cons_of_mem _ (List.mem_map_of_mem hi)
    have cancel (q : QStar) (hq : q ≠ 𝟘) (y : H p) (hy : T (S p (ofQ q) y)) : T y := by
        have h := hs (ofQ (inv q)) _ hy
        rw [omegaHaarCompletion_scale_mul,← ofQ_mul,inv_mul_cancel' hq,ofQ_one,omegaHaarCompletion_scale_one] at h
        exact h
    have hproj (i : J k) (hi : i ∈ L) : T (P p (C p k i) (V p k i)) := by
        have h := hp (C p k i) (hc i hi) (V p k j) hj
        rw [ff_marked_family_one_child_rank] at h
        exact cancel _ (family_nonzero_amp k i j) _ h
    have hvis (i : J k) (hi : i ∈ L) : T (V p k i) := by
        have h := hp _ hQ _ (hproj i hi)
        rw [ff_mc_sibling_compressed,r249_amp_selected,mul_one] at h
        exact cancel _ (family_nonzero_gap k) _ h
    induction hx with
    | zero => exact hz
    | generator hm =>
        change _ ∈ L.map (V p k) ++ L.map (fun i => P p (C p k i) (V p k i)) at hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
          exact hvis i hi
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
          exact hproj i hi
    | add _ _ h₁ h₂ => exact ha _ _ h₁ h₂
    | neg _ ih => exact hn _ ih
    | scale r _ ih => exact hs r _ ih

end LocalStar.Rootless
