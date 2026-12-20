import Phase3_0231.CL229RootLayer
import Phase3_0227.CL225StarBound
import Phase3_0010.PresentedClosure

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.OtherRoot
open Energy FTree Ground StarCompression StarResonance

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "G" => omegaHaarCompletion_neg
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => r163EdgeUnit
local notation "Q" => r249Base
local notation "R" => omegaHaarCompletion_rebase
local notation "t" => omegaRealTwo
local notation "J" n => Child (r248Arity n)
local notation "δ" => r73HaarSqDist

def move (p u : N) (n m : TreeN) (x : H p) : H p :=
    R u p (turn u n m (R p u x))

theorem move_pair (p u : N) (n m : TreeN) (x y : H p) :
    B p (move p u n m x) (move p u n m y) = B p x y := by
    unfold move
    rw [r73_haarPair_rebase,StarPeriod.turn_pair,r73_haarPair_rebase]

def labels : N → List TreeN
  | .spine _ => []
  | .side _ c _ w => w ++ [c]

theorem step_labels (a : N) (b c : TreeN)
    (hb : ∀ i, InL i (labels (omegaStep o a c)) → TreeN.PathLT i (r248Arity b)) :
    TreeN.PathLT c (r248Arity b) ∧ (∀ i, InL i (labels a) → TreeN.PathLT i (r248Arity b)) := by
    cases a with
    | spine z =>
      refine ⟨?_,fun _ h => False.elim h⟩
      by_cases hc : c = o
      · rw [hc]
        exact TreeN.zero_lt_succ _
      · change ∀ i, InL i (labels (if h : c = o then OmegaNode.spine (z + TreeZ.oneZ) else OmegaNode.side z c h [])) → TreeN.PathLT i (r248Arity b) at hb
        rw [dite_eq_right hc] at hb
        exact hb c (Or.inl rfl)
    | side z d hd w =>
      exact ⟨hb c (Or.inl rfl),fun i hi => hb i (Or.inr hi)⟩

theorem reach (u : N) (n : TreeN) (w : Word TreeN)
    (hb : ∀ i, InL i (labels (omegaDescend o u w)) → TreeN.PathLT i (r248Arity n)) :
    OmegaSelectedWordReach o u (r248Arity n) (omegaDescend o u w) := by
    induction w with
    | nil => exact OmegaSelectedWordReach.origin
    | cons c w ih =>
        obtain ⟨hc,hw⟩ := step_labels (omegaDescend o u w) n c hb
        exact OmegaSelectedWordReach.next _ (ih hw) ⟨c,hc⟩

theorem child_reach (u a : N) (n : TreeN)
    (h : OmegaSelectedWordReach o u (r248Arity n) a) :
    u = a ∨ ∃ i : J n, OmegaSelectedWordReach o (omegaStep o u i.idx) (r248Arity n) a := by
    induction h with
    | origin => exact Or.inl rfl
    | next v _ c ih =>
      right
      rcases ih with he | ⟨i,hi⟩
      · subst v
        exact ⟨c,OmegaSelectedWordReach.origin⟩
      · exact ⟨i,OmegaSelectedWordReach.next v hi c⟩

theorem common_fixed (u a : N) (n m : TreeN) (hnm : TreeN.PathLE n m)
    (ha : u ≠ a) (hc : OmegaSelectedWordReach o u (r248Arity n) a)
    (x : H u) (hx : P u (Q a n) x = x) : turn u n m x = x := by
    have hu : P u (Q u n) x = x := by
      rw [← hx,omegaHaarCompletion_reminimize_nested_up u (Q a n) (Q u n) ⟨TreeN.le_refl _,hc⟩]
    obtain ⟨i,hi⟩ := (child_reach u a n hc).resolve_left ha
    have ht : OmegaHaarAnchorLE (Q a n) (cut u n m i) := by
      apply omegaHaarAnchorLE_trans (Q a n) (cut u n n i) (cut u n m i)
      · exact ⟨TreeN.le_refl _,hi⟩
      · exact ⟨hnm,OmegaSelectedWordReach.origin⟩
    have hf : P u (cut u n m i) x = x := by
      rw [← hx,omegaHaarCompletion_reminimize_nested_up u (Q a n) (cut u n m i) ht]
    have hs : star u n m x = x := by
      apply omegaHaarCompletion_pair_ext u
      intro y
      have he : P u (cut u n m i) (star u n m y) = P u (cut u n m i) y :=
        present u n m i _ y (Child.nodup_enum _) (Child.mem_enum _ i)
      rw [← star_pair,← hf,← omegaHaarCompletion_reminimize_selfAdjoint,he,
        omegaHaarCompletion_reminimize_selfAdjoint]
    have hm : childMirror u n m x = x := by
      apply omegaHaarCompletion_pair_ext u
      intro y
      rw [child_read,hs,omegaRealTwo_mul_eq_add,add_assoc,add_neg_cancel,add_zero]
    change omegaHaarCompletion_reflection u (Q u n) (childMirror u n m x) = _
    rw [hm]
    apply omegaHaarCompletion_pair_ext u
    intro y
    rw [omegaHaarCompletion_pair_reflection_right,hu,omegaRealTwo_mul_eq_add,
        add_assoc,add_neg_cancel,add_zero]

theorem outside_star (u a : N) (n m c : TreeN) (L : List (J n))
    (ha : ¬ OmegaInCone o u a) :
    family u n m L (U u (a,c)) = Z u := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      have hz : P u (cut u n m j) (U u (a,c)) = Z u := by
        apply p3dr_omitted_edge_unit
        intro b he
        apply ha
        obtain ⟨w,hw⟩ := r227_cut_parent_in_cone _ _ b _ he
        refine ⟨w ++ [j.idx], ?_⟩
        rw [omega_descend_append_one]
        exact hw
      rw [family_cons,hz,ih,omegaHaarCompletion_zero_add]

theorem outside_fixed (u a : N) (n m c : TreeN) (ha : ¬ OmegaInCone o u a) :
    turn u n m (U u (a,c)) = U u (a,c) := by
    have hu : P u (Q u n) (U u (a,c)) = Z u := by
      apply p3dr_omitted_edge_unit
      exact fun b h => ha (r227_cut_parent_in_cone _ _ b _ h)
    have hs : star u n m (U u (a,c)) = Z u := outside_star u a n m c _ ha
    apply omegaHaarCompletion_pair_ext u
    intro x
    change B u x (omegaHaarCompletion_reflection u (Q u n) (childMirror u n m (U u (a,c)))) = _
    rw [omegaHaarCompletion_pair_reflection_right,← omegaHaarCompletion_reminimize_selfAdjoint,
      child_read,hs,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
      omegaHaarCompletion_reminimize_selfAdjoint,hu,omegaHaarCompletion_pair_zero_right,
      neg_zero,mul_zero,zero_add,child_read,hs,omegaHaarCompletion_pair_zero_right,
      mul_zero,zero_add,neg_neg]

theorem fixed_distance (u : N) (n m : TreeN) (x y : H u) (hy : turn u n m y = y) :
    δ u (turn u n m x) x ≤ (t*t) * δ u x y := by
    have h := p3j_sqdist_triangle_bound u (turn u n m x) y x
    have hi : δ u (turn u n m x) y = δ u x y := by
      have hh := StarBound.turn_distance u n m x y
      rw [hy,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hh
      exact hh
    rw [hi,p3g_sqdist_symm u y x,← omegaRealTwo_mul_eq_add,← mul_assoc] at h
    exact h

theorem ancestor_bound (u a : N) (n m : TreeN) (hnm : TreeN.PathLE n m)
    (ha : u ≠ a) (hc : OmegaSelectedWordReach o u (r248Arity n) a) (j : J n) :
    δ u (turn u n m (U u (a,j.idx))) (U u (a,j.idx)) ≤
      δ a (turn a n m (U a (a,j.idx))) (G a (U a (a,j.idx))) := by
    let x := U u (a,j.idx)
    let y := P u (Q a n) x
    have hy : turn u n m y = y :=
      common_fixed u a n m hnm ha hc y (omegaHaarCompletion_reminimize_idem u _ _)
    apply TreeR.le_trans (fixed_distance u n m x y hy)
    unfold y x
    rw [r73HaarSqDist,r73HaarSqDist,RootLayer.error_vector a n m _ (RootLayer.star_root _ _ _ _),
      omegaHaarCompletion_energy_scale,RootLayer.root_residual u a n j,RootLayer.root_residual a a n j]
    exact TreeR.le_refl _

def threshold (a : N) (c k : TreeN) : TreeN :=
    TreeN.maxN (ArityEmbedding.bound (labels a)) (RootLayer.threshold c k)

theorem other_comparison (p u a : N) (c n m : TreeN) (ha : u ≠ a)
    (hlabels : TreeN.PathLE (ArityEmbedding.bound (labels a)) n)
    (hcn : TreeN.PathLE c n) (hnm : TreeN.PathLE n m) :
    δ p (move p u n m (U p (a,c))) (U p (a,c)) ≤
      δ a (turn a n m (U a (a,c))) (G a (U a (a,c))) := by
    have hunit : U p (a,c) = R u p (U u (a,c)) := (RootLayer.rebase_unit u p _).symm
    unfold move
    rw [RootLayer.rebase_unit p u,hunit,RootLayer.rebase_distance]
    letI : Decidable (OmegaInCone o u a) := omegaConeDecidable u a
    by_cases h : OmegaInCone o u a
    · have hsmall : ∀ i, InL i (labels a) → TreeN.PathLT i (r248Arity n) := by
        intro i hi
        exact TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hi)
          (TreeN.le_trans hlabels (TreeN.le_trans (TreeN.le_succ n) (TreeN.le_succ (s n))))
      have hr : OmegaSelectedWordReach o u (r248Arity n) a := by
        obtain ⟨w,hw⟩ := h
        rw [← hw]
        apply reach
        rw [hw]
        exact hsmall
      let j : J n := ⟨c, TreeN.lt_succ_of_le (TreeN.le_trans hcn (TreeN.le_succ n))⟩
      exact ancestor_bound u a n m hnm ha hr j
    · have hzero : δ u (U u (a,c)) (U u (a,c)) = 𝟘 := by
        rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,
          (omegaHaarCompletion_difference_zero_iff _ _ _).mpr rfl,omegaHaarCompletion_pair_zero_left]
      rw [outside_fixed u a n m c h,hzero]
      exact r73_sqDist_nonneg _ _ _

theorem other_modulus (p a : N) (c k : TreeN) (u : N) (n m : TreeN) (ha : u ≠ a)
    (hn : TreeN.PathLE (threshold a c k) n) (hnm : TreeN.PathLE n m) :
    δ p (move p u n m (U p (a,c))) (U p (a,c)) ≤ ofQ (eps (K := QStar) k) := by
    have hc : TreeN.PathLE (RootLayer.threshold c k) n := TreeN.le_of_maxN_le_right hn
    have hlabels : TreeN.PathLE (ArityEmbedding.bound (labels a)) n := TreeN.le_of_maxN_le_left hn
    exact TreeR.le_trans (other_comparison p u a c n m ha hlabels (TreeN.le_of_maxN_le_left hc) hnm)
        (RootLayer.root_modulus a c k n m hc)

theorem other_limit (p a : N) (c k : TreeN) :
    ∃ n₀ : TreeN, ∀ (u : N) (n m : TreeN), u ≠ a → TreeN.PathLE n₀ n → TreeN.PathLE n m →
      δ p (move p u n m (U p (a,c))) (U p (a,c)) ≤ ofQ (eps (K := QStar) k) :=
    ⟨threshold a c k,other_modulus p a c k⟩

end LocalStar.Rootless.OtherRoot
