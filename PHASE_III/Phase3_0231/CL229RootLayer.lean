import Phase3_0223.CL221StarPeriod
import Phase3_0006.ProfileLimit
import Phase3_0120.BranchAccess

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RootLayer
open StarCompression StarResonance Energy FTree Ground PolyId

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
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "U" => r163EdgeUnit
local notation "Q" => r249Base
local notation "t" => omegaRealTwo
local notation "J" n => Child (r248Arity n)

theorem family_root (p : N) (n m c : TreeN) (L : List (J n)) :
    family p n m L (U p (p,c)) = Z p := by
    induction L with
    | nil => rfl
    | cons j L ih =>
      have hz : P p (cut p n m j) (U p (p,c)) = Z p := by
        apply p3dr_omitted_edge_unit
        intro a he
        exact omega_not_inCone_child_parent o p j.idx (r227_cut_parent_in_cone _ _ a _ he)
      rw [family_cons,hz,ih,omegaHaarCompletion_zero_add]

theorem star_root (p : N) (n m c : TreeN) : star p n m (U p (p,c)) = Z p :=
    family_root p n m c _

theorem error_vector (p : N) (n m : TreeN) (x : H p) (h : star p n m x = Z p) :
    D p (turn p n m x) (G p x) = S p t (D p x (P p (Q p n) x)) := by
    have hc : childMirror p n m x = G p x := by
      apply omegaHaarCompletion_pair_ext p
      intro w
      rw [child_read,h,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
        omegaHaarCompletion_pair_neg_right]
    change D p (omegaHaarCompletion_reflection p (Q p n) (childMirror p n m x)) _ = _
    rw [hc]
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_reflection_right,
      omegaHaarCompletion_reminimize_neg,omegaHaarCompletion_pair_neg_right,
      omegaHaarCompletion_pair_neg_right,neg_neg,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_difference_right,left_distrib,omegaRealTwo_mul_eq_add (B p w x),
      add_assoc,add_comm (t * -B p w (P p (Q p n) x))]

theorem root_residual (p u : N) (n : TreeN) (j : J n) :
    E p (D p (U p (u,j.idx)) (P p (Q u n) (U p (u,j.idx)))) =
      𝟙 + -ofQ ((𝟙 + -inv (r249P n)) * (𝟙 + -inv (r249P n))) := by
    let x := U p (u,j.idx)
    let y := P p (Q u n) x
    have hy : B p y y = B p x y := by
      unfold y
      rw [omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_idem]
    have he : B p x y = ofQ ((𝟙 + -inv (r249P n)) * (𝟙 + -inv (r249P n))) :=
      (r183RootProjectorEntry p u n j j).trans (by rw [pt_self])
    have hx : B p x x = 𝟙 := r163EdgeUnit_pair_self p _
    change E p (D p x y) = _
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        hx,omegaHaarCompletion_pair_comm p y x,hy,he,add_neg_cancel,neg_zero,add_zero]

def twice (r : QStar) : QStar := r + r

theorem root_exact (p : N) (n m : TreeN) (j : J n) :
    r73HaarSqDist p (turn p n m (U p (p,j.idx))) (G p (U p (p,j.idx))) =
      ofQ (twice (twice (twice (inv (r249P n)) + -(inv (r249P n) * inv (r249P n))))) := by
    have he (z : QStar) : 𝟙 + -((𝟙 + -z) * (𝟙 + -z)) = twice z + -(z*z) := by
      let x := PE.var o
      have hh : polyCheck (PE.one + -((PE.one + -x)*(PE.one + -x))) ((x+x) + -(x*x)) = true := by
        decide +kernel
      exact polyCheck_sound (ρ := lookup [z]) hh
    rw [r73HaarSqDist,error_vector p n m _ (star_root p n m j.idx),
        omegaHaarCompletion_energy_scale,root_residual p p n j,
        ← ofQ_neg,← ofQ_one,← ofQ_add,he,mul_assoc,omegaRealTwo_mul_eq_add,omegaRealTwo_mul_eq_add]
    unfold twice
    rw [← ofQ_add,← ofQ_add]

theorem rebase_unit (p a : N) (e : OmegaOrientedEdge o) :
    omegaHaarCompletion_rebase p a (U p e) = U a e := by
    apply omegaHaarCompletion_pair_ext a
    intro w
    have hh := r252_rebase_pair p a (omegaHaarCompletion_rebase a p w) (U p e)
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,
      r163EdgeUnit_pair,omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_edgeDrop] at hh
    rw [hh,r163EdgeUnit_pair]

theorem root_bound (p : N) (n m : TreeN) (j : J n) :
    r73HaarSqDist p (turn p n m (U p (p,j.idx))) (G p (U p (p,j.idx))) ≤
      ofQ (twice (twice (twice (inv (r249P n))))) := by
    have hp : (𝟘 : QStar) < r249P n := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have hq := TOField.le_of_lt (TOField.inv_pos hp)
    have ht := TOField.neg_le_neg (TOField.mul_nonneg hq hq)
    rw [neg_zero] at ht
    have hu := TOField.add_le_add_left (twice (inv (r249P n))) ht
    rw [add_zero] at hu
    have hh := TOField.add_le_add hu hu
    rw [root_exact]
    exact ofQ_le_ofQ (TOField.add_le_add hh hh)

def threshold (c k : TreeN) :=
    TreeN.maxN c (TOField.archBound (inv (eps (K := QStar) (s (s (s k))))))

theorem root_modulus (p : N) (c k n m : TreeN) (hn : TreeN.PathLE (threshold c k) n) :
    r73HaarSqDist p (turn p n m (U p (p,c))) (G p (U p (p,c))) ≤ ofQ (eps (K := QStar) k) := by
    have hc : TreeN.PathLE c n := TreeN.le_trans (TreeN.le_maxN_left _ _) hn
    let j : J n := ⟨c,TreeN.lt_succ_of_le (TreeN.le_trans hc (TreeN.le_succ n))⟩
    have he := p3f_arity_inverse_small TreeN.one (s (s (s k))) n
      (TreeN.le_trans (TreeN.le_maxN_right _ _) hn)
    rw [TreeN.one_add] at he
    have h1 := TOField.add_le_add he he
    rw [eps_succ_add] at h1
    have h2 := TOField.add_le_add h1 h1
    rw [eps_succ_add] at h2
    have h3 := TOField.add_le_add h2 h2
    rw [eps_succ_add] at h3
    exact TreeR.le_trans (root_bound p n m j) (ofQ_le_ofQ h3)

theorem root_limit (p : N) (c k : TreeN) :
    ∃ n₀ : TreeN, ∀ n m : TreeN, TreeN.PathLE n₀ n →
      r73HaarSqDist p (turn p n m (U p (p,c))) (G p (U p (p,c))) ≤ ofQ (eps (K := QStar) k) :=
    ⟨threshold c k,root_modulus p c k⟩

theorem rebase_distance (p a : N) (x y : H p) :
    r73HaarSqDist a (omegaHaarCompletion_rebase p a x) (omegaHaarCompletion_rebase p a y) =
      r73HaarSqDist p x y := by
    rw [r73HaarSqDist,← omegaHaarCompletion_rebase_difference,omegaHaarCompletion_energy_rebase]
    rfl

theorem root_rebased (p a : N) (c k : TreeN) :
    ∃ n₀ : TreeN, ∀ n m : TreeN, TreeN.PathLE n₀ n →
      r73HaarSqDist p (omegaHaarCompletion_rebase a p
        (turn a n m (omegaHaarCompletion_rebase p a (U p (a,c))))) (G p (U p (a,c))) ≤
          ofQ (eps (K := QStar) k) := by
    refine ⟨threshold c k,?_⟩
    intro n m hn
    have hh : G p (U p (a,c)) = omegaHaarCompletion_rebase a p (G a (U a (a,c))) := by
      rw [omegaHaarCompletion_rebase_neg,rebase_unit]
    rw [rebase_unit,hh,rebase_distance]
    exact root_modulus a c k n m hn

theorem omitted_fixed (p : N) (n m c : TreeN) (hc : ¬ TreeN.PathLT c (r248Arity n)) :
    turn p n m (U p (p,c)) = U p (p,c) := by
    have hz : P p (Q p n) (U p (p,c)) = Z p := by
      apply p3dr_omitted_edge_unit
      intro r he
      obtain ⟨_,j,_,hj⟩ := omegaSectorEdgeCut_member _ _ _ _ _ he
      have hh : c = j.idx := congrArg Prod.snd hj
      exact hc (hh.symm ▸ j.lt)
    have hm : childMirror p n m (U p (p,c)) = G p (U p (p,c)) := by
      apply omegaHaarCompletion_pair_ext p
      intro w
      rw [child_read,star_root,omegaHaarCompletion_pair_zero_right,mul_zero,
        zero_add,omegaHaarCompletion_pair_neg_right]
    change omegaHaarCompletion_reflection p (Q p n) (childMirror p n m (U p (p,c))) = _
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [hm,omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_neg,hz,
      omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,
      omegaHaarCompletion_pair_zero_right,neg_zero,mul_zero,zero_add,neg_neg]

theorem moving_error (p : N) (n m : TreeN) :
    let x := U p (p,r248Arity n)
    B p x x = 𝟙 ∧ r73HaarSqDist p (turn p n m x) (G p x) = (𝟙 + 𝟙) + (𝟙 + 𝟙) := by
    refine ⟨r163EdgeUnit_pair_self p _,?_⟩
    rw [omitted_fixed p n m _ (TreeN.lt_irrefl _),r73HaarSqDist,← omegaHaarCompletion_pair_self,
      omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_neg_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_neg_right,
      r163EdgeUnit_pair_self,neg_neg,neg_neg]

theorem no_uniform_root (p : N) (n m : TreeN) :
    ¬ ∀ c : TreeN, r73HaarSqDist p (turn p n m (U p (p,c))) (G p (U p (p,c))) ≤ 𝟙 := by
    intro h
    have hh := h (r248Arity n)
    rw [(moving_error p n m).2] at hh
    have h1 := TOField.add_lt_add_left (𝟙 : QStar) TOField.zero_lt_one
    rw [add_zero] at h1
    have h2 := TOField.add_lt_add_left ((𝟙 : QStar) + 𝟙) (TOField.lt_trans TOField.zero_lt_one h1)
    rw [add_zero] at h2
    have he := TreeR.ofQ_lt_ofQ (TOField.lt_trans h1 h2)
    rw [ofQ_add,ofQ_add,ofQ_one] at he
    exact TreeR.not_lt_of_le hh he

end LocalStar.Rootless.RootLayer
