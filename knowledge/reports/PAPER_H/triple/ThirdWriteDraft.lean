import MutualReadDraft
import RowBudgetDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ThirdWrite
open JoinedStar JoinedMean SharedTicks MutualRead StarCompression StarResonance OtherRoot

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)
local notation "t" => omegaRealTwo
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => r249Base
local notation "L" => omegaHaarCompletion_rebase
local notation "J" => OmegaHaarNamedEnergyCompletion
local notation "V" => ffMCSibV

theorem narrow_zero (w : N) (i : I) : star w o o (V w o i) = omegaHaarCompletion_zero w := by
    have hh := full_column w o o (TreeN.le_refl _) i
    have hg : gain o o = 𝟘 := by rw [gain,add_neg_cancel,zero_mul,mul_zero]
    rw [hg,ofQ_zero,omegaHaarCompletion_scale_zero] at hh
    exact (RowBudget.support w o o (TreeN.le_refl _) _ _).symm.trans hh

theorem reverse_ref (w : N) (i : I) :
    turn w o o (V w o i) = omegaHaarCompletion_neg w (V w o i) := by
    apply (omegaHaarCompletion_difference_zero_iff w _ _).mp
    rw [RootLayer.error_vector w o o _ (narrow_zero w i)]
    have hh : P w (D w o) (V w o i) = V w o i := r249_eval_fixed w o [] i
    rw [hh,(omegaHaarCompletion_difference_zero_iff w _ _).mpr rfl,
        omegaHaarCompletion_scale_zeroVector]

theorem on_kernel (w : N) (x : J w) (h : P w (D w o) x = omegaHaarCompletion_zero w) :
    turn w o o x = x := by
    have hz : star w o o x = omegaHaarCompletion_zero w := by
      apply omegaHaarCompletion_pair_ext w
      intro y
      have hu : P w (D w o) (star w o o y) = star w o o y :=
        RowBudget.support w o o (TreeN.le_refl _) _ _
      rw [← star_pair,← hu,omegaHaarCompletion_reminimize_selfAdjoint,h,
        omegaHaarCompletion_pair_zero_right,omegaHaarCompletion_pair_zero_right]
    apply omegaHaarCompletion_pair_ext w
    intro y
    change omegaHaarCompletion_pair w y (omegaHaarCompletion_reflection w (D w o) (childMirror w o o x)) = _
    rw [omegaHaarCompletion_pair_reflection_right,← omegaHaarCompletion_reminimize_selfAdjoint,
      child_read,hz,omegaHaarCompletion_pair_zero_right,mul_zero,zero_add,
      omegaHaarCompletion_reminimize_selfAdjoint,h,omegaHaarCompletion_pair_zero_right,
      neg_zero,mul_zero,zero_add,child_read,hz,omegaHaarCompletion_pair_zero_right,
      mul_zero,zero_add,neg_neg]

variable (p : N) (i : I)
local notation "H" => J p
local notation "w" => tip p i old
local notation "B" => omegaHaarCompletion_pair p
local notation "G" => omegaHaarCompletion_neg p
local notation "A" => omegaHaarCompletion_add p
local notation "Z" => omegaHaarCompletion_zero p
local notation "M" => keep p i
local notation "R" => Interleave.lost p i
local notation "Q" => ReverseRead.lost p i
local notation "X" => prep p i
local notation "z₀" => z p i

def write := move p w o o

theorem write_pair (x y : H) : B (write p i x) (write p i y) = B x y :=
    move_pair p w o o x y

theorem write_neg (x : H) : write p i (G x) = G (write p i x) := by
    unfold write move
    rw [omegaHaarCompletion_rebase_neg,turn_neg,omegaHaarCompletion_rebase_neg]

theorem write_add (x y : H) : write p i (A x y) = A (write p i x) (write p i y) := by
    unfold write move
    rw [omegaHaarCompletion_rebase_add,turn_add,omegaHaarCompletion_rebase_add]

theorem write_ref : write p i z₀ = G z₀ := by
    change L w p (turn w o o (L p w (L w p (V w o i)))) = G (L w p (V w o i))
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id,reverse_ref,
        omegaHaarCompletion_rebase_neg]

theorem passive (x : H) (h : P p (D w o) x = Z) : write p i x = x := by
    have he : P w (D w o) (L p w x) = omegaHaarCompletion_zero w := by
      rw [← omegaHaarCompletion_reminimize_rebase,h]
      apply (omegaHaarCompletion_pair_definite _ _).mp
      rw [r252_rebase_pair,omegaHaarCompletion_pair_zero_left]
    unfold write move
    rw [on_kernel w _ he,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]

theorem write_R : write p i R = R := by
    apply passive
    have hn : OmegaHaarAnchorLE (D w o) (D (v p i) TreeN.one) :=
      ⟨TreeN.zero_le _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[old],rfl⟩⟩
    have he : P p (D (v p i) TreeN.one) R = Z := Interleave.hidden_shared p i
    rw [← omegaHaarCompletion_reminimize_nested_down p _ _ hn,he,
      omegaHaarCompletion_reminimize_zero]

theorem write_Q : write p i Q = Q := by
    apply passive
    let j : I := ⟨o,TreeN.zero_lt_succ _⟩
    have hn : OmegaHaarAnchorLE (D w o) (D p o) :=
      ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨[j,i],rfl⟩⟩
    have he : P p (D p o) Q = Z := ReverseRead.off_parent p i
    rw [← omegaHaarCompletion_reminimize_nested_down p _ _ hn,he,
      omegaHaarCompletion_reminimize_zero]

theorem write_prep (a b : Bool) :
    write p i (X a b) = G (X (!a) (!b)) := by
    have hs (c : Bool) (x : H) (h : write p i x = x) :
        write p i (signed p c x) = G (signed p (!c) x) := by
      cases c
      · exact (write_neg p i x).trans (congrArg G h)
      · change write p i x = G (G x)
        rw [h]
        apply omegaHaarCompletion_pair_ext p
        intro y
        rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
    rw [prep,write_add,write_ref,write_add,hs a _ (write_R p i),hs b _ (write_Q p i),prep]
    apply omegaHaarCompletion_pair_ext p
    intro y
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,neg_add]

theorem ref_safe (x : H) :
    B z₀ (W0 p x) = B z₀ x ∧ B z₀ (W1 p i x) = B z₀ x ∧
    B z₀ (write p i x) = -B z₀ x := by
    have h := StrictChoice.upper_pair p z₀ x
    have k := StrictChoice.lower_pair p i z₀ x
    have e := write_pair p i z₀ x
    rw [z_stays] at h
    rw [show W1 p i z₀ = z₀ from second_stays p i old] at k
    rw [write_ref,omegaHaarCompletion_pair_neg_left] at e
    exact ⟨h,k,by rw [← e,neg_neg]⟩

theorem up_neg (x : H) : up p i (G x) = up p i x := by
    rw [up,Interleave.turn_neg0,Interleave.keep_neg,omegaHaarCompletion_pair_neg_right,
      MutualRead.square,neg_mul,mul_neg,neg_neg]
    rfl

theorem down_neg (x : H) : down p i (G x) = down p i x := by
    have hn (a : H) : W1 p i (G a) = G (W1 p i a) := by
      rw [W1,omegaHaarCompletion_rebase_neg,turn_neg,omegaHaarCompletion_rebase_neg]
      rfl
    rw [down,hn,Interleave.keep_neg,omegaHaarCompletion_pair_neg_right,
      MutualRead.square,neg_mul,mul_neg,neg_neg]
    rfl

theorem flips (a b : Bool) :
    up p i (write p i (X a b)) = up p i (X (!a) (!b)) ∧
    down p i (write p i (X a b)) = down p i (X (!a) (!b)) := by
    rw [write_prep,up_neg,down_neg]
    exact ⟨rfl,rfl⟩
