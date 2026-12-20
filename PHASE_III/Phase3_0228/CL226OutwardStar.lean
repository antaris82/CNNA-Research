import Phase3_0223.CL221JoinedStar
import Phase3_0217.CL215ProjectiveDynamics
import Phase3_0223.CL221StarPeriod

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.OutwardStar
open StarCompression

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "R" => omegaHaarCompletion_rebase
local notation "Q" => r249Base

def out (p : N) (n m : TreeN) (x : H p) : H p :=
    R (p3dotOut n).root p
      (turn (p3dotOut n).root n m (R p (p3dotOut n).root x))

def first (n : TreeN) : Child (r248Arity n) := ⟨o,TreeN.zero_lt_succ _⟩

theorem spine_step (n : TreeN) :
    omegaStep o (p3dotOut (s n)).root o = (p3dotOut n).root := by
    change OmegaNode.spine (-TreeZ.ofN (s n) + 𝟙) = (OmegaNode.spine (-TreeZ.ofN n) : N)
    rw [← TreeN.add_one n,TreeZ.ofN_add,TreeZ.ofN_one,neg_add,TreeZ.add_assoc',neg_add_cancel,add_zero]

theorem first_contains (k n m : TreeN) (hkn : TreeN.PathLT k n) (hnm : TreeN.PathLE n m) :
    OmegaHaarAnchorLE (p3dotOut k) (cut (p3dotOut n).root n m (first n)) := by
    cases n with
    | nil => exact False.elim (TreeN.not_lt_zero k hkn)
    | cons a n =>
      cases a
      have hk : TreeN.PathLE k n := TreeN.le_of_lt_succ hkn
      have hm : TreeN.PathLE n m := TreeN.le_trans (TreeN.le_succ n) hnm
      change OmegaHaarAnchorLE (p3dotOut k) ⟨omegaStep o (p3dotOut (s n)).root o,m⟩
      rw [spine_step]
      exact omegaHaarAnchorLE_trans _ (p3dotOut n) _ (p3dot_out_monotone k n hk)
        (p3dot_same_root_arity _ n m hm)

theorem out_pair (p : N) (n m : TreeN) (x y : H p) :
    B p (out p n m x) (out p n m y) = B p x y := by
    rw [out,out,r252_rebase_pair,StarPeriod.turn_pair,r252_rebase_pair]

theorem out_fixed (p : N) (k n m : TreeN) (hkn : TreeN.PathLT k n)
    (hnm : TreeN.PathLE n m) (x : H p) :
    out p n m (P p (p3dotOut k) x) = P p (p3dotOut k) x := by
    let u := (p3dotOut n).root
    let y := R p u (P p (p3dotOut k) x)
    have hfix (a : OmegaHaarAnchorIndex) (ha : OmegaHaarAnchorLE (p3dotOut k) a) :
        P u a y = y := by
      unfold y
      rw [← omegaHaarCompletion_reminimize_rebase,omegaHaarCompletion_reminimize_nested_up p _ _ ha]
    have hd : P u (Q u n) y = y := hfix _ (p3dot_out_monotone k n (TreeN.le_of_lt hkn))
    have he : star u n m y = y :=
      JoinedStar.child_fix u n m (first n) y (hfix _ (first_contains k n m hkn hnm))
    change R u p (turn u n m y) = _
    rw [JoinedStar.turn_fixed u n m y hd he]
    unfold y
    rw [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]

theorem out_read (p : N) (k n m : TreeN) (hkn : TreeN.PathLT k n)
    (hnm : TreeN.PathLE n m) (x : H p) :
    P p (p3dotOut k) (out p n m x) = P p (p3dotOut k) x := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,← omegaHaarCompletion_reminimize_selfAdjoint]
    exact (congrArg (fun z => B p z (out p n m x)) (out_fixed p k n m hkn hnm w).symm).trans
      (out_pair p n m _ x)

theorem eventual_region (p : N) (a : OmegaHaarAnchorIndex) :
    ∃ k : TreeN, ∀ n m : TreeN, TreeN.PathLT k n → TreeN.PathLE n m →
      ∀ x : H p, out p n m (P p a x) = P p a x ∧ P p a (out p n m x) = P p a x := by
    obtain ⟨k,hk⟩ := p3dot_out_cofinal a
    have h := hk k (TreeN.le_refl k)
    refine ⟨k,?_⟩
    intro n m hkn hnm x
    constructor
    · have he := out_fixed p k n m hkn hnm (P p a x)
      rw [omegaHaarCompletion_reminimize_nested_up p _ _ h] at he
      exact he
    · have he := congrArg (P p a) (out_read p k n m hkn hnm x)
      rw [omegaHaarCompletion_reminimize_nested_down p _ _ h,
        omegaHaarCompletion_reminimize_nested_down p _ _ h] at he
      exact he

end LocalStar.Rootless.OutwardStar
