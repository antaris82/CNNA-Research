import Phase3_0223.CL221ParentReturn
import Phase3_0224.CL222JoinedSupport
import Phase3_0224.CL222StarSupport

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.SharedTicks
open StarCompression StarSampling JoinedStar ParentReturn

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "I" => Child (r248Arity o)
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "R" => omegaHaarCompletion_rebase
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero

def first (p : N) : H p → H p := triple (W0 p)
def second (p : N) (i : I) : H p → H p := triple (W1 p i)

theorem one_seven : TreeN.PathLT TreeN.one seven :=
  TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _)

theorem first_static (p : N) (x : H p) : D0 p (first p x) = D0 p x :=
  parent_return p o TreeN.one (TreeN.zero_lt_succ _) binary_triple x

theorem second_static (p : N) (i : I) (x : H p) : D1 p i (second p i x) = D1 p i x := by
  rw [second,second_rebase,D1,← omegaHaarCompletion_reminimize_rebase]
  change R (v p i) p (omegaHaarCompletion_reminimize _ _
    (StarPeriod.triple (v p i) TreeN.one seven (R p (v p i) x))) = _
  rw [parent_return _ _ _ one_seven ternary_nine,omegaHaarCompletion_reminimize_rebase,
    omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]

theorem shared_static (p : N) (i : I) (x : H p) : E0 p (second p i x) = E0 p x :=
  e0_second_of_d1 p i x (second_static p i x)

theorem first_square (p : N) (x : H p) : first p (first p x) = x :=
  StarPeriod.sixth p o TreeN.one (TreeN.zero_lt_succ _) binary_triple x

theorem first_self (p : N) (x y : H p) : B p x (first p y) = B p (first p x) y :=
  StarPeriod.triple_self p o TreeN.one (TreeN.zero_lt_succ _) binary_triple x y

theorem second_square (p : N) (i : I) (x : H p) : second p i (second p i x) = x := by
  unfold second
  rw [second_rebase,second_rebase,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
  change R (v p i) p (StarPeriod.triple (v p i) TreeN.one seven
    (StarPeriod.triple (v p i) TreeN.one seven (R p (v p i) x))) = _
  rw [StarPeriod.sixth _ _ _ one_seven ternary_nine,omegaHaarCompletion_rebase_comp,
    omegaHaarCompletion_rebase_id]

theorem second_pair (p : N) (i : I) (x y : H p) :
    B p (second p i x) (second p i y) = B p x y := by
  unfold second
  rw [second_rebase,second_rebase,r252_rebase_pair]
  change B (v p i) (StarPeriod.triple (v p i) TreeN.one seven (R p (v p i) x))
    (StarPeriod.triple (v p i) TreeN.one seven (R p (v p i) y)) = _
  rw [StarPeriod.triple_pair,r252_rebase_pair]

theorem second_self (p : N) (i : I) (x y : H p) :
    B p x (second p i y) = B p (second p i x) y := by
  rw [← second_pair p i x (second p i y),second_square]

set_option maxRecDepth 4096 in
theorem competition (p : N) (i : I) (x : H p) :
    first p (second p i x) = second p i (first p x) ∧
    first p (second p i (first p (second p i x))) = x :=
  StarSupport.adjacent p o TreeN.one (TreeN.zero_lt_succ _) binary_triple
    (first_static p) (second p i) (second_square p i) (second_pair p i) (shared_static p i) x

theorem residual_fixed (p : N) (i : I) (x : H p) :
    first p (D p (second p i x) x) = D p (second p i x) x := by
  apply StarSupport.fixes_kernel p o TreeN.one (TreeN.zero_lt_succ _) binary_triple (first_static p)
  apply (omegaHaarCompletion_pair_definite p _).mp
  let d := D p (second p i x) x
  have he : star p o TreeN.one (second p i x) = star p o TreeN.one x := shared_static p i x
  change B p (star p o TreeN.one d) (star p o TreeN.one d) = 𝟘
  rw [star_pair,star_idem]
  unfold d
  rw [omegaHaarCompletion_pair_difference_left,← star_pair,← star_pair,he,add_neg_cancel]

def run {α : Type} (T : α → α) (x : α) : TreeN → α
  | [] => x
  | _::n => T (run T x n)

theorem even {α : Type} (T : α → α) (h : ∀ x, T (T x) = x) (x : α) (n : TreeN) :
    run T x (TreeN.two * n) = x := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change run T x (TreeN.two * s n) = x
    rw [TreeN.mul_succ]
    change T (T (run T x (TreeN.two*n))) = x
    rw [h,ih]

theorem split (n : TreeN) :
    (∃ j, n = TreeN.two*j) ∨ ∃ j, n = s (TreeN.two*j) := by
  induction n with
  | nil => exact Or.inl ⟨o,rfl⟩
  | cons c n ih =>
    cases c
    rcases ih with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact Or.inr ⟨j,rfl⟩
    · exact Or.inl ⟨s j,by rw [TreeN.mul_succ]; rfl⟩

theorem later (p : N) (i : I) (x : H p) (n : TreeN) :
    D1 p i (run (second p i) x n) = D1 p i x ∧ E0 p (run (second p i) x n) = E0 p x := by
  induction n with
  | nil => exact ⟨rfl,rfl⟩
  | cons _ n ih => rw [run,second_static,shared_static]; exact ih

def Joint (p : N) (i : I) (r t : TreeN) (U : H p → H p) : Prop :=
  ∀ x, E0 p (U x) = E0 p (run (first p) x r) ∧
    D1 p i (U x) = D1 p i (run (second p i) x t)

theorem matching_iff (p : N) (i : I) (r t : TreeN) :
    (∃ U, Joint p i r t U) ↔ ∃ j, r = TreeN.two*j := by
  constructor
  · intro ⟨U,hU⟩
    rcases split r with h | ⟨j,hj⟩
    · exact h
    · have h := hU (probe p i)
      rw [hj] at h
      have hh (x : H p) : run (first p) x (s (TreeN.two*j)) = first p x :=
        congrArg (first p) (even (first p) (first_square p) x j)
      rw [hh,(later p i _ t).1] at h
      exact False.elim (no_joint_record p i _ ⟨h.1,h.2.trans (second_static p i _).symm⟩)
  · intro ⟨j,hj⟩
    refine ⟨fun x => run (second p i) x t,?_⟩
    intro x
    rw [hj,even (first p) (first_square p)]
    exact ⟨(later p i x t).2,rfl⟩

end LocalStar.Rootless.SharedTicks
