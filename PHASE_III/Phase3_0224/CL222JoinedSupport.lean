import Phase3_0223.CL221JoinedStar

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.JoinedStar
open StarCompression

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_pair
local notation "R" => omegaHaarCompletion_rebase
local notation "Q" => r249Base
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "I" => Child (r248Arity o)
local notation "J" => Child (r248Arity TreeN.one)
local notation "m" => StarSampling.seven
local notation "t" => omegaRealTwo

theorem upper_support (p : N) (L : List J) (x : H p) :
    P p (Q p m) (family p TreeN.one m L x) = family p TreeN.one m L x := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons j L ih =>
      have h : TreeN.PathLE (r248Arity TreeN.one) (r248Arity m) :=
        TreeN.le_of_lt (TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _
         (TreeN.PathLT.succ_lt _ _ (TreeN.zero_lt_succ _))))
      have hl : OmegaHaarAnchorLE (cut p TreeN.one m j) (Q p m) :=
        p3gp_anchor_le p m j.idx (TreeN.lt_of_lt_of_le j.lt h)
      rw [family_cons,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_nested_up p _ _ hl,ih]

theorem e1_support (u : N) (i : I) (x : H u) :
    P u (Q (v u i) m) (E1 u i x) = E1 u i x := by
    rw [E1,← omegaHaarCompletion_reminimize_rebase,star,upper_support]

theorem sibling_d1 (u : N) (i j : I) (hji : j ≠ i) (x : H u) :
    D1 u j (D1 u i x) = Z u :=
    omegaHaarCompletion_reminimize_disjoint_zero u _ _ x
      (p3gp_sibling_disjoint u TreeN.one TreeN.one j.idx i.idx (fun he => hji (Child.ext he)))

theorem sibling_e1 (u : N) (i j : I) (hji : j ≠ i) (x : H u) :
    D1 u j (E1 u i x) = Z u := by
    have hh : R251EdgeDisjoint (Q (v u j) TreeN.one) (Q (v u i) m) :=
      p3gp_sibling_disjoint u TreeN.one m j.idx i.idx (fun he => hji (Child.ext he))
    rw [← e1_support u i x,D1,omegaHaarCompletion_reminimize_disjoint_zero u _ _ _ hh]

def secondMirror (u : N) (i : I) (x : H u) : H u :=
    D u (S u t (E1 u i x)) x

theorem second_formula (u : N) (i : I) (x : H u) :
    W1 u i x = D u (S u t (D1 u i (secondMirror u i x))) (secondMirror u i x) := by
    rw [W1,turn,omegaHaarCompletion_reflection_rebase,
      omegaHaarCompletion_rebase_difference,omegaHaarCompletion_rebase_scale,
      omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]
    rfl

theorem sibling_turn (u : N) (i j : I) (hji : j ≠ i) (x : H u) :
    D1 u j (W1 u i x) = D1 u j x := by
    have hd := sibling_d1 u i j hji (secondMirror u i x)
    have he := sibling_e1 u i j hji x
    unfold D1 at hd he
    rw [second_formula,D1,D1,omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_scale,hd,omegaHaarCompletion_scale_zeroVector,
      secondMirror,omegaHaarCompletion_reminimize_difference,
      omegaHaarCompletion_reminimize_scale,he,omegaHaarCompletion_scale_zeroVector]
    apply omegaHaarCompletion_pair_ext u
    intro w
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_zero_right,zero_add,zero_add,neg_neg]

theorem sibling_triple (u : N) (i j : I) (hji : j ≠ i) (x : H u) :
    D1 u j (triple (W1 u i) x) = D1 u j x := by
    rw [triple,sibling_turn u i j hji,sibling_turn u i j hji,sibling_turn u i j hji]

theorem e0_second_of_d1 (u : N) (i : I) (x : H u)
    (h : D1 u i (triple (W1 u i) x) = D1 u i x) :
    E0 u (triple (W1 u i) x) = E0 u x := by
    have hall : (fun j : I => P u (cut u o TreeN.one j) (triple (W1 u i) x)) =
        (fun j : I => P u (cut u o TreeN.one j) x) := by
      funext j
      by_cases hj : j = i
      · subst j
        exact h
      · exact sibling_triple u i j hj x
    unfold E0 star family
    rw [hall]

theorem shared_equivalence (u : N) (i : I) (x : H u) :
    E0 u (triple (W1 u i) x) = E0 u x ↔
      D1 u i (triple (W1 u i) x) = D1 u i x := by
    constructor
    · intro he
      have hh := congrArg (D1 u i) he
      rw [shared_read,shared_read] at hh
      exact hh
    · exact e0_second_of_d1 u i x

end LocalStar.Rootless.JoinedStar
