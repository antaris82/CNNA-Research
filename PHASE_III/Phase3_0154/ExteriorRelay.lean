import Phase3_0152.PrimitiveWordSupport
import Phase3_0154.ExteriorCutBank
import Phase3_0154.ExteriorLetters
import Rootless_Global.G568HaarResponseCovariance

open CSR CRing TreeR TField ListOps

namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_rebase
local notation "c₀" => p3daBinaryChild
local notation "e" => p3daBinaryMode

abbrev p3exRunCuts (p : N) (cuts : List OmegaHaarAnchorIndex) (x : H p) : H p :=
    p3psWord p cuts x

theorem p3ex_run_rebase (o p : N) (cuts : List OmegaHaarAnchorIndex) (x : H o) :
    B o p (p3exRunCuts o cuts x) = p3exRunCuts p cuts (B o p x) := by
    induction cuts generalizing x with
    | nil => rfl
    | cons h cuts ih =>
        change B o p (p3exRunCuts o cuts (R o h x)) = p3exRunCuts p cuts (R p h (B o p x))
        rw [ih,omegaHaarCompletion_reflection_rebase]

theorem p3ex_mode_reanchor (o p : N) (w : R248Word TreeN.zero) :
    B o p (e o w) =
        B (omegaSelectedWordNode TreeN.zero o w) p
            (e (omegaSelectedWordNode TreeN.zero o w) []) := by
    let t := omegaSelectedWordNode TreeN.zero o w
    let d := r249Amplitude TreeN.zero c₀
    change B o p (r228Block o (r249Base o TreeN.zero) w d) = B t p (r228Block t ⟨t,TreeN.zero⟩ [] d)
    rw [r228_block_reanchor o (r249Base o TreeN.zero) w d (r249_amp_balanced _ _)]
    change B o p (r228Block o ⟨t,TreeN.zero⟩ [] d) = _
    rw [← r249_ancestor_rebase o t TreeN.zero d (r249_amp_balanced _ _)]
    unfold r248Ancestor
    rw [omegaHaarCompletion_rebase_comp]

theorem p3ex_link_descent (o p : N) (w : R248Word TreeN.zero)
    (cuts : List OmegaHaarAnchorIndex)
    (h : p3exRunCuts o cuts (e o []) = e o w) :
    p3exRunCuts p cuts (B o p (e o [])) =
        B (omegaSelectedWordNode TreeN.zero o w) p (e (omegaSelectedWordNode TreeN.zero o w) []) := by
    rw [← p3ex_run_rebase,h,p3ex_mode_reanchor]

def p3exLeft (o : N) : N :=
    omegaSelectedWordNode TreeN.zero o [c₀]

def p3exRelayCuts (localCuts : N → List OmegaHaarAnchorIndex) (o : N) :
    TreeN → List OmegaHaarAnchorIndex
    | [] => []
    | _ :: n => localCuts o ++ p3exRelayCuts localCuts (p3exLeft o) n

def p3exRelayAnchor (o : N) : TreeN → N
    | [] => o
    | _ :: n => p3exRelayAnchor (p3exLeft o) n

theorem p3ex_run_append (p : N) (s t : List OmegaHaarAnchorIndex) (x : H p) :
    p3exRunCuts p (s++t) x = p3exRunCuts p t (p3exRunCuts p s x) := by
    unfold p3exRunCuts p3psWord
    rw [List.foldl_append]

theorem p3ex_relay_endpoint (p o : N) (n : TreeN) (localCuts : N → List OmegaHaarAnchorIndex)
    (h : ∀ t, p3exRunCuts t (localCuts t) (e t []) = e t [c₀]) :
    p3exRunCuts p (p3exRelayCuts localCuts o n) (B o p (e o [])) =
        B (p3exRelayAnchor o n) p (e (p3exRelayAnchor o n) []) := by
    induction n generalizing o with
    | nil => rfl
    | cons c n ih =>
        rw [p3exRelayCuts,p3exRelayAnchor,p3ex_run_append,p3ex_link_descent o p [c₀] (localCuts o) (h o)]
        exact ih (p3exLeft o)

theorem p3ex_relay_count (o : N) (n k : TreeN) (localCuts : N → List OmegaHaarAnchorIndex)
    (h : ∀ t, LocalStar.countL (localCuts t) = k) :
    LocalStar.countL (p3exRelayCuts localCuts o n) = n*k := by
    induction n generalizing o with
    | nil => rfl
    | cons c n ih =>
        rw [p3exRelayCuts,p3ps_count_append,ih,h,TreeN.cons_mul]

def p3exZeroChild (o : N) : N :=
    omegaSelectedWordNode TreeN.zero o [c₀]

def p3exSeamCut (o : N) : OmegaHaarAnchorIndex :=
    r249Deep o TreeN.zero TreeN.two [c₀,c₀]

theorem p3ex_seam_nested (o : N) : OmegaHaarAnchorLE (p3exSeamCut (p3exZeroChild o)) (p3exSeamCut o) := by
    refine ⟨TreeN.le_refl _,(omegaSelectedWordReach_iff_image _ _ _ _).mpr ?_⟩
    exact ⟨[Child.first (TreeN.zero_lt_succ _)],rfl⟩

theorem p3ex_swap_nested (p : N) (a b : OmegaHaarAnchorIndex) (hab : OmegaHaarAnchorLE a b)
    (x : H p) : R p a (R p b x) = R p b (R p a x) := by
    have hc : omegaHaarCompletion_commutator p a b x = omegaHaarCompletion_zero p := by
        unfold omegaHaarCompletion_commutator
        rw [omegaHaarCompletion_reminimize_nested_down p a b hab,
            omegaHaarCompletion_reminimize_nested_up p a b hab]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    exact (omegaHaarCompletion_responseStep_reverse_eq_iff p a b x).mpr hc

theorem p3ex_seam_swap (p o : N) (x : H p) :
    R p (p3exSeamCut (p3exZeroChild o)) (R p (p3exSeamCut o) x) =
        R p (p3exSeamCut o) (R p (p3exSeamCut (p3exZeroChild o)) x) :=
    p3ex_swap_nested p _ _ (p3ex_seam_nested o) x

theorem p3ex_seam_in_word (p o : N) (pre post : List OmegaHaarAnchorIndex) (x : H p) :
    p3exRunCuts p (pre ++ [p3exSeamCut o,p3exSeamCut (p3exZeroChild o)] ++ post) x =
    p3exRunCuts p (pre ++ [p3exSeamCut (p3exZeroChild o),p3exSeamCut o] ++ post) x := by
    simp only [p3ex_run_append]
    change p3exRunCuts p post
        (R p (p3exSeamCut (p3exZeroChild o)) (R p (p3exSeamCut o) (p3exRunCuts p pre x))) =
      p3exRunCuts p post
        (R p (p3exSeamCut o) (R p (p3exSeamCut (p3exZeroChild o)) (p3exRunCuts p pre x)))
    rw [p3ex_seam_swap]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3ex_run_rebase
#print axioms LocalStar.Rootless.p3ex_mode_reanchor
#print axioms LocalStar.Rootless.p3ex_link_descent

#print axioms LocalStar.Rootless.p3ex_relay_endpoint
#print axioms LocalStar.Rootless.p3ex_relay_count

#print axioms LocalStar.Rootless.p3ex_seam_nested
#print axioms LocalStar.Rootless.p3ex_swap_nested
#print axioms LocalStar.Rootless.p3ex_seam_swap

#print axioms LocalStar.Rootless.p3ex_seam_in_word

#print axioms LocalStar.Rootless.p3ex_run_append
