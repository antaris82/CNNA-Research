import StrictHistory
import Rootless_Global.G593HaarFiniteEdgeProjection

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.JoinedStar
open CNNA.RadiativeStability (dist dist_iso)
open CNNA.PreferenceMargin

namespace CNNA.ObserverCuts

local notation "o" => TreeN.zero
local notation "F" => TreeR QStar
local notation "Edge" => OmegaOrientedEdge o
local notation "Cut" => OmegaHaarAnchorIndex
variable (p : OmegaNode o) (i : Child (r248Arity o))
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "A" => omegaHaarCompletion_add p
local notation "Z" => omegaHaarCompletion_zero p
local notation "N" => r85D_energyNorm p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "Q" => omegaHaarCompletion_residual p
local notation "U" => r163EdgeUnit p
local notation "C" => r164EdgeProjection p
local notation "run" => Alternate.execute p i
local notation "abs" => SComplex.absR
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def extent : List Edge → TreeN
    | [] => o
    | e::l => TreeN.maxN e.2 (extent l)

theorem covered (l : List Edge) (e : Edge) (h : InL e l) : TreeN.PathLE e.2 (extent l) := by
    induction l with
    | nil => exact False.elim h
    | cons a l ih =>
        rw [extent]
        rcases h with he | he
        · subst e
          exact TreeN.le_maxN_left _ _
        · exact TreeN.le_trans (ih he) (TreeN.le_maxN_right _ _)

theorem invisible (l : List Edge) (n : TreeN) (hn : TreeN.PathLE (extent l) n) (x : H) :
    C l (A x (U (p,TreeN.succ n))) = C l x := by
    apply r164EdgeSum_congr
    intro e he
    have hg : e ≠ (p,TreeN.succ n) := by
        intro h
        have g := TreeN.le_trans (covered l e he) hn
        rw [h] at g
        exact TreeN.lt_irrefl _ (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self n) g)
    rw [r164EdgeCoord,r164EdgeCoord,omegaHaarCompletion_pair_add_left,
        r163EdgeUnit_pair_distinct p _ _ hg,add_zero]

theorem missing_tail (l m : List Edge) (x : H) (d : TreeN) :
    ∃ n : TreeN, TreeN.PathLT d n ∧
        C l (A x (U (p,n))) = C l x ∧ C m (A x (U (p,n))) = C m x ∧
        ∀ w : List Bool, B (run (U (p,n)) w) (run (A x (U (p,n))) w) =
            B (run (U (p,n)) w) (run x w) + 𝟙 := by
    let a := TreeN.maxN (extent l) (extent m)
    let b := TreeN.maxN a d
    refine ⟨TreeN.succ b,TreeN.lt_of_le_of_lt (TreeN.le_maxN_right a d) (TreeN.lt_succ_self b),
        invisible p l b (TreeN.le_trans (TreeN.le_maxN_left _ _) (TreeN.le_maxN_left a d)) x,
        invisible p m b (TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_maxN_left a d)) x,?_⟩
    intro w
    rw [WordTransport.word_pair,WordTransport.word_pair,omegaHaarCompletion_pair_add_right,
        r163EdgeUnit_pair_self]

def observation (a : Cut) (z x : H) (w : List Bool) := B z (P a (run x w))

theorem return_term (a b : Cut) (z x : H) (w : List Bool) :
    observation p i b z x w + -observation p i b z (P a x) w =
        B (P b z) (run (Q a x) w) := by
    change _ = B (P b z) (run (D x (P a x)) w)
    rw [Alternate.run_diff,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_reminimize_selfAdjoint]
    rfl

theorem return_bound (a b : Cut) (z x : H) (w : List Bool) :
    abs (observation p i b z x w + -observation p i b z (P a x) w) ≤ N (P b z) * N (Q a x) := by
    rw [return_term]
    have he : N (run (Q a x) w) = N (Q a x) :=
        norm_iso p (fun y => run y w) (WordTransport.word_pair p i w) _
    rw [← he]
    apply r67C_le_of_sq_le _ _ (r84C_mul_nonneg (r85D_energyNorm_nonneg p _) (r85D_energyNorm_nonneg p _))
    rw [r85D_absR_square,← r84C_idP,r85D_energyNorm_square,r85D_energyNorm_square,
        ← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    exact r61C_haarPair_cauchySchwarz p _ _

theorem disagreement (a c b : Cut) (z x : H) (w : List Bool) :
    abs (observation p i b z (P a x) w + -observation p i b z (P c x) w) ≤
        N (P b z) * (N (Q a x) + N (Q c x)) := by
    have h (u v t : F) : v + -t = -(u + -v) + (u + -t) := by
        rw [neg_add,neg_neg,add_comm (-u) v,add_assoc,← add_assoc (-u),neg_add_cancel,zero_add]
    rw [h (observation p i b z x w),left_distrib]
    apply TreeR.le_trans (SComplex.absR_add_le _ _)
    rw [SComplex.absR_neg]
    exact TreeR.add_le_add (return_bound p i a b z x w) (return_bound p i c b z x w)

theorem compatible_histories (a b : Cut) (x : H) (w u v : List Bool)
    (ha : valid p i x (margin p x (P a x)) w)
    (hb : valid p i x (margin p x (P b x)) w)
    (hu : valid p i (P a x) 𝟘 u) (hv : valid p i (P b x) 𝟘 v)
    (lu : u.length = w.length) (lv : v.length = w.length) : u = w ∧ v = w :=
    ⟨unique p i _ _ _ hu (transport p i _ _ _ ha) lu,
     unique p i _ _ _ hv (transport p i _ _ _ hb) lv⟩

end CNNA.ObserverCuts
