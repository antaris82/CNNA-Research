import Phase3_0270.BornConclusion

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.SixArmDecision CNNA.FiniteGain CNNA.ReducedScores
namespace CNNA.BornRefinement

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "W" => omegaHaarCompletion_energy
local notation "Δ" => omegaHaarCompletion_difference
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "R" => nativeOutletSurvival
local notation "H" => c109Half
local notation "E" => (fun k => (ofQ (eps k) : F))
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 850000
set_option maxRecDepth 8192
open CNNA.BornLimit CNNA.BornAction CNNA.BornEffect CNNA.JointReduction
open CNNA.BornEscape CNNA.EarlyInlet CNNA.ReducedDecision
open CNNA.BornReadout CNNA.BornTerminal
local notation "Q" => r73HaarSqDist
open CNNA.BornApprox
local notation "J" => restrictInput
open CNNA.BornWindow
open CNNA.BornDistance

def Fixes (p : N) (c : TreeN → SixArm.Site) (d : Bool) (i : TreeN) (v : V p) : Prop :=
    Graph p (c i) i (rotor i) d v v

theorem nested_energy (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (y : TreeN → V p) (hy : ∀ i, Graph p (c i) i (rotor i) d x (y i))
        (i j : TreeN) (hf : Fixes p c d j (y i)) :
        Q p (y j) (y i) = W p (y j) + -W p (y i) := by
    have h : B p (y j) (y i) = W p (y i) := by
        rw [symmetric p (c j) j _ (rotor_unit j) d x _ _ _ (hy j) hf]
        exact (symmetric p (c i) i _ (rotor_unit i) d x _ _ _ (hy i)
            (fixed p (c i) i _ (rotor_unit i) d x _ (hy i))).symm.trans (omegaHaarCompletion_pair_self p _)
    rw [BornDistance.expand,omegaHaarCompletion_pair_comm p (y i) (y j),h,add_neg_cancel,neg_zero,add_zero]

theorem separation (p : N) (x : V p) (c : TreeN → SixArm.Site) (d : Bool)
        (y : TreeN → V p) (hy : ∀ i, Graph p (c i) i (rotor i) d x (y i))
        (t w : F) (ht : ConvergesTo (fun i => D (SixArm.bank p (c i) x)) t)
        (hw : ConvergesTo (fun i => mass p (c i) x d) w) (hp : 𝟘 < t) :
        ∃ k r, ∀ i, r ≤ₚ i → ∃ j, i ≤ₚ j ∧ ∀ l, j ≤ₚ l →
            E k < Q p (y l) (y i) ∧ ¬ Fixes p c d l (y i) ∧ ¬ Fixes p c d i (y l) := by
    obtain ⟨h,n,_,hn⟩ := finish p x c d _ y (fixed_fits p x c d) hy t w ht hw
    obtain ⟨k,hk⟩ := RealProtectedDecision.small_double
        (TreeR.mul_pos hp (TreeR.mul_pos c109_half_pos c109_half_pos))
    obtain ⟨r,hr⟩ := h (s k)
    have bound (i j : TreeN) (hi : r ≤ₚ i) (hj : r ≤ₚ j) :
            W p (y j) + -W p (y i) ≤ E k := by
        have h1 := TreeR.le_trans (hr j hj).1 (TreeR.add_le_add_right _ (hr i hi).2)
        rw [add_assoc,half] at h1
        have h2 := TreeR.add_le_add_right (-W p (y i)) h1
        dsimp only at h2
        rw [add_comm (W p (y i)) (ofQ _),add_assoc,add_neg_cancel,add_zero] at h2
        exact h2
    refine ⟨k,r,?_⟩
    intro i hi
    obtain ⟨j,hj⟩ := distance_floor p c y (y i) _ n diagonal_deep hn k
    refine ⟨TreeN.maxN i j,TreeN.le_maxN_left _ _,?_⟩
    intro l hl
    have hr' := TreeN.le_trans hi (TreeN.le_trans (TreeN.le_maxN_left _ _) hl)
    have hs := TreeR.lt_of_lt_of_le hk (hj l (TreeN.le_trans (TreeN.le_maxN_right _ _) hl))
    have hh := TreeR.add_lt_add_right (-E k) hs
    rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at hh
    refine ⟨hh,?_,?_⟩
    · intro he
      change E k < Q p (y l) (y i) at hh
      rw [nested_energy p x c d y hy i l he] at hh
      exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le hh (bound i l hi hr'))
    · intro he
      change E k < Q p (y l) (y i) at hh
      rw [p3g_sqdist_symm,nested_energy p x c d y hy l i he] at hh
      exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le hh (bound l i hr' hi))

end CNNA.BornRefinement
