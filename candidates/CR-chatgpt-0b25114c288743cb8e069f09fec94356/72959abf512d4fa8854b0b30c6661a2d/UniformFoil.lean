import FoilObserver

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless ListOps
open CNNA.FoilObserver
open CNNA.ObserverCuts
open CNNA.PreferenceMargin

namespace CNNA.UniformFoil

local notation "o" => TreeN.zero
local notation "F" => TreeR QStar
local notation "δ" => (eps : TreeN → QStar)
local notation "Edge" => OmegaOrientedEdge o
variable (p : OmegaNode o)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "D" => omegaHaarCompletion_difference p
local notation "N" => r85D_energyNorm p
local notation "C" => r164EdgeProjection p
local notation "L" => omegaEdgeExhaustion
local notation "abs" => SComplex.absR
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

theorem finite_read (l : List Edge) (x : H) :
    B x (C l x) = omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p x).potential l := by
    rw [r164EdgeProjection,r164EdgeSum_pair_right,omegaRealEnergyOn]
    apply SComplex.sumRL_congr
    intro e _
    rw [r164EdgeCoord_drop,omegaRealEdgeCost]

theorem finite_defect (l : List Edge) (hl : NodupL l) (x : H) :
    N (D x (C l x))*N (D x (C l x)) =
        E x + -omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p x).potential l := by
    rw [r85D_energyNorm_square,← omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,
        r164EdgeProjection_selfAdjoint,r164EdgeProjection_selfAdjoint,
        r164EdgeProjection_idem p _ hl,add_neg_cancel,neg_zero,add_zero,
        omegaHaarCompletion_pair_self,finite_read]

theorem exhaust (x : H) (k : TreeN) :
    ∃ m : TreeN, ∀ j, m ≤ₚ j → N (D x (C (L j) x)) ≤ ofQ (δ k) := by
    obtain ⟨m,hm⟩ := omegaHaarCompletion_exhaustion_converges p x (k+k)
    refine ⟨m,?_⟩
    intro j hj
    have e : (𝟘 : F) ≤ ofQ (δ k) := by
        rw [← ofQ_zero]
        exact ofQ_le_ofQ (eps_nonneg k)
    apply r67C_le_of_sq_le _ _ e
    rw [finite_defect p _ (omegaEdgeExhaustion_nodup j),← ofQ_mul,← eps_add]
    let t := omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p x).potential (L j)
    have h : E x ≤ t + ofQ (δ (k+k)) := (hm j hj).2
    have g := TreeR.add_le_add_right (-t) h
    rw [add_comm t,add_assoc,add_neg_cancel,add_zero] at g
    exact g

theorem uniform_chord (x : H) (k : TreeN) :
    ∃ m : TreeN, ∀ j, m ≤ₚ j → ∀ (b : TreeN) (c : Child (r248Arity b)) (n : TreeN),
        abs (increment p b c n x + -increment p b c n (C (L j) x)) ≤
            chord p b c n * ofQ (δ k) := by
    obtain ⟨m,hm⟩ := exhaust p x k
    refine ⟨m,?_⟩
    intro j hj b c n
    exact TreeR.le_trans (coherent_bound p b c n x (C (L j) x))
        (TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p _) (hm j hj))

theorem uniform_history (x : H) (k : TreeN) :
    ∃ m : TreeN, ∀ j, m ≤ₚ j → ∀ (i : Child (r248Arity o)) (w : List Bool),
        N (D (Alternate.execute p i x w) (Alternate.execute p i (C (L j) x) w)) ≤ ofQ (δ k) := by
    obtain ⟨m,hm⟩ := exhaust p x k
    refine ⟨m,?_⟩
    intro j hj i w
    rw [← Alternate.run_diff]
    have h := norm_iso p (fun y => Alternate.execute p i y w) (WordTransport.word_pair p i w)
        (D x (C (L j) x))
    rw [h]
    exact hm j hj

end CNNA.UniformFoil
