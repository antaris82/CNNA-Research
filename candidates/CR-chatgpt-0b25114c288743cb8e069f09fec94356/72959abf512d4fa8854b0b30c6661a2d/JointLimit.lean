import DoubledFoil

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27

namespace CNNA.FoilObserver

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
variable (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (n : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "N" => r85D_energyNorm p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "Q" => omegaHaarCompletion_residual p
local notation "u" => r249Eta p b [c]
local notation "v" => ffFoilAdjacentJ p b c (r249Eta p b [c])
local notation "C" => ffFoilAdjacentChart p b c
local notation "q" => r240Powers (ffFoilAdjacentCoord b) n
local notation "a" => r249Base p b
local notation "d" => r249Deep p b (TreeN.succ b) [c]
local notation "run" => omegaHaarCompletion_responseIterate p a d n
local notation "abs" => SComplex.absR
set_option maxHeartbeats 90000
set_option maxRecDepth 4096

local notation "t" => omegaRealTwo
local notation "r" => ffFoilAdjacentCoord b
local notation "m" => TreeN.succ TreeN.one
local notation "h" => chord p b c m
local notation "l" => ofQ (ffGapAdjacent b)
local notation "δ" => (eps : TreeN → QStar)
local notation "f" => (t*t)

open CNNA.UniformFoil CNNA.PreferenceMargin ListOps
local notation "Edge" => OmegaOrientedEdge o
local notation "C₀" => r164EdgeProjection p
local notation "step" => Alternate.execute p

theorem positive_chord : 𝟘 < h := by
    have e : h*h = f*(f*((𝟙 + -l)*l)) := by
        have g := double_exact p b c
        have z := congrArg (fun y => y + -((f*l)*(f*l))) g
        rw [add_assoc,add_neg_cancel,add_zero] at z
        rw [z]
        let X := PE.var o
        let Y := PE.var (s o)
        exact fast_sound (lookup [f,l])
            (show fastCheck (X*(X*Y)+ -((X*Y)*(X*Y)))
                (X*(X*((PE.one+ -Y)*Y))) = true from by decide +kernel)
    have g : 𝟘 < (𝟙 + -l)*l := by
        rw [← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_mul,← ofQ_zero]
        exact ofQ_lt_ofQ (ff_foil_adjacent_defect_pos b c)
    have ht := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    rw [zero_add] at ht
    have hs : (𝟘 : F) < t := TreeR.lt_trans TreeR.zero_lt_one ht
    have hp := TreeR.mul_pos hs hs
    have hv : 𝟘 < h*h := by rw [e]; exact TreeR.mul_pos hp (TreeR.mul_pos hp g)
    have ha : TreeR.RApart h 𝟘 := TreeR.apart_of_apart_mul_left (y := h) (Or.inr hv)
    exact ha.resolve_left (TreeR.not_lt_of_le (r85D_energyNorm_nonneg p _))

theorem diagonal (i : Child (r248Arity o)) (x : H) (w : List Bool)
    (hw : valid p i x 𝟘 w) (k : TreeN) :
    ∃ (core : List Edge) (j : TreeN), (∃ t₀, ∀ e, TreeN.PathLE t₀ e →
        covers core (omegaEdgeExhaustion e)) ∧
        ∀ cut : List Edge, NodupL cut → covers core cut →
        valid p i (C₀ cut x) 𝟘 w ∧
        (∀ word, valid p i (C₀ cut x) 𝟘 word → word.length = w.length → word = w) ∧
        ∀ (b : TreeN) (c : Child (r248Arity b)), TreeN.PathLE j b →
            𝟘 < chord p b c m ∧
            abs (increment p b c m (step i (C₀ cut x) w) +
                -(chord p b c m * B (ffFoilAdjacentJ p b c (r249Eta p b [c])) (step i x w)))
                ≤ chord p b c m * ofQ (δ k) := by
    obtain ⟨core,ht,he⟩ := joint p i x w hw (s k)
    have hg : (𝟘 : F) < ofQ (δ (s k)) := by
        rw [← ofQ_zero]
        exact TreeR.ofQ_lt_ofQ (eps_pos _)
    obtain ⟨r₀,hr⟩ := small_product _ _ (r85D_energyNorm_nonneg p (step i x w)) hg
    refine ⟨core,twoPow (s (s r₀)),ht,?_⟩
    intro cut hcut hc
    obtain ⟨hu,hv,hd⟩ := he cut hcut hc
    refine ⟨hu,hv,?_⟩
    intro j e hj
    let width := chord p j e m
    let full := increment p j e m (step i x w)
    let obs := increment p j e m (step i (C₀ cut x) w)
    let target := width * B (ffFoilAdjacentJ p j e (r249Eta p j [e])) (step i x w)
    have h₁ : abs (obs + -full) ≤ width * ofQ (δ (s k)) := by
        have g := hd j e m
        have eq : obs + -full = -(full + -obs) := by rw [neg_add,neg_neg,add_comm]
        rw [eq,SComplex.absR_neg]
        exact g
    have h₂ : abs (full + -target) ≤ width * ofQ (δ (s k)) := by
        have g := tangent_error p j e m (step i x w) (double_orientation j)
        rw [mul_assoc (chord p j e m) (chord p j e m)] at g
        apply TreeR.le_trans g
        apply TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p _)
        rw [mul_comm]
        exact TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p _)
            (double_small p j e r₀ hj)) (TreeR.le_of_lt hr)
    have h₃ := TreeR.le_trans (SComplex.absR_add_le _ _) (TreeR.add_le_add h₁ h₂)
    rw [add_assoc,← add_assoc (-full),neg_add_cancel,zero_add,← left_distrib,← ofQ_add,
        eps_succ_add] at h₃
    exact ⟨positive_chord p j e,h₃⟩

end CNNA.FoilObserver
