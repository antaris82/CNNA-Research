import ChordTransfer
import Phase3_0263.FixedCarrierWeakExtension
import Phase3_0263.FixedEdgeOffRow
import Phase3_0231.CL229OtherRoot

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId ListOps
open LocalStar.Rootless.OtherRoot Energy FTree Ground

namespace CNNA.TransverseTail

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "I" j => Child (r248Arity j)
local notation "δ" => (eps : TreeN → QStar)
local notation "Edge" => OmegaOrientedEdge o
local infix:50 " ≤ₚ " => TreeN.PathLE
variable (p : N)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "E" => omegaHaarCompletion_energy p
local notation "P" => omegaHaarCompletion_reminimize p
local notation "Z" => omegaHaarCompletion_zero p
local notation "U" => r163EdgeUnit p
local notation "Q" => r249Base
set_option maxHeartbeats 150000
set_option maxRecDepth 4096

def axis (b : TreeN) (c : I b) := ffFoilAdjacentJ p b c (r249Eta p b [c])

theorem unit (b : TreeN) (c : I b) : E (axis p b c) = 𝟙 := by
    exact (omegaHaarSpectralComplex_mode_energy p _ _ _ _ _
        (p3cy_adjacent_angle_mode p b c) (ff_foil_adjacent_normalizes b c)).trans
        (p3cy_adjacent_angle_unit p b c)

theorem lower (b : TreeN) (c : I b) : P (Q p b) (axis p b c) = Z :=
    omegaHaarSpectralComplex_mode_transverse p _ _ (ffFoilAdjacentNormalizer b) _ _ (p3cy_adjacent_angle_mode p b c)

theorem upper (b : TreeN) (c : I b) : P (Q p (s b)) (axis p b c) = axis p b c := by
    have hu := p3dot_same_root_arity p b (s b) (TreeN.le_succ b)
    have hd : OmegaHaarAnchorLE (r249Deep p b (s b) [c]) (Q p (s b)) :=
        p3gp_anchor_le p (s b) c.idx (TreeN.lt_of_lt_of_le c.lt (TreeN.le_succ _))
    rw [axis,ffFoilAdjacentJ,omegaHaarSpectralComplex,omegaHaarCompletion_commutator,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_difference,
        omegaHaarCompletion_reminimize_nested_up p _ _ hu,
        omegaHaarCompletion_reminimize_nested_up p _ _ hd]

theorem orthogonal (b j : TreeN) (c : I b) (g : I j) (h : s b ≤ₚ j) :
    B (axis p b c) (axis p j g) = 𝟘 := by
    have he := p3dot_same_root_arity p (s b) j h
    have hu : P (Q p j) (axis p b c) = axis p b c := by
        rw [← upper p b c,omegaHaarCompletion_reminimize_nested_up p _ _ he]
    rw [← hu,omegaHaarCompletion_reminimize_selfAdjoint,lower,omegaHaarCompletion_pair_zero_right]

theorem local_tail (a : N) (d k b : TreeN) (hd : d ≤ₚ b) (hb : twoPow (s k) ≤ₚ b) :
    r73HaarSqDist p (U (a,d)) (P (Q a b) (U (a,d))) ≤ ofQ (δ k) := by
    let j : I b := ⟨d,TreeN.lt_succ_of_le (TreeN.le_trans hd (TreeN.le_succ b))⟩
    have v := RootLayer.root_residual p a b j
    have eq (z : QStar) : 𝟙 + -((𝟙 + -z) * (𝟙 + -z)) = (z+z) + -(z*z) := by
        let X := PE.var o
        exact polyCheck_sound (lookup [z]) (show polyCheck
            (PE.one + -((PE.one+ -X)*(PE.one+ -X))) ((X+X)+ -(X*X)) = true from by decide +kernel)
    have g : inv (r249P b) ≤ δ (s k) :=
        TOField.inv_le_inv (natCast_twoPow_pos _) (natCast_le
            (TreeN.le_trans hb (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))))
    have he := TOField.add_le_add g g
    rw [eps_succ_add] at he
    have hp : (𝟘 : QStar) < r249P b := natCast_pos (TreeN.zero_lt_succ _)
    have hn := TOField.le_of_lt (TOField.inv_pos hp)
    have hg := TOField.neg_le_neg (TOField.mul_nonneg hn hn)
    rw [neg_zero] at hg
    have hl := TOField.add_le_add he hg
    rw [add_zero] at hl
    have hv : r73HaarSqDist p (U (a,d)) (P (Q a b) (U (a,d))) = _ := v
    rw [hv,← ofQ_one,← ofQ_neg,← ofQ_add,eq]
    exact ofQ_le_ofQ hl

theorem edge_limit (c : ∀ b : TreeN, I b) (e : Edge) :
    TreeR.ConvergesTo (fun b => B (axis p b (c b)) (U e)) (B Z (U e)) := by
    obtain ⟨a,d⟩ := e
    intro k
    rw [omegaHaarCompletion_pair_zero_left]
    let t := TreeN.maxN (ArityEmbedding.bound (labels a)) d
    refine ⟨TreeN.maxN t (twoPow (s (k+k))),?_⟩
    intro b hb
    let z := axis p b (c b)
    have hz : B z z = 𝟙 := (omegaHaarCompletion_pair_self p z).trans (unit p b (c b))
    letI : Decidable (OmegaInCone o p a) := omegaConeDecidable p a
    by_cases h : OmegaInCone o p a
    · have hsmall : ∀ i, InL i (labels a) → TreeN.PathLT i (r248Arity b) := by
        intro i hi
        exact TreeN.lt_of_lt_of_le (ArityEmbedding.lt_bound hi)
          (TreeN.le_trans (TreeN.le_of_maxN_le_left (TreeN.le_of_maxN_le_left hb))
            (TreeN.le_trans (TreeN.le_succ b) (TreeN.le_succ (s b))))
      have hr : OmegaSelectedWordReach o p (r248Arity b) a := by
        obtain ⟨w,hw⟩ := h
        rw [← hw]
        apply reach
        rw [hw]
        exact hsmall
      have hle : OmegaHaarAnchorLE (Q a b) (Q p b) := ⟨TreeN.le_refl _,hr⟩
      have hzero : B (P (Q a b) (U (a,d))) z = 𝟘 := by
        rw [← omegaHaarCompletion_reminimize_nested_up p _ _ hle,
            omegaHaarCompletion_reminimize_selfAdjoint,lower,omegaHaarCompletion_pair_zero_right]
      have he := FixedEdgeOffRow.read_bound p (U (a,d)) (P (Q a b) (U (a,d))) z hz k
          (local_tail p a d _ b (TreeN.le_of_maxN_le_right (TreeN.le_of_maxN_le_left hb))
            (TreeN.le_of_maxN_le_right hb))
      rw [hzero,omegaHaarCompletion_pair_comm] at he
      exact he
    · have hu : P (Q p (s b)) (U (a,d)) = Z := by
        apply p3dr_omitted_edge_unit
        exact fun n g => h (r227_cut_parent_in_cone _ _ n _ g)
      dsimp only
      rw [← upper p b (c b),omegaHaarCompletion_reminimize_selfAdjoint,hu,
          omegaHaarCompletion_pair_zero_right,zero_add]
      have g : (𝟘 : F) ≤ ofQ (δ k) := by rw [← ofQ_zero]; exact ofQ_le_ofQ (eps_nonneg k)
      exact ⟨g,g⟩

theorem weak_zero (c : ∀ b : TreeN, I b) (x : H) :
    TreeR.ConvergesTo (fun b => B (axis p b (c b)) x) 𝟘 := by
    rw [← omegaHaarCompletion_pair_zero_left p x]
    apply FixedCarrierWeakExtension.all_tests p _ _ o
    · intro b
      rw [unit]
      have g : natCast (K := QStar) (twoPow o) = 𝟙 := natCast_one
      rw [g,ofQ_one]
      exact TreeR.le_refl _
    · rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_left,← ofQ_zero]
      exact ofQ_le_ofQ (TOField.le_of_lt (natCast_twoPow_pos _))
    · exact edge_limit p c

end CNNA.TransverseTail
