import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R228_P55_CLASSIFICATION.R228_P55Classification
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

theorem r249_zero_of_block_orth (o : OmegaNode TreeN.zero) (b : TreeN) (R : OmegaHaarNamedEnergyCompletion o)
    (hR : omegaHaarCompletion_reminimize o (r249Base o b) R = R)
    (hb : ∀ (w : Word (Child (r248Arity b))) (A : TreeN → QStar),
      FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘 →
      omegaHaarCompletion_pair o R (r228Block o (r249Base o b) w A) = 𝟘) :
    R = omegaHaarCompletion_zero o := by
  have hsum : ∀ (A : Word (Child (r248Arity b)) → TreeN → QStar)
      (L : List (Word (Child (r248Arity b))))
      (hA : ∀ u, InL u L → FinSum.sumC (r248Arity b) (fun c => A u c.idx) = 𝟘),
      omegaHaarCompletion_pair o R
        (r228Finite o (r249Base o b) (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)
          (r228_blockSum_balanced b A L)) = 𝟘 := by
    intro A L
    induction L with
    | nil =>
      intro _
      refine (congrArg (omegaHaarCompletion_pair o R) (r228_finite_zero o (r249Base o b))).trans ?_
      exact omegaHaarCompletion_pair_zero_right o R
    | cons u L ih =>
      intro hA
      let a := r249Base o b
      let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
      refine (congrArg (omegaHaarCompletion_pair o R)
        (r228_finite_add o a (r228BlockPot b u (A u)) g
          (omegaHaarWordPot_balanced _) (r228_blockSum_balanced b A L))).trans ?_
      rw [omegaHaarCompletion_pair_add_right]
      change omegaHaarCompletion_pair o R (r228Block o a u (A u)) +
        omegaHaarCompletion_pair o R (r228Finite o a g (r228_blockSum_balanced b A L)) = 𝟘
      rw [hb u (A u) (hA u (Or.inl rfl)),zero_add]
      exact ih (fun v hv => hA v (Or.inr hv))
  apply r228_fixed_orthogonal_finite_zero o (r249Base o b) R hR
  intro f hf
  let a := r249Base o b
  let A := omegaHaarCodeAmplitude b f
  let L := omegaHaarCoefficientList _ f
  let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
  let c := r228ConstantPot b (f.fn [])
  have hc : OmegaHaarFiniteBalanced c := omegaHaarWordPot_balanced _
  have hg : OmegaHaarFiniteBalanced g := r228_blockSum_balanced b A L
  have he : FinPot.Eqv (c.add g) f := omegaBalancedPot_block_decomposition b f (natCast_pos (TreeN.zero_lt_succ _)) hf
  refine (congrArg (omegaHaarCompletion_pair o R)
    (r228_finite_congr o a (c.add g) f (omegaHaarFiniteBalanced_add _ _ hc hg) hf he).symm).trans ?_
  refine (congrArg (omegaHaarCompletion_pair o R) (r228_finite_add o a c g hc hg)).trans ?_
  rw [omegaHaarCompletion_pair_add_right]
  have hzero : r228Finite o a c hc = omegaHaarCompletion_zero o := r228_constant_zero o a (f.fn [])
  have hpair := (congrArg (omegaHaarCompletion_pair o R) hzero).trans (omegaHaarCompletion_pair_zero_right o R)
  rw [hpair,zero_add]
  exact hsum A L (fun u _ => omegaHaarCodeAmplitude_balanced b f hf u)

theorem r249_trichotomy (o : OmegaNode TreeN.zero) (b : TreeN) (π wb : R248Word b) :
    (∃ u : R248Word b, wb = appL u π) ∨
    (∃ s : R248Word b, ∃ c : Child (r248Arity b), π = appL (appL s [c]) wb) ∨
    (∀ v, OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) v →
      ¬ OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o wb) v) := by
  letI := omegaConeDecidable (omegaSelectedWordNode TreeN.zero o π) (omegaSelectedWordNode TreeN.zero o wb)
  by_cases h1 : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o π) (omegaSelectedWordNode TreeN.zero o wb)
  · exact Or.inl ((omegaSelectedCone_iff_suffix TreeN.zero o π wb).mp h1)
  · letI := omegaConeDecidable (omegaSelectedWordNode TreeN.zero o wb) (omegaSelectedWordNode TreeN.zero o π)
    by_cases h2 : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o wb) (omegaSelectedWordNode TreeN.zero o π)
    · obtain ⟨ρ,hρ⟩ := (omegaSelectedCone_iff_suffix TreeN.zero o wb π).mp h2
      cases r228_word_empty_or_suffix ρ with
      | inl h =>
        subst h
        exact (h1 ((omegaSelectedCone_iff_suffix TreeN.zero o π wb).mpr ⟨[],hρ.symm⟩)).elim
      | inr h =>
        obtain ⟨s,c,hs⟩ := h
        exact Or.inr (Or.inl ⟨s,c,by rw [hρ,hs]⟩)
    · refine Or.inr (Or.inr ?_)
      intro v hv hv'
      cases omegaSelectedCone_overlap_comparable TreeN.zero o π wb v hv hv' with
      | inl h => exact h2 ((omegaSelectedCone_iff_suffix TreeN.zero o wb π).mpr h)
      | inr h => exact h1 ((omegaSelectedCone_iff_suffix TreeN.zero o π wb).mpr h)
end LocalStar.Rootless
