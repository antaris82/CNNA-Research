import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockDensity
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/ba5a86def4f54914a5204c035254922b/SameArityTail.lean, body verbatim; integrated as native module Phase3_0212.CR19b74SameArityTail.

open CSR CRing TreeR ListOps
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero

theorem cl104_same_arity_tail_kills_other_blocks (v : N) (b : TreeN) (π w : R248Word b)
        (A : TreeN → QStar) (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘)
        (h : ¬ ∃ u : R248Word b, w = appL u π) :
        P v (r249Deep v b b π) (r249Block v b w A) = Z v := by
    rcases r249_trichotomy v b π w with he | ⟨s,c,he⟩ | he
    · exact (h he).elim
    · rw [he]
      have hangle := r249C_ancestor_action_diag v b s c w A hA
      have hsub : OmegaHaarAnchorLE (r249Deep v b b (appL (appL s [c]) w)) (r249Base v b) :=
          ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr ⟨_,rfl⟩⟩
      unfold omegaHaarAngle at hangle
      rw [r249C_block_fixed, omegaHaarCompletion_reminimize_nested_up v _ _ hsub] at hangle
      exact hangle
    · exact r249_block_disjoint_zero v b b π w A hA he

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cl104_same_arity_tail_kills_other_blocks
