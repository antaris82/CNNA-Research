import Rootless_Global.G561HaarBinaryTernaryWitness

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def omegaHaarTernaryCommutatorWitness (o : OmegaNode TreeN.zero) : OmegaHaarNamedEnergyCompletion o :=
  omegaHaarCompletion_includeUnion o (omegaHaarGlobalUnion_include (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessTernaryStage o))

theorem omegaHaarWitnessTernary_atParent (o : OmegaNode TreeN.zero) : omegaHaarWitnessTernaryPotential o o = 𝟘 := by
  rw [omegaHaarWitnessTernary_formula]
  dsimp only
  rw [omegaShiftedHaarMode_exterior _ _ _ _ (omega_not_inCone_child_parent TreeN.zero o TreeN.zero),TreeR.ofQ_zero]

theorem omegaHaarTernaryCommutatorWitness_potential (o : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarTernaryCommutatorWitness o)).potential = omegaHaarWitnessTernaryPotential o := by
  unfold omegaHaarTernaryCommutatorWitness
  rw [omegaHaarCompletion_includeUnion_pinned]
  funext v
  change omegaHaarWitnessTernaryPotential o v + -omegaHaarWitnessTernaryPotential o o = _
  rw [omegaHaarWitnessTernary_atParent,neg_zero,add_zero]

theorem omegaHaarTernaryCommutatorWitness_fixed (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessTernaryIndex o) (omegaHaarTernaryCommutatorWitness o) =
      omegaHaarTernaryCommutatorWitness o :=
  omegaHaarCompletion_reminimize_fixesStage o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessTernaryStage o)

theorem omegaHaarTernaryCommutatorWitness_binaryStage (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_sectorStage o (omegaHaarWitnessBinaryIndex o) (omegaHaarTernaryCommutatorWitness o) =
      omegaHaarWitnessBinaryStage o := by
  let a := omegaHaarWitnessBinaryIndex o
  let U := omegaHaarWitnessTernaryPotential o
  let W := omegaHaarWitnessBinaryPotential o
  have hU := omegaHaarCompletion_sectorStage_trace o a (omegaHaarTernaryCommutatorWitness o)
  have he : (omegaPinnedRealRebase (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarTernaryCommutatorWitness o)) a.root).potential = U := by
    funext v
    change (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarTernaryCommutatorWitness o)).potential v +
      -(omegaHaarNamedEnergyCompletion_pinned o (omegaHaarTernaryCommutatorWitness o)).potential o = U v
    rw [omegaHaarTernaryCommutatorWitness_potential,omegaHaarWitnessTernary_atParent,neg_zero,add_zero]
  rw [he] at hU
  have hW : OmegaHaarStageTrace a.root a.b W (omegaHaarWitnessBinaryStage o) :=
    omegaHaarStageTrace_self o TreeN.zero (omegaHaarWitnessBinaryStage o)
  unfold OmegaHaarStageTrace at hW
  have htrace := omegaRealCylinderTrace_of_nullDifference (natCast_pos (TreeN.zero_lt_succ TreeN.one)) o W U _ hW
    (omegaHaarWitnessTernary_binaryNull o)
  exact omegaHaarStageTrace_unique a U _ _ hU htrace

theorem omegaHaarWitnessIncoming_omitted (o : OmegaNode TreeN.zero) (n : TreeN) :
    ¬ InL (o,TreeN.zero) (omegaSectorEdgeCut TreeN.zero (omegaHaarWitnessTernaryIndex o).root
      (TreeN.succ (TreeN.succ (omegaHaarWitnessTernaryIndex o).b)) n) := by
  intro he
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero (omegaHaarWitnessTernaryIndex o).root _ n _ he
  apply omega_not_inCone_child_parent TreeN.zero o TreeN.zero
  exact ⟨ArityEmbedding.wordOmega w,(congrArg Prod.fst hw).symm⟩

theorem omegaHaarWitnessBinary_drop (o : OmegaNode TreeN.zero) :
    omegaRealEdgeDrop (omegaHaarWitnessBinaryPotential o) (o,TreeN.zero) =
      TreeR.ofQ (-(𝟙 + -omegaNoteDecay TreeN.one TreeN.one)) := by
  let c0 : Child (TreeN.succ TreeN.one) := Child.first (TreeN.zero_lt_succ _)
  have hr : omegaHaarWitnessBinaryPotential o o = TreeR.ofQ (𝟙 : QStar) := by
    rw [omegaHaarWitnessBinary_formula]
    dsimp only
    rw [omegaShiftedHaarMode_root,zero_add]
  have hc := omegaHaarWitnessBinary_suffix o [] c0
  change omegaHaarWitnessBinaryPotential o (omegaStep TreeN.zero o TreeN.zero) =
    TreeR.ofQ (omegaNoteSectorProfile TreeN.one TreeN.one (omegaHaarWitnessBinaryAmplitude c0) + 𝟙) at hc
  have ha : omegaHaarWitnessBinaryAmplitude c0 = 𝟙 := by unfold omegaHaarWitnessBinaryAmplitude; exact ite_eq_left rfl
  rw [ha] at hc
  change omegaHaarWitnessBinaryPotential o o + -omegaHaarWitnessBinaryPotential o (omegaStep TreeN.zero o TreeN.zero) = _
  rw [hr,hc,← TreeR.ofQ_neg,← TreeR.ofQ_add]
  apply congrArg TreeR.ofQ
  unfold omegaNoteSectorProfile
  rw [one_mul,neg_add,← add_assoc,add_right_comm (𝟙 : QStar) (-(𝟙 + -omegaNoteDecay TreeN.one TreeN.one)) (-𝟙),add_neg_cancel,zero_add]

theorem omegaHaarWitnessBinary_drop_nonzero (o : OmegaNode TreeN.zero) :
    omegaRealEdgeDrop (omegaHaarWitnessBinaryPotential o) (o,TreeN.zero) ≠ 𝟘 := by
  rw [omegaHaarWitnessBinary_drop]
  intro h
  have hq := TreeR.ofQ_injective (h.trans (TreeR.ofQ_zero (K := QStar)).symm)
  have hz := congrArg (fun t : QStar => -t) hq
  rw [neg_neg,neg_zero] at hz
  have he := (LocalStar.sub_eq_zero_iff (𝟙 : QStar) (omegaNoteDecay TreeN.one TreeN.one)).mp hz
  have hb := TOField.lt_of_le_of_lt (omegaNoteBranching_decay_le_eps TreeN.zero TreeN.one) (eps_succ_lt (K := QStar) TreeN.zero)
  rw [eps_zero] at hb
  change omegaNoteDecay TreeN.one TreeN.one < 𝟙 at hb
  rw [← he] at hb
  exact TOField.lt_irrefl _ hb

theorem omegaHaarTernaryCommutatorWitness_binaryDrop (o : OmegaNode TreeN.zero) :
    omegaRealEdgeDrop (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarCompletion_reminimize o
      (omegaHaarWitnessBinaryIndex o) (omegaHaarTernaryCommutatorWitness o))).potential (o,TreeN.zero) ≠ 𝟘 := by
  rw [omegaHaarCompletion_reminimize_pinned,omegaHaarGlobalUnion_pinned_edge,omegaHaarTernaryCommutatorWitness_binaryStage]
  exact omegaHaarWitnessBinary_drop_nonzero o

theorem omegaHaarCompletion_binaryTernary_commutator_nonzero (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_commutator o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o)
      (omegaHaarTernaryCommutatorWitness o) ≠ omegaHaarCompletion_zero o :=
  omegaHaarCompletion_commutator_nonzero_of_edge o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o)
    (omegaHaarTernaryCommutatorWitness o) (o,TreeN.zero) (omegaHaarTernaryCommutatorWitness_fixed o)
    (omegaHaarWitnessIncoming_omitted o) (omegaHaarTernaryCommutatorWitness_binaryDrop o)

theorem omegaHaarCompletion_has_noncommuting_sectors (o : OmegaNode TreeN.zero) :
    ∃ a d : OmegaHaarAnchorIndex, ∃ A : OmegaHaarNamedEnergyCompletion o,
      omegaHaarCompletion_commutator o a d A ≠ omegaHaarCompletion_zero o :=
  ⟨omegaHaarWitnessTernaryIndex o,omegaHaarWitnessBinaryIndex o,omegaHaarTernaryCommutatorWitness o,
    omegaHaarCompletion_binaryTernary_commutator_nonzero o⟩

end Rootless
end LocalStar
