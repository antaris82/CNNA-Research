import Rootless_Global.G729OmegaWordPlacement
import Rootless_Global.G726HaarComplexSupport
import Rootless_Global.G568HaarResponseCovariance
import Rootless_Global.G0tPrimitiveEdgeCut
import Rootless_Global.G266PrimitiveSectorLevels

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r188TipAnchor (c : TreeN) (a : OmegaHaarAnchorIndex) : OmegaHaarAnchorIndex :=
  ⟨omegaStep TreeN.zero a.root c,a.b⟩

theorem r188SectorEdge_parent_cone (a : OmegaHaarAnchorIndex) (n : TreeN) (e : OmegaOrientedEdge TreeN.zero)
    (h : InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) :
    OmegaInCone TreeN.zero a.root e.1 := by
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero a.root _ n e h
  exact ⟨ArityEmbedding.wordOmega w, (congrArg Prod.fst hw).symm⟩

theorem r188SeparatedCones_disjoint (a d : OmegaHaarAnchorIndex)
    (h : ∀ x, ¬ (OmegaInCone TreeN.zero a.root x ∧ OmegaInCone TreeN.zero d.root x)) :
    r185AnchorDisjoint a d := by
  intro e
  letI : Decidable (OmegaInCone TreeN.zero a.root e.1) := omegaConeDecidable a.root e.1
  by_cases ha : OmegaInCone TreeN.zero a.root e.1
  · exact Or.inr (fun n hn => h e.1 ⟨ha,r188SectorEdge_parent_cone d n e hn⟩)
  · exact Or.inl (fun n hn => ha (r188SectorEdge_parent_cone a n e hn))

theorem r188TipWitness_disjoint (o : OmegaNode TreeN.zero) (c : TreeN) (hc : c ≠ TreeN.zero) :
    r185AnchorDisjoint (r188TipAnchor c (omegaHaarWitnessBinaryIndex o))
      (r188TipAnchor c (omegaHaarWitnessTernaryIndex o)) := by
  apply r188SeparatedCones_disjoint
  exact r188TipStep_child_separation TreeN.zero o c TreeN.zero hc

theorem r188TipWitness_commutator_zero (p o : OmegaNode TreeN.zero) (c : TreeN) (hc : c ≠ TreeN.zero)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_commutator p (r188TipAnchor c (omegaHaarWitnessTernaryIndex o))
      (r188TipAnchor c (omegaHaarWitnessBinaryIndex o)) U = omegaHaarCompletion_zero p :=
  omegaHaarCompletion_commutator_disjoint_zero p _ _ U
    (r185AnchorDisjoint_symm _ _ (r188TipWitness_disjoint o c hc))

theorem r188TipWitness_history_order_lost (p o : OmegaNode TreeN.zero) (c : TreeN) (hc : c ≠ TreeN.zero)
    (U : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseStep p (r188TipAnchor c (omegaHaarWitnessTernaryIndex o)) (r188TipAnchor c (omegaHaarWitnessBinaryIndex o)) U =
      omegaHaarCompletion_responseStep p (r188TipAnchor c (omegaHaarWitnessBinaryIndex o)) (r188TipAnchor c (omegaHaarWitnessTernaryIndex o)) U :=
  (omegaHaarCompletion_responseStep_reverse_eq_iff p _ _ U).mpr (r188TipWitness_commutator_zero p o c hc U)

theorem r188Scale_nonzero (p : OmegaNode TreeN.zero) (r : TreeR QStar) (hr : r ≠ 𝟘)
    (U : OmegaHaarNamedEnergyCompletion p) (hU : U ≠ omegaHaarCompletion_zero p) :
    omegaHaarCompletion_scale p r U ≠ omegaHaarCompletion_zero p := by
  intro h
  have he := congrArg (omegaHaarCompletion_pair p U) h
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right] at he
  exact hU ((omegaHaarCompletion_pair_definite p U).mp (TreeR.eq_zero_of_mul_eq_zero_of_ne hr he))

theorem r188TipComplex_no_intertwiner (o p : OmegaNode TreeN.zero) (c : TreeN) (hc : c ≠ TreeN.zero)
    (r s : TreeR QStar) (hr : r ≠ 𝟘)
    (T : OmegaHaarNamedEnergyCompletion o → OmegaHaarNamedEnergyCompletion p)
    (hT : Function.Injective T) (hz : T (omegaHaarCompletion_zero o) = omegaHaarCompletion_zero p) :
    ¬ (∀ U, T (omegaHaarSpectralComplex o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) r U) =
      omegaHaarSpectralComplex p (r188TipAnchor c (omegaHaarWitnessTernaryIndex o))
        (r188TipAnchor c (omegaHaarWitnessBinaryIndex o)) s (T U)) := by
  intro h
  have he := h (omegaHaarTernaryCommutatorWitness o)
  unfold omegaHaarSpectralComplex at he
  rw [r188TipWitness_commutator_zero p o c hc,omegaHaarCompletion_scale_zeroVector,← hz] at he
  exact r188Scale_nonzero o r hr _ (omegaHaarCompletion_binaryTernary_commutator_nonzero o) (hT he)

theorem r188TipWitness_original_history_distinct (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_responseStep o (omegaHaarWitnessTernaryIndex o) (omegaHaarWitnessBinaryIndex o) (omegaHaarTernaryCommutatorWitness o) ≠
      omegaHaarCompletion_responseStep o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) (omegaHaarTernaryCommutatorWitness o) := by
  intro h
  exact omegaHaarCompletion_binaryTernary_commutator_nonzero o
    ((omegaHaarCompletion_responseStep_reverse_eq_iff o _ _ _).mp h)

end Rootless
end LocalStar
