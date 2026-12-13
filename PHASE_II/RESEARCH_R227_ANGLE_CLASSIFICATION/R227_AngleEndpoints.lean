import LocalStar.FiveNonSquare
import TreeAnalysis.FoundationsClosure
import Rootless_Global.G565HaarResponseIteration
import Rootless_Global.G637HaarRotationCoordinates
import ConsolidatedR96.P55Closed
import Rootless_Global.G568HaarResponseCovariance
import Rootless_Ends.H1cForwardSeparation
import Rootless_Global.G0tPrimitiveEdgeCut
import Rootless_Global.G569HaarAngleCompression
import LocalStar.PolyIdentity
import Rootless_Global.G590HaarConcreteNormalizerBridge
import Rootless_Global.G420IntrinsicShiftedHaarMode
import Rootless_Global.G573HaarAngleSpectralDefect
import Rootless_Global.G657HaarHolonomyLieOperatorConnection
import Rootless_Global.G615HaarPolarFrameTransport
import Rootless_Global.G572HaarSpectralCliffordPlane
import ConsolidatedRun2.B05DoubledResponseAction
import Rootless_Global.G604MarkedShellRationalRotor
import Rootless_Global.G564HaarReversibleResponseStep
import Rootless_Global.G0dPrimitiveTranslation
import Rootless_Global.G735GreenMedianReconstruction
import Rootless_Global.G440SelectedConeLaminarity
import Rootless_Global.G249ResponseClockVersusHeight
import Rootless_Global.G581HaarReflectionTwistedPair
import ConsolidatedR84.SqrtTotal
import Rootless_Global.G457HaarCommonCutDtN
import LocalStar.NormalFormCompatibility

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy

def r227BranchIndex (o : OmegaNode TreeN.zero) (k : TreeN) : OmegaHaarAnchorIndex :=
  ⟨omegaStep TreeN.zero o k, TreeN.zero⟩

def r227BranchVector (o : OmegaNode TreeN.zero) (k : TreeN) : OmegaHaarNamedEnergyCompletion o :=
  omegaHaarCompletion_rebase (omegaStep TreeN.zero o k) o
    (omegaHaarBinarySpectralVector (omegaStep TreeN.zero o k))

theorem r227_branch_le_binary (o : OmegaNode TreeN.zero) (k : TreeN)
    (hk : TreeN.PathLT k (TreeN.succ (TreeN.succ TreeN.zero))) :
    OmegaHaarAnchorLE (r227BranchIndex o k) (omegaHaarWitnessBinaryIndex o) := by
  refine ⟨TreeN.le_refl _, ?_⟩
  exact OmegaSelectedWordReach.next o OmegaSelectedWordReach.origin ⟨k,hk⟩

theorem r227_common_branch_le_ternary (o : OmegaNode TreeN.zero) :
    OmegaHaarAnchorLE (r227BranchIndex o TreeN.zero) (omegaHaarWitnessTernaryIndex o) :=
  ⟨TreeN.le_of_lt (TreeN.zero_lt_succ TreeN.zero), OmegaSelectedWordReach.origin⟩

theorem r227_branch_fixed (o : OmegaNode TreeN.zero) (k : TreeN) :
    omegaHaarCompletion_reminimize o (r227BranchIndex o k) (r227BranchVector o k) =
      r227BranchVector o k := by
  unfold r227BranchVector
  rw [← omegaHaarCompletion_reminimize_rebase]
  exact congrArg (omegaHaarCompletion_rebase (omegaStep TreeN.zero o k) o)
    (omegaHaarBinarySpectralVector_fixed (omegaStep TreeN.zero o k))

theorem r227_branch_nonzero (o : OmegaNode TreeN.zero) (k : TreeN) :
    r227BranchVector o k ≠ omegaHaarCompletion_zero o := by
  intro h
  let t := omegaStep TreeN.zero o k
  have hz : omegaHaarCompletion_rebase o t (omegaHaarCompletion_zero o) =
      omegaHaarCompletion_zero t := by
    rw [← omegaHaarCompletion_scale_zero o (omegaHaarCompletion_zero o),
      omegaHaarCompletion_rebase_scale, omegaHaarCompletion_scale_zero]
  have he := congrArg (omegaHaarCompletion_rebase o t) h
  change omegaHaarCompletion_rebase o t (omegaHaarCompletion_rebase t o
    (omegaHaarBinarySpectralVector t)) = omegaHaarCompletion_rebase o t (omegaHaarCompletion_zero o) at he
  rw [omegaHaarCompletion_rebase_comp, omegaHaarCompletion_rebase_id, hz] at he
  exact omegaHaarBinarySpectralVector_nonzero t he

theorem r227_branch_binary_fixed (o : OmegaNode TreeN.zero) (k : TreeN)
    (hk : TreeN.PathLT k (TreeN.succ (TreeN.succ TreeN.zero))) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) (r227BranchVector o k) =
      r227BranchVector o k := by
  calc
    _ = omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o)
          (omegaHaarCompletion_reminimize o (r227BranchIndex o k) (r227BranchVector o k)) := by
      rw [r227_branch_fixed o k]
    _ = omegaHaarCompletion_reminimize o (r227BranchIndex o k) (r227BranchVector o k) :=
      omegaHaarCompletion_reminimize_nested_up o _ _ (r227_branch_le_binary o k hk) _
    _ = _ := r227_branch_fixed o k

theorem r227_common_branch_ternary_fixed (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessTernaryIndex o) (r227BranchVector o TreeN.zero) =
      r227BranchVector o TreeN.zero := by
  calc
    _ = omegaHaarCompletion_reminimize o (omegaHaarWitnessTernaryIndex o)
          (omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.zero) (r227BranchVector o TreeN.zero)) := by
      rw [r227_branch_fixed o TreeN.zero]
    _ = omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.zero) (r227BranchVector o TreeN.zero) :=
      omegaHaarCompletion_reminimize_nested_up o _ _ (r227_common_branch_le_ternary o) _
    _ = _ := r227_branch_fixed o TreeN.zero

theorem r227_cut_parent_in_cone (root : OmegaNode TreeN.zero) (b n : TreeN)
    (e : OmegaOrientedEdge TreeN.zero) (h : InL e (omegaSectorEdgeCut TreeN.zero root b n)) :
    OmegaInCone TreeN.zero root e.1 := by
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero root b n e h
  exact ⟨ArityEmbedding.wordOmega w, (congrArg Prod.fst hw).symm⟩

theorem r227_other_branch_disjoint (o : OmegaNode TreeN.zero) :
    ∀ e : OmegaOrientedEdge TreeN.zero,
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero (omegaHaarWitnessTernaryIndex o).root
        (TreeN.succ (TreeN.succ (omegaHaarWitnessTernaryIndex o).b)) n)) ∨
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero (r227BranchIndex o TreeN.one).root
        (TreeN.succ (TreeN.succ (r227BranchIndex o TreeN.one).b)) n)) := by
  intro e
  letI := omegaConeDecidable (omegaStep TreeN.zero o TreeN.one) e.1
  by_cases he : OmegaInCone TreeN.zero (omegaStep TreeN.zero o TreeN.one) e.1
  · left
    intro n hn
    have hc : OmegaInCone TreeN.zero (omegaStep TreeN.zero o TreeN.zero) e.1 :=
      r227_cut_parent_in_cone _ _ _ e hn
    have hne : TreeN.zero ≠ TreeN.one := fun h => TreeN.succ_ne_zero TreeN.zero h.symm
    exact omega_distinct_child_cones TreeN.zero o TreeN.zero TreeN.one hne e.1 ⟨hc,he⟩
  · right
    intro n hn
    exact he (r227_cut_parent_in_cone _ _ _ e hn)

theorem r227_other_branch_ternary_zero (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_reminimize o (omegaHaarWitnessTernaryIndex o) (r227BranchVector o TreeN.one) =
      omegaHaarCompletion_zero o := by
  have h := omegaHaarCompletion_reminimize_disjoint_zero o (omegaHaarWitnessTernaryIndex o)
    (r227BranchIndex o TreeN.one) (r227BranchVector o TreeN.one) (r227_other_branch_disjoint o)
  rw [r227_branch_fixed o TreeN.one] at h
  exact h

theorem r227_angle_mode_one (o : OmegaNode TreeN.zero) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      𝟙 (r227BranchVector o TreeN.zero) ∧ r227BranchVector o TreeN.zero ≠ omegaHaarCompletion_zero o := by
  have ha := r227_branch_binary_fixed o TreeN.zero (TreeN.zero_lt_succ (TreeN.succ TreeN.zero))
  refine ⟨⟨ha, ?_⟩, r227_branch_nonzero o TreeN.zero⟩
  unfold omegaHaarAngle
  rw [ha, r227_common_branch_ternary_fixed, ha, omegaHaarCompletion_scale_one]

theorem r227_angle_mode_zero (o : OmegaNode TreeN.zero) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      𝟘 (r227BranchVector o TreeN.one) ∧ r227BranchVector o TreeN.one ≠ omegaHaarCompletion_zero o := by
  have ha := r227_branch_binary_fixed o TreeN.one (TreeN.lt_succ_self TreeN.one)
  refine ⟨⟨ha, ?_⟩, r227_branch_nonzero o TreeN.one⟩
  unfold omegaHaarAngle
  rw [ha, r227_other_branch_ternary_zero, omegaHaarCompletion_reminimize_zero, omegaHaarCompletion_scale_zero]

theorem r227_endpoint_one_commutator_zero (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_commutator o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      (r227BranchVector o TreeN.zero) = omegaHaarCompletion_zero o := by
  unfold omegaHaarCompletion_commutator
  rw [r227_common_branch_ternary_fixed, (r227_angle_mode_one o).1.1, r227_common_branch_ternary_fixed]
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

theorem r227_endpoint_zero_commutator_zero (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_commutator o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      (r227BranchVector o TreeN.one) = omegaHaarCompletion_zero o := by
  unfold omegaHaarCompletion_commutator
  rw [r227_other_branch_ternary_zero, omegaHaarCompletion_reminimize_zero,
    (r227_angle_mode_zero o).1.1, r227_other_branch_ternary_zero]
  exact (omegaHaarCompletion_difference_zero_iff o _ _).mpr rfl

theorem r227_endpoints_orthogonal (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_pair o (r227BranchVector o TreeN.zero) (r227BranchVector o TreeN.one) = 𝟘 := by
  calc
    _ = omegaHaarCompletion_pair o
      (omegaHaarCompletion_reminimize o (omegaHaarWitnessTernaryIndex o) (r227BranchVector o TreeN.zero))
      (r227BranchVector o TreeN.one) := by rw [r227_common_branch_ternary_fixed]
    _ = omegaHaarCompletion_pair o (r227BranchVector o TreeN.zero)
      (omegaHaarCompletion_reminimize o (omegaHaarWitnessTernaryIndex o) (r227BranchVector o TreeN.one)) :=
        omegaHaarCompletion_reminimize_selfAdjoint o _ _ _
    _ = _ := by rw [r227_other_branch_ternary_zero, omegaHaarCompletion_pair_zero_right]

theorem r227_angle_add (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarAngle p a d (omegaHaarCompletion_add p U V) =
      omegaHaarCompletion_add p (omegaHaarAngle p a d U) (omegaHaarAngle p a d V) := by
  unfold omegaHaarAngle
  simp only [omegaHaarCompletion_reminimize_add]

theorem r227_angle_scale (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) (r : TreeR QStar) :
    omegaHaarAngle p a d (omegaHaarCompletion_scale p r U) =
      omegaHaarCompletion_scale p r (omegaHaarAngle p a d U) := by
  unfold omegaHaarAngle
  simp only [omegaHaarCompletion_reminimize_scale]

theorem r227_angle_on_decomposition (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (U V W : OmegaHaarNamedEnergyCompletion p) (r l : TreeR QStar)
    (hU : OmegaHaarAngleMode p a d l U) (hV : OmegaHaarAngleMode p a d 𝟘 V)
    (hW : OmegaHaarAngleMode p a d 𝟙 W) :
    omegaHaarAngle p a d (omegaHaarCompletion_add p (omegaHaarCompletion_scale p r U)
      (omegaHaarCompletion_add p V W)) =
      omegaHaarCompletion_add p (omegaHaarCompletion_scale p r (omegaHaarCompletion_scale p l U)) W := by
  rw [r227_angle_add, r227_angle_scale, hU.2, r227_angle_add, hV.2, hW.2,
    omegaHaarCompletion_scale_zero, omegaHaarCompletion_scale_one, omegaHaarCompletion_zero_add]

end LocalStar.Rootless
