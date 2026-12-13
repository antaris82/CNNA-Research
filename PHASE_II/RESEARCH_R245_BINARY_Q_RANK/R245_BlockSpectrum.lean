import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R228_P55_CLASSIFICATION.R228_P55Classification
import RESEARCH_R244_BINARY_Q.R244_BinaryQ
import RESEARCH_R244_BINARY_Q.R244C_FamilyNull

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

theorem r245_common_branch_le (o : OmegaNode TreeN.zero) (b : TreeN) :
    OmegaHaarAnchorLE (r227BranchIndex o TreeN.zero) (r244Index o b) :=
  ⟨TreeN.zero_le _, OmegaSelectedWordReach.origin⟩

theorem r245_other_branch_disjoint (o : OmegaNode TreeN.zero) (b : TreeN) :
    ∀ e : OmegaOrientedEdge TreeN.zero,
      (∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero (r244Index o b).root
        (TreeN.succ (TreeN.succ (r244Index o b).b)) n)) ∨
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

theorem r245_block_one (o : OmegaNode TreeN.zero) (b : TreeN)
    (w : Word (Child (TreeN.succ TreeN.one))) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun j => A j.idx) = 𝟘) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b) 𝟙
      (r228Block o (omegaHaarWitnessBinaryIndex o) (appL w [Child.first (TreeN.zero_lt_succ TreeN.one)]) A) := by
  let c := Child.first (TreeN.zero_lt_succ TreeN.one)
  let V := r228Block o (omegaHaarWitnessBinaryIndex o) (appL w [c]) A
  have hb : omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.zero) V = V :=
    r228_binary_block_child_fixed o c w A hA
  have hd : omegaHaarCompletion_reminimize o (r244Index o b) V = V := by
    calc
      _ = omegaHaarCompletion_reminimize o (r244Index o b)
          (omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.zero) V) := by rw [hb]
      _ = omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.zero) V :=
        omegaHaarCompletion_reminimize_nested_up o _ _ (r245_common_branch_le o b) V
      _ = V := hb
  have ha : omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) V = V := r228_block_fixed o _ _ A
  change OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b) _ V
  refine ⟨ha,?_⟩
  unfold omegaHaarAngle
  rw [ha,hd,ha,omegaHaarCompletion_scale_one]

theorem r245_block_zero (o : OmegaNode TreeN.zero) (b : TreeN)
    (w : Word (Child (TreeN.succ TreeN.one))) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun j => A j.idx) = 𝟘) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b) 𝟘
      (r228Block o (omegaHaarWitnessBinaryIndex o) (appL w [Child.second (TreeN.lt_succ_self TreeN.one)]) A) := by
  let c := Child.second (TreeN.lt_succ_self TreeN.one)
  let V := r228Block o (omegaHaarWitnessBinaryIndex o) (appL w [c]) A
  have hb : omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.one) V = V :=
    r228_binary_block_child_fixed o c w A hA
  have hd := omegaHaarCompletion_reminimize_disjoint_zero o (r244Index o b)
    (r227BranchIndex o TreeN.one) V (r245_other_branch_disjoint o b)
  rw [hb] at hd
  have ha : omegaHaarCompletion_reminimize o (omegaHaarWitnessBinaryIndex o) V = V := r228_block_fixed o _ _ A
  change OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b) _ V
  refine ⟨ha,?_⟩
  unfold omegaHaarAngle
  rw [ha,hd,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zero]

theorem r245_root_angle (o : OmegaNode TreeN.zero) (b : TreeN) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b)
      (TreeR.ofQ (r244Lambda b)) (r228Block o (omegaHaarWitnessBinaryIndex o) [] A) := by
  refine ⟨r228_block_fixed o _ _ A,?_⟩
  rw [r228_binary_root_scale o A hA, r227_angle_scale, (r244C_angleMode o b).2,
    omegaHaarCompletion_scale_mul, omegaHaarCompletion_scale_mul,
    mul_comm (TreeR.ofQ (A TreeN.zero)) (TreeR.ofQ (r244Lambda b))]

theorem r245_block_mode (o : OmegaNode TreeN.zero) (b : TreeN) (w : Word (Child (TreeN.succ TreeN.one)))
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    let V := r228Block o (omegaHaarWitnessBinaryIndex o) w A
    let a := omegaHaarWitnessBinaryIndex o
    let d := r244Index o b
    OmegaHaarAngleMode o a d 𝟘 V ∨ OmegaHaarAngleMode o a d (TreeR.ofQ (r244Lambda b)) V ∨
      OmegaHaarAngleMode o a d 𝟙 V := by
  dsimp only
  cases r228_word_empty_or_suffix w with
  | inl hw =>
    rw [hw]
    exact Or.inr (Or.inl (r245_root_angle o b A hA))
  | inr hw =>
    obtain ⟨v,c,hc⟩ := hw
    rw [hc]
    cases Child.two_cases c with
    | inl h =>
      rw [h]
      exact Or.inr (Or.inr (r245_block_one o b v A hA))
    | inr h =>
      rw [h]
      exact Or.inl (r245_block_zero o b v A hA)

theorem r245_block_poly (o : OmegaNode TreeN.zero) (b : TreeN) (w : Word (Child (TreeN.succ TreeN.one)))
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (TreeR.ofQ (r244Lambda b))
      (r228Block o (omegaHaarWitnessBinaryIndex o) w A) = omegaHaarCompletion_zero o := by
  have h := r245_block_mode o b w A hA
  dsimp only at h
  cases h with
  | inl hz => exact r228_anglePoly_onZeroMode o _ _ _ _ hz
  | inr h' =>
    cases h' with
    | inl hl => exact r228_anglePoly_onLMode o _ _ _ _ hl
    | inr ho => exact r228_anglePoly_onOneMode o _ _ _ _ ho

theorem r245_blockSum_poly (o : OmegaNode TreeN.zero) (b : TreeN)
    (A : Word (Child (TreeN.succ TreeN.one)) → TreeN → QStar)
    (L : List (Word (Child (TreeN.succ TreeN.one))))
    (hA : ∀ u, InL u L → FinSum.sumC (TreeN.succ TreeN.one) (fun c => A u c.idx) = 𝟘) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (TreeR.ofQ (r244Lambda b))
      (r228Finite o (omegaHaarWitnessBinaryIndex o) (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)
        (r228_blockSum_balanced TreeN.zero A L)) = omegaHaarCompletion_zero o := by
  induction L with
  | nil =>
    refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r244Index o b)
      (TreeR.ofQ (r244Lambda b))) (r228_finite_zero o (omegaHaarWitnessBinaryIndex o))).trans ?_
    exact r228_anglePoly_zero o _ _ _
  | cons u L ih =>
    let a := omegaHaarWitnessBinaryIndex o
    let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
    refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r244Index o b)
      (TreeR.ofQ (r244Lambda b))) (r228_finite_add o a (r228BlockPot TreeN.zero u (A u)) g
        (omegaHaarWordPot_balanced _) (r228_blockSum_balanced TreeN.zero A L))).trans ?_
    rw [r228_anglePoly_add]
    change omegaHaarCompletion_add o
      (r228AnglePoly o _ _ _ (r228Block o a u (A u)))
      (r228AnglePoly o _ _ _ (r228Finite o a g (r228_blockSum_balanced TreeN.zero A L))) = _
    rw [r245_block_poly o b u (A u) (hA u (Or.inl rfl)), omegaHaarCompletion_zero_add]
    exact ih (fun v hv => hA v (Or.inr hv))

theorem r245_finite_poly (o : OmegaNode TreeN.zero) (b : TreeN) (f : FinPot (TreeN.succ TreeN.one)) (hf : OmegaHaarFiniteBalanced f) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (TreeR.ofQ (r244Lambda b))
      (r228Finite o (omegaHaarWitnessBinaryIndex o) f hf) = omegaHaarCompletion_zero o := by
  let a := omegaHaarWitnessBinaryIndex o
  let A := omegaHaarCodeAmplitude TreeN.zero f
  let L := omegaHaarCoefficientList _ f
  let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
  let c := r228ConstantPot TreeN.zero (f.fn [])
  have hc : OmegaHaarFiniteBalanced c := omegaHaarWordPot_balanced _
  have hg : OmegaHaarFiniteBalanced g := r228_blockSum_balanced TreeN.zero A L
  have he : FinPot.Eqv (c.add g) f := omegaBalancedPot_block_decomposition TreeN.zero f (natCast_pos (TreeN.zero_lt_succ _)) hf
  refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r244Index o b)
    (TreeR.ofQ (r244Lambda b)))
      (r228_finite_congr o a (c.add g) f (omegaHaarFiniteBalanced_add _ _ hc hg) hf he).symm).trans ?_
  refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r244Index o b)
    (TreeR.ofQ (r244Lambda b))) (r228_finite_add o a c g hc hg)).trans ?_
  refine (r228_anglePoly_add o _ _ _ _ _).trans ?_
  have hzero : r228Finite o a c hc = omegaHaarCompletion_zero o := r228_constant_zero o a (f.fn [])
  have h1 : r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r244Index o b)
      (TreeR.ofQ (r244Lambda b)) (r228Finite o a c hc) = omegaHaarCompletion_zero o :=
    (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r244Index o b)
      (TreeR.ofQ (r244Lambda b))) hzero).trans (r228_anglePoly_zero o _ _ _)
  have h2 := r245_blockSum_poly o b A L (fun u _ => omegaHaarCodeAmplitude_balanced TreeN.zero f hf u)
  rw [h1, omegaHaarCompletion_zero_add]
  exact h2

theorem r245_annihilating_polynomial (o : OmegaNode TreeN.zero) (b : TreeN) (U : OmegaHaarNamedEnergyCompletion o) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (r244Index o b) (TreeR.ofQ (r244Lambda b)) U =
      omegaHaarCompletion_zero o :=
  r228_anglePoly_of_finite o (omegaHaarWitnessBinaryIndex o) (r244Index o b)
    (TreeR.ofQ (r244Lambda b)) (r245_finite_poly o b) U


theorem r245_common_branch_fixed (o : OmegaNode TreeN.zero) (b : TreeN) :
    omegaHaarCompletion_reminimize o (r244Index o b) (r227BranchVector o TreeN.zero) =
      r227BranchVector o TreeN.zero := by
  calc
    _ = omegaHaarCompletion_reminimize o (r244Index o b)
          (omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.zero) (r227BranchVector o TreeN.zero)) := by
      rw [r227_branch_fixed o TreeN.zero]
    _ = omegaHaarCompletion_reminimize o (r227BranchIndex o TreeN.zero) (r227BranchVector o TreeN.zero) :=
      omegaHaarCompletion_reminimize_nested_up o _ _ (r245_common_branch_le o b) _
    _ = _ := r227_branch_fixed o TreeN.zero

theorem r245_other_branch_zero (o : OmegaNode TreeN.zero) (b : TreeN) :
    omegaHaarCompletion_reminimize o (r244Index o b) (r227BranchVector o TreeN.one) =
      omegaHaarCompletion_zero o := by
  have h := omegaHaarCompletion_reminimize_disjoint_zero o (r244Index o b)
    (r227BranchIndex o TreeN.one) (r227BranchVector o TreeN.one) (r245_other_branch_disjoint o b)
  rw [r227_branch_fixed o TreeN.one] at h
  exact h

theorem r245_endpoint_one (o : OmegaNode TreeN.zero) (b : TreeN) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b)
      𝟙 (r227BranchVector o TreeN.zero) ∧ r227BranchVector o TreeN.zero ≠ omegaHaarCompletion_zero o := by
  have ha := r227_branch_binary_fixed o TreeN.zero (TreeN.zero_lt_succ (TreeN.succ TreeN.zero))
  refine ⟨⟨ha, ?_⟩, r227_branch_nonzero o TreeN.zero⟩
  unfold omegaHaarAngle
  rw [ha, r245_common_branch_fixed, ha, omegaHaarCompletion_scale_one]

theorem r245_endpoint_zero (o : OmegaNode TreeN.zero) (b : TreeN) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r244Index o b)
      𝟘 (r227BranchVector o TreeN.one) ∧ r227BranchVector o TreeN.one ≠ omegaHaarCompletion_zero o := by
  have ha := r227_branch_binary_fixed o TreeN.one (TreeN.lt_succ_self TreeN.one)
  refine ⟨⟨ha, ?_⟩, r227_branch_nonzero o TreeN.one⟩
  unfold omegaHaarAngle
  rw [ha, r245_other_branch_zero, omegaHaarCompletion_reminimize_zero, omegaHaarCompletion_scale_zero]

end LocalStar.Rootless
