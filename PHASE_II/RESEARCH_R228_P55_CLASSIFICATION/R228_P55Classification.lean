import ConsolidatedR96.P55Closed
import LocalStar.PolyIdentity
import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless

open Energy FTree Ground PolyId

theorem r228_binary_amplitude_scale (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    omegaFiniteSectorAmplitudeExtend TreeN.zero (fun c => A c.idx) =
      fun k => A TreeN.zero * omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude k := by
  change (𝟘 : QStar) + A TreeN.zero + A TreeN.one = 𝟘 at hA
  rw [zero_add] at hA
  have h1 := congrArg (fun z : QStar => -A TreeN.zero + z) hA
  simp only [← add_assoc,neg_add_cancel,zero_add,add_zero] at h1
  have htab (c : Child (TreeN.succ TreeN.one)) : A c.idx = A TreeN.zero * omegaHaarWitnessBinaryAmplitude c := by
    cases Child.two_cases c with
    | inl h =>
      rw [h]
      change A TreeN.zero = A TreeN.zero * (if TreeN.zero = TreeN.zero then 𝟙 else -𝟙)
      rw [ite_eq_left rfl,mul_one]
    | inr h =>
      rw [h]
      change A TreeN.one = A TreeN.zero * (if TreeN.one = TreeN.zero then 𝟙 else -𝟙)
      rw [ite_eq_right (show TreeN.one ≠ TreeN.zero from TreeN.succ_ne_zero TreeN.zero),mul_neg,mul_one]
      exact h1
  funext k
  by_cases hk : TreeN.PathLT k (TreeN.succ TreeN.one)
  · have hk' : TreeN.PathLT k (TreeN.succ (TreeN.succ TreeN.zero)) := hk
    unfold omegaFiniteSectorAmplitudeExtend
    rw [dite_eq_left hk', dite_eq_left hk']
    exact htab ⟨k,hk⟩
  · have hk' : ¬ TreeN.PathLT k (TreeN.succ (TreeN.succ TreeN.zero)) := hk
    unfold omegaFiniteSectorAmplitudeExtend
    rw [dite_eq_right hk', dite_eq_right hk', mul_zero]

theorem r228_shifted_scale (b : TreeN) (root v : OmegaNode TreeN.zero) (A : TreeN → QStar) (r : QStar) :
    omegaShiftedHaarMode b root (fun k => r * A k) v = r * omegaShiftedHaarMode b root A v := by
  letI : Decidable (OmegaInCone TreeN.zero root v) := omegaConeDecidable root v
  unfold omegaShiftedHaarMode
  by_cases h : OmegaInCone TreeN.zero root v
  · simp only [ite_eq_left h,omegaNoteSectorProfile,mul_assoc]
  · simp only [ite_eq_right h,mul_zero]

theorem r228_binary_witness_pinned (o : OmegaNode TreeN.zero) :
    (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarBinarySpectralVector o)).potential =
      fun v => TreeR.ofQ (omegaShiftedHaarMode TreeN.one o
        (omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude) v) := by
  rw [p55G_binaryVector_pinned, omegaHaarWitnessBinary_formula]
  funext v
  dsimp only
  rw [omegaShiftedHaarMode_root,zero_add,TreeR.ofQ_add,add_assoc,add_neg_cancel,add_zero]

theorem r228_binary_root_scale (o : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    r228Block o (omegaHaarWitnessBinaryIndex o) [] A =
      omegaHaarCompletion_scale o (TreeR.ofQ (A TreeN.zero)) (omegaHaarBinarySpectralVector o) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective o
  rw [omegaHaarCompletion_scale_pinned]
  apply omegaPinnedReal_ext
  intro v
  unfold r228Block
  refine (r228_finite_pinned_at o (omegaHaarWitnessBinaryIndex o) _ _ v).trans ?_
  change TreeR.ofQ (omegaHaarFiniteLift TreeN.zero o (r228BlockPot TreeN.zero [] A) v) +
    -TreeR.ofQ (omegaHaarFiniteLift TreeN.zero o (r228BlockPot TreeN.zero [] A) o) =
      TreeR.ofQ (A TreeN.zero) * (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarBinarySpectralVector o)).potential v
  unfold r228BlockPot
  rw [r228_blockLift TreeN.zero o [] A hA, r228_binary_witness_pinned]
  dsimp only
  change TreeR.ofQ (omegaShiftedHaarMode TreeN.one o (omegaFiniteSectorAmplitudeExtend TreeN.zero (fun c => A c.idx)) v) +
    -TreeR.ofQ (omegaShiftedHaarMode TreeN.one o (omegaFiniteSectorAmplitudeExtend TreeN.zero (fun c => A c.idx)) o) = _
  rw [omegaShiftedHaarMode_root,TreeR.ofQ_zero,neg_zero,add_zero,
    r228_binary_amplitude_scale A hA,r228_shifted_scale,TreeR.ofQ_mul]

theorem r228_binary_root_angle (o : OmegaNode TreeN.zero) (A : TreeN → QStar)
    (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      omegaHaarBinarySpectralLambda (r228Block o (omegaHaarWitnessBinaryIndex o) [] A) := by
  refine ⟨r228_block_fixed o _ _ A,?_⟩
  rw [r228_binary_root_scale o A hA, r227_angle_scale, (r96E_P55 o).1.2,
    omegaHaarCompletion_scale_mul, omegaHaarCompletion_scale_mul,
    mul_comm (TreeR.ofQ (A TreeN.zero)) omegaHaarBinarySpectralLambda]

theorem r228_word_empty_or_suffix {q : TreeN} (w : Word (Child q)) :
    w = [] ∨ ∃ (v : Word (Child q)) (c : Child q), w = appL v [c] := by
  induction w with
  | nil => exact Or.inl rfl
  | cons c w ih =>
    right
    cases ih with
    | inl h => exact ⟨[],c,by rw [h] <;> rfl⟩
    | inr h =>
      obtain ⟨v,d,hd⟩ := h
      exact ⟨c::v,d,by rw [hd] <;> rfl⟩

theorem r228_binary_block_mode (o : OmegaNode TreeN.zero) (w : Word (Child (TreeN.succ TreeN.one)))
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    let V := r228Block o (omegaHaarWitnessBinaryIndex o) w A
    let a := omegaHaarWitnessBinaryIndex o
    let d := omegaHaarWitnessTernaryIndex o
    OmegaHaarAngleMode o a d 𝟘 V ∨ OmegaHaarAngleMode o a d omegaHaarBinarySpectralLambda V ∨
      OmegaHaarAngleMode o a d 𝟙 V := by
  dsimp only
  cases r228_word_empty_or_suffix w with
  | inl hw =>
    rw [hw]
    exact Or.inr (Or.inl (r228_binary_root_angle o A hA))
  | inr hw =>
    obtain ⟨v,c,hc⟩ := hw
    rw [hc]
    cases Child.two_cases c with
    | inl h =>
      rw [h]
      exact Or.inr (Or.inr (r228_binary_block_one o v A hA))
    | inr h =>
      rw [h]
      exact Or.inl (r228_binary_block_zero o v A hA)

theorem r228_anglePoly_add (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    r228AnglePoly p a d l (omegaHaarCompletion_add p U V) =
      omegaHaarCompletion_add p (r228AnglePoly p a d l U) (r228AnglePoly p a d l V) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← r228_anglePoly_selfAdjoint p a d l C (omegaHaarCompletion_add p U V),
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
    r228_anglePoly_selfAdjoint p a d l C U, r228_anglePoly_selfAdjoint p a d l C V]

private theorem r228_cert_poly_one : polyCheck
    (PE.one + (-(PE.one + PE.var TreeN.zero) + PE.var TreeN.zero)) PE.zero = true := by decide +kernel

private theorem r228_cert_poly_l : polyCheck
    (((PE.var TreeN.zero * PE.var TreeN.zero) * PE.var TreeN.zero) +
      (-(PE.one + PE.var TreeN.zero) * (PE.var TreeN.zero * PE.var TreeN.zero) +
        PE.var TreeN.zero * PE.var TreeN.zero)) PE.zero = true := by decide +kernel

theorem r228_anglePoly_onMode (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l m : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d m U)
    (hm : (m*m)*m + (-(𝟙+l)*(m*m) + l*m) = 𝟘) : r228AnglePoly p a d l U = omegaHaarCompletion_zero p := by
  have h2 : omegaHaarAngle p a d (omegaHaarAngle p a d U) = omegaHaarCompletion_scale p (m*m) U := by
    rw [h.2,r227_angle_scale,h.2,omegaHaarCompletion_scale_mul]
  have h3 : omegaHaarAngle p a d (omegaHaarAngle p a d (omegaHaarAngle p a d U)) =
      omegaHaarCompletion_scale p ((m*m)*m) U := by
    rw [h2,r227_angle_scale,h.2,omegaHaarCompletion_scale_mul]
  unfold r228AnglePoly
  dsimp only
  rw [h3,h2,h.2,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
    ← omegaHaarCompletion_scale_add_scalar,← omegaHaarCompletion_scale_add_scalar,hm,omegaHaarCompletion_scale_zero]

theorem r228_anglePoly_onZeroMode (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d 𝟘 U) :
    r228AnglePoly p a d l U = omegaHaarCompletion_zero p := by
  apply r228_anglePoly_onMode p a d l 𝟘 U h
  simp only [mul_zero,add_zero]

theorem r228_anglePoly_onOneMode (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d 𝟙 U) :
    r228AnglePoly p a d l U = omegaHaarCompletion_zero p := by
  apply r228_anglePoly_onMode p a d l 𝟙 U h
  simp only [mul_one]
  exact polyCheck_sound (ρ := lookup [l]) r228_cert_poly_one

theorem r228_anglePoly_onLMode (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar)
    (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    r228AnglePoly p a d l U = omegaHaarCompletion_zero p :=
  r228_anglePoly_onMode p a d l l U h (polyCheck_sound (ρ := lookup [l]) r228_cert_poly_l)

theorem r228_anglePoly_zero (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (l : TreeR QStar) :
    r228AnglePoly p a d l (omegaHaarCompletion_zero p) = omegaHaarCompletion_zero p := by
  apply r228_anglePoly_onZeroMode p a d l _
  refine ⟨omegaHaarCompletion_reminimize_zero p a,?_⟩
  unfold omegaHaarAngle
  simp only [omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zero]

theorem r228_binary_block_poly (o : OmegaNode TreeN.zero) (w : Word (Child (TreeN.succ TreeN.one)))
    (A : TreeN → QStar) (hA : FinSum.sumC (TreeN.succ TreeN.one) (fun c => A c.idx) = 𝟘) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) omegaHaarBinarySpectralLambda
      (r228Block o (omegaHaarWitnessBinaryIndex o) w A) = omegaHaarCompletion_zero o := by
  have h := r228_binary_block_mode o w A hA
  dsimp only at h
  cases h with
  | inl hz => exact r228_anglePoly_onZeroMode o _ _ _ _ hz
  | inr h' =>
    cases h' with
    | inl hl => exact r228_anglePoly_onLMode o _ _ _ _ hl
    | inr ho => exact r228_anglePoly_onOneMode o _ _ _ _ ho

def r228ConstantPot (b : TreeN) (c : QStar) : FinPot (TreeN.succ (TreeN.succ b)) :=
  omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarConstantCode _ c)

theorem r228_constantLift (b : TreeN) (root v : OmegaNode TreeN.zero) (c : QStar) :
    omegaHaarFiniteLift b root (r228ConstantPot b c) v = c := by
  change omegaHaarCoefficientPotential b root (r228ConstantPot b c) v + (r228ConstantPot b c).fn [] = c
  rw [show (r228ConstantPot b c).fn [] = c from omegaHaarConstantCodePot_nil _ _ _]
  have hs : omegaHaarCoefficientPotential b root (r228ConstantPot b c) v = 𝟘 := by
    apply sumL_eq_zero
    intro u _
    have h0 : omegaHaarCodeAmplitude b (r228ConstantPot b c) u = fun _ => 𝟘 := by
      funext k
      unfold omegaHaarCodeAmplitude omegaFiniteSectorAmplitudeExtend
      split
      · exact omegaHaarConstantCodePot_cons _ _ _ _ _
      · rfl
    rw [h0]
    exact omegaShiftedHaarMode_zeroAmplitude _ _ _
  rw [hs,zero_add]

theorem r228_constant_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) (c : QStar) :
    r228Finite p a (r228ConstantPot a.b c) (omegaHaarWordPot_balanced _) = omegaHaarCompletion_zero p := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_zero_pinned]
  apply omegaPinnedReal_ext
  intro v
  refine (r228_finite_pinned_at p a _ _ v).trans ?_
  rw [r228_constantLift,r228_constantLift]
  exact add_neg_cancel _

theorem r228_finite_zero (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) :
    r228Finite p a FinPot.zero (omegaHaarFiniteBalanced_zero _) = omegaHaarCompletion_zero p := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_zero_pinned]
  apply omegaPinnedReal_ext
  intro v
  refine (r228_finite_pinned_at p a _ _ v).trans ?_
  rw [omegaHaarFiniteLift_zero]
  exact add_neg_cancel _

theorem r228_blockSum_balanced (b : TreeN) (A : Word (Child (TreeN.succ (TreeN.succ b))) → TreeN → QStar)
    (L : List (Word (Child (TreeN.succ (TreeN.succ b))))) :
    OmegaHaarFiniteBalanced (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L) := by
  induction L with
  | nil => exact omegaHaarFiniteBalanced_zero _
  | cons u L ih =>
    exact omegaHaarFiniteBalanced_add _ _ (omegaHaarWordPot_balanced _) ih

theorem r228_p55_blockSum_poly (o : OmegaNode TreeN.zero)
    (A : Word (Child (TreeN.succ TreeN.one)) → TreeN → QStar)
    (L : List (Word (Child (TreeN.succ TreeN.one))))
    (hA : ∀ u, InL u L → FinSum.sumC (TreeN.succ TreeN.one) (fun c => A u c.idx) = 𝟘) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) omegaHaarBinarySpectralLambda
      (r228Finite o (omegaHaarWitnessBinaryIndex o) (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)
        (r228_blockSum_balanced TreeN.zero A L)) = omegaHaarCompletion_zero o := by
  induction L with
  | nil =>
    refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      omegaHaarBinarySpectralLambda) (r228_finite_zero o (omegaHaarWitnessBinaryIndex o))).trans ?_
    exact r228_anglePoly_zero o _ _ _
  | cons u L ih =>
    let a := omegaHaarWitnessBinaryIndex o
    let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
    refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      omegaHaarBinarySpectralLambda) (r228_finite_add o a (r228BlockPot TreeN.zero u (A u)) g
        (omegaHaarWordPot_balanced _) (r228_blockSum_balanced TreeN.zero A L))).trans ?_
    rw [r228_anglePoly_add]
    change omegaHaarCompletion_add o
      (r228AnglePoly o _ _ _ (r228Block o a u (A u)))
      (r228AnglePoly o _ _ _ (r228Finite o a g (r228_blockSum_balanced TreeN.zero A L))) = _
    rw [r228_binary_block_poly o u (A u) (hA u (Or.inl rfl)), omegaHaarCompletion_zero_add]
    exact ih (fun v hv => hA v (Or.inr hv))

theorem r228_p55_finite_poly (o : OmegaNode TreeN.zero) (f : FinPot (TreeN.succ TreeN.one)) (hf : OmegaHaarFiniteBalanced f) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) omegaHaarBinarySpectralLambda
      (r228Finite o (omegaHaarWitnessBinaryIndex o) f hf) = omegaHaarCompletion_zero o := by
  let a := omegaHaarWitnessBinaryIndex o
  let A := omegaHaarCodeAmplitude TreeN.zero f
  let L := omegaHaarCoefficientList _ f
  let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
  let c := r228ConstantPot TreeN.zero (f.fn [])
  have hc : OmegaHaarFiniteBalanced c := omegaHaarWordPot_balanced _
  have hg : OmegaHaarFiniteBalanced g := r228_blockSum_balanced TreeN.zero A L
  have he : FinPot.Eqv (c.add g) f := omegaBalancedPot_block_decomposition TreeN.zero f (natCast_pos (TreeN.zero_lt_succ _)) hf
  refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
    omegaHaarBinarySpectralLambda)
      (r228_finite_congr o a (c.add g) f (omegaHaarFiniteBalanced_add _ _ hc hg) hf he).symm).trans ?_
  refine (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
    omegaHaarBinarySpectralLambda) (r228_finite_add o a c g hc hg)).trans ?_
  refine (r228_anglePoly_add o _ _ _ _ _).trans ?_
  have hzero : r228Finite o a c hc = omegaHaarCompletion_zero o := r228_constant_zero o a (f.fn [])
  have h1 : r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      omegaHaarBinarySpectralLambda (r228Finite o a c hc) = omegaHaarCompletion_zero o :=
    (congrArg (r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      omegaHaarBinarySpectralLambda) hzero).trans (r228_anglePoly_zero o _ _ _)
  have h2 := r228_p55_blockSum_poly o A L (fun u _ => omegaHaarCodeAmplitude_balanced TreeN.zero f hf u)
  rw [h1, omegaHaarCompletion_zero_add]
  exact h2

theorem r228_P55_annihilating_polynomial (o : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion o) :
    r228AnglePoly o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o) omegaHaarBinarySpectralLambda U =
      omegaHaarCompletion_zero o :=
  r228_anglePoly_of_finite o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
    omegaHaarBinarySpectralLambda (r228_p55_finite_poly o) U

end LocalStar.Rootless
