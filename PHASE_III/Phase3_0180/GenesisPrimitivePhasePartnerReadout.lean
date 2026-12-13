import Phase3_0179.GenesisRegionalSeparation
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import Phase3_0145.ConverterWord
import Phase3_0108.NestedTail

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

set_option maxHeartbeats 300000
set_option maxRecDepth 4096

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "I" => cnnaMemory_iter
local notation "U" => ffLateralLimit
local notation "X" => ffLateralOut
local notation "g" => ffRegionalSeparationSite
local notation "v" => ffRegionalSeparationSite.node

private def phaseFirst : Child (r248Arity o) :=
  Child.first (TreeN.zero_lt_succ (s o))

private def phaseE0 : H v := r249Eval v o [ffRegionalSeparationSite.out] phaseFirst
private def phaseE1 : H v := r249Eval v o [phaseFirst,ffRegionalSeparationSite.out] phaseFirst
private def phaseTail : R248Word o := [phaseFirst,phaseFirst,ffRegionalSeparationSite.out]

def ffPrimitivePhasePartner : OmegaHaarAnchorIndex := r249Deep v o (s o) phaseTail

private theorem phaseOut0_rebase (p : N) :
    X p g o = omegaHaarCompletion_rebase v p phaseE0 := rfl

private theorem phaseOut1_rebase (p : N) :
    X p g (s o) = omegaHaarCompletion_rebase v p phaseE1 := rfl

private theorem phaseAncestorPair (x y : H v) (hx : P v (r249Base v o) x = x)
    (hy : P v (r249Base v o) y = y) :
    B v x (P v ffPrimitivePhasePartner y) =
      B v x (omegaHaarAngle v (r249Base v o) ffPrimitivePhasePartner y) := by
  unfold omegaHaarAngle
  rw [hy,← omegaHaarCompletion_reminimize_selfAdjoint v (r249Base v o),hx]

private theorem phaseE0_eta :
    B v phaseE0 (r249Eta v o phaseTail) = ofQ (eps (K := QStar) (s o)) := by
  rw [omegaHaarCompletion_pair_comm]
  exact r249_eta_pair_eval v o [phaseFirst] phaseFirst [ffRegionalSeparationSite.out]

private theorem phaseDiagonalCompression :
    B v phaseE0 (P v ffPrimitivePhasePartner phaseE0) =
      ofQ (eps (K := QStar) (s (s (s (s (s o)))))) := by
  have hf : P v (r249Base v o) phaseE0 = phaseE0 := r249_eval_fixed v o _ _
  rw [phaseAncestorPair _ _ hf hf]
  have h := r249_eval_action v o (s o) (TreeN.zero_le _) [phaseFirst] phaseFirst [ffRegionalSeparationSite.out]
  change omegaHaarAngle v (r249Base v o) ffPrimitivePhasePartner phaseE0 =
    S v (ofQ (omegaNoteDecay (s o) (s o)*r248CEnergy o (s o))) (r249Eta v o phaseTail) at h
  rw [h,omegaHaarCompletion_pair_scale_right,phaseE0_eta,← ofQ_mul]
  apply congrArg ofQ
  rw [cnna107_binary_ternary_energy,show omegaNoteDecay (s o) (s o) = eps (K := QStar) (s o) from rfl,
    ← eps_add,← eps_add]
  rfl

private theorem phaseCrossCompression :
    B v phaseE0 (P v ffPrimitivePhasePartner phaseE1) =
      ofQ (eps (K := QStar) (s (s (s (s o))))) := by
  have hf : P v (r249Base v o) phaseE0 = phaseE0 := r249_eval_fixed v o _ _
  have hf' : P v (r249Base v o) phaseE1 = phaseE1 := r249_eval_fixed v o _ _
  rw [phaseAncestorPair _ _ hf hf']
  have h := r249_eval_action v o (s o) (TreeN.zero_le _) [] phaseFirst [phaseFirst,ffRegionalSeparationSite.out]
  change omegaHaarAngle v (r249Base v o) ffPrimitivePhasePartner phaseE1 =
    S v (ofQ (omegaNoteDecay (s o) o*r248CEnergy o (s o))) (r249Eta v o phaseTail) at h
  rw [h,omegaHaarCompletion_pair_scale_right,phaseE0_eta,← ofQ_mul]
  apply congrArg ofQ
  rw [cnna107_binary_ternary_energy,omegaNoteDecay_zero,one_mul,← eps_add]
  rfl

theorem ff_primitive_phase_shadow (p : N) :
    B p (X p g o) (P p ffPrimitivePhasePartner (X p g o)) =
      ofQ (eps (K := QStar) (s (s (s (s (s o)))))) ∧
    B p (X p g o) (P p ffPrimitivePhasePartner (X p g (s o))) =
      ofQ (eps (K := QStar) (s (s (s (s o))))) := by
  constructor
  · rw [phaseOut0_rebase,← omegaHaarCompletion_reminimize_rebase,r252_rebase_pair]
    exact phaseDiagonalCompression
  · rw [phaseOut0_rebase,phaseOut1_rebase,← omegaHaarCompletion_reminimize_rebase,r252_rebase_pair]
    exact phaseCrossCompression

private def q32 : QStar := eps (s (s (s (s (s o)))))
private def q16 : QStar := eps (s (s (s (s o))))
private def phasePlus : QStar := (𝟙+𝟙 : QStar)*(q32 + q16) + -𝟙
private def phaseMinus : QStar := (𝟙+𝟙 : QStar)*(q32 + -q16) + -𝟙

theorem ff_primitive_phase_amplitude (p : N) (t : TreeR QStar) :
    B p (X p g o) (R p ffPrimitivePhasePartner (ffPersistentPhasePacket p g o t)) =
      omegaRealTwo*(ofQ q32 + t*ofQ q16) + -𝟙 := by
  let x := X p g o
  let y := X p g (s o)
  let a := A p x (S p t y)
  have hg : ffCycleGram p (X p g) :=
    ff_buffer_arm_gram p ffRegionalSeparationSite.node ffRegionalSeparationSite.arity ffRegionalSeparationSite.out
  have h00 : B p x x = 𝟙 := hg.1 o
  have h01 : B p x y = 𝟘 := hg.2 o (s o) (by decide)
  have hbase : B p x a = 𝟙 := by
    change B p x (A p x (S p t y)) = _
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,h00,h01,mul_zero,add_zero]
  have hproj : B p x (P p ffPrimitivePhasePartner a) = ofQ q32 + t*ofQ q16 := by
    obtain ⟨hd,hc⟩ := ff_primitive_phase_shadow p
    change B p x (P p ffPrimitivePhasePartner x) = ofQ q32 at hd
    change B p x (P p ffPrimitivePhasePartner y) = ofQ q16 at hc
    change B p x (P p ffPrimitivePhasePartner (A p x (S p t y))) = _
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,hd,hc]
  change B p x (R p ffPrimitivePhasePartner a) = _
  rw [omegaHaarCompletion_pair_reflection_right,hproj,hbase]


def ffPrimitivePhaseScore (p : N) (x : H p) : TreeR QStar :=
  let a := B p (X p g o) (p3cvEval p [ffPrimitivePhasePartner] x)
  a*a

private theorem ff_primitive_score_formula (p : N) (t : TreeR QStar) :
    ffPrimitivePhaseScore p (ffPersistentPhasePacket p g o t) =
      let a := omegaRealTwo*(ofQ q32 + t*ofQ q16) + -𝟙
      a*a := by
  let x := ffPersistentPhasePacket p g o t
  have he : p3cvEval p [ffPrimitivePhasePartner] x = R p ffPrimitivePhasePartner x := rfl
  have ha :
      B p (X p g o) (p3cvEval p [ffPrimitivePhasePartner] x) =
        omegaRealTwo*(ofQ q32 + t*ofQ q16) + -𝟙 := by
    rw [he]
    exact ff_primitive_phase_amplitude p t
  unfold ffPrimitivePhaseScore
  change B p (X p g o) (p3cvEval p [ffPrimitivePhasePartner] x)*_ = _
  rw [ha]

theorem ff_primitive_phase_exact_scores (p : N) :
    ffPrimitivePhaseScore p (ffPersistentPhasePacket p g o 𝟙) = ofQ (phasePlus*phasePlus) ∧
    ffPrimitivePhaseScore p (ffPersistentPhasePacket p g o (-𝟙)) = ofQ (phaseMinus*phaseMinus) := by
  have htwo :
      omegaRealTwo = ofQ (𝟙+𝟙 : QStar) := by rw [ofQ_add,ofQ_one]; rfl
  have hp : omegaRealTwo*(ofQ q32 + 𝟙*ofQ q16) + -𝟙 = ofQ phasePlus := by
    unfold phasePlus
    rw [htwo,one_mul,← ofQ_one,← ofQ_neg,← ofQ_add,← ofQ_mul,← ofQ_add]
  have hm : omegaRealTwo*(ofQ q32 + (-𝟙)*ofQ q16) + -𝟙 = ofQ phaseMinus := by
    unfold phaseMinus
    rw [htwo,neg_mul,one_mul,← ofQ_one,← ofQ_neg,← ofQ_neg,← ofQ_add,← ofQ_mul,← ofQ_add]
  constructor
  · rw [ff_primitive_score_formula]
    dsimp only
    rw [hp,← ofQ_mul]
  · rw [ff_primitive_score_formula]
    dsimp only
    rw [hm,← ofQ_mul]

private theorem phaseRationalThreshold :
    phasePlus*phasePlus < (𝟙 : QStar) ∧ (𝟙 : QStar) < phaseMinus*phaseMinus := by
  let k := s (s (s o))
  let a := q32 + q16
  let d := q32 + -q16
  let T : QStar := 𝟙+𝟙
  have ha0 : (𝟘 : QStar) < a := by
    have hu := TOField.add_lt_add_of_lt_of_le (eps_pos (K := QStar) (s (s k)))
      (eps_nonneg (K := QStar) (s k))
    rw [add_zero] at hu
    exact hu
  have hq : q32 < q16 := eps_succ_lt (s k)
  have ha1 : a < eps (K := QStar) k := by
    have hh := TOField.add_lt_add_right q16 hq
    change a < eps (K := QStar) (s k) + eps (K := QStar) (s k) at hh
    rw [eps_succ_add] at hh
    exact hh
  have hd : d < (𝟘 : QStar) := by
    have hh := TOField.add_lt_add_right (-q16) hq
    rw [add_neg_cancel] at hh
    exact hh
  have hT : (𝟘 : QStar) < T := by
    have hh := TOField.add_lt_add_of_lt_of_le (zero_lt_one (K := QStar)) (zero_le_one (K := QStar))
    rw [add_zero] at hh
    exact hh
  have hb : T*a < (𝟙 : QStar) := by
    have hh := TOField.add_lt_add_of_lt_of_le ha1 (TOField.le_of_lt ha1)
    rw [eps_succ_add] at hh
    change (𝟙+𝟙 : QStar)*a < 𝟙
    rw [right_distrib,one_mul]
    exact TOField.lt_of_lt_of_le hh (eps_le_one (K := QStar) (s (s o)))
  have hz : T*d < (𝟘 : QStar) := by
    have hh := TOField.add_lt_add_of_lt_of_le hd (TOField.le_of_lt hd)
    change (𝟙+𝟙 : QStar)*d < 𝟘
    rw [right_distrib,one_mul,← add_zero (𝟘 : QStar)]
    exact hh
  have hp0 : -(𝟙 : QStar) < phasePlus := by
    have hh := TOField.add_lt_add_right (-(𝟙 : QStar)) (mul_pos hT ha0)
    rw [zero_add] at hh
    exact hh
  have hp1 : phasePlus < (𝟘 : QStar) := by
    have hh := TOField.add_lt_add_right (-(𝟙 : QStar)) hb
    rw [add_neg_cancel] at hh
    exact hh
  have hm0 : phaseMinus < -(𝟙 : QStar) := by
    have hh := TOField.add_lt_add_right (-(𝟙 : QStar)) hz
    rw [zero_add] at hh
    exact hh
  have hpl := TOField.neg_lt_neg hp1
  have hpu := TOField.neg_lt_neg hp0
  have hml := TOField.neg_lt_neg hm0
  rw [neg_zero] at hpl
  rw [neg_neg] at hpu hml
  have he := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hpl) (TOField.le_of_lt hpu)
  rw [mul_one,neg_mul,mul_neg,neg_neg] at he
  have hf := TOField.mul_le_mul_of_nonneg_left
    (TOField.le_of_lt (TOField.lt_of_le_of_lt (zero_le_one (K := QStar)) hml)) (TOField.le_of_lt hml)
  rw [mul_one,neg_mul,mul_neg,neg_neg] at hf
  exact ⟨TOField.lt_of_le_of_lt he hpu,TOField.lt_of_lt_of_le hml hf⟩

theorem ff_primitive_phase_threshold (p : N) (n : TreeN) :
    ffPrimitivePhaseScore p (I p (U p g false) (s (s o)+n) (ffDelayedPhase p g n 𝟙)) < 𝟙 ∧
    𝟙 < ffPrimitivePhaseScore p (I p (U p g false) (s (s o)+n) (ffDelayedPhase p g n (-𝟙))) := by
  rw [ff_delay_joins_original_input,ff_delay_joins_original_input,
    ff_phase_capture_packet,ff_phase_capture_packet]
  obtain ⟨hp,hm⟩ := ff_primitive_phase_exact_scores p
  rw [hp,hm,← ofQ_one]
  exact ⟨TreeR.ofQ_lt_ofQ phaseRationalThreshold.1,TreeR.ofQ_lt_ofQ phaseRationalThreshold.2⟩

theorem ff_primitive_phase_delayed_separation (p : N) (n : TreeN) :
    ffPrimitivePhaseScore p (I p (U p g false) (s (s o)+n) (ffDelayedPhase p g n 𝟙)) <
      ffPrimitivePhaseScore p (I p (U p g false) (s (s o)+n) (ffDelayedPhase p g n (-𝟙))) :=
  TreeR.lt_of_lt_of_le (ff_primitive_phase_threshold p n).1
    (TreeR.le_of_lt (ff_primitive_phase_threshold p n).2)

theorem ff_primitive_phase_same_finite_window (p : N) (n : TreeN) :
    ∃ l : TreeN, ∀ b : TreeN, TreeN.PathLE l b →
      ffPrimitivePhaseScore p (I p (ffSeparationWindow p g b) (s (s o)+n) (ffDelayedPhase p g n 𝟙)) < 𝟙 ∧
      𝟙 < ffPrimitivePhaseScore p (I p (ffSeparationWindow p g b) (s (s o)+n) (ffDelayedPhase p g n (-𝟙))) := by
  let m := s (s o)+n
  obtain ⟨l,h⟩ := ff_delay_common_finite_window p g n m
  refine ⟨l, ?_⟩
  intro b hb
  obtain ⟨hp,hm⟩ := h b m hb (TreeN.le_refl m)
  change ffPrimitivePhaseScore p (I p (ffSeparationWindow p g b) m (ffDelayedPhase p g n 𝟙)) < 𝟙 ∧
    𝟙 < ffPrimitivePhaseScore p (I p (ffSeparationWindow p g b) m (ffDelayedPhase p g n (-𝟙)))
  rw [hp,hm]
  exact ff_primitive_phase_threshold p n


theorem ff_primitive_phase_zero_letters_blind (p : N) (n k : TreeN) :
    let a := B p (X p g o) (I p (U p g false) k (ffDelayedPhase p g n 𝟙))
    let b := B p (X p g o) (I p (U p g false) k (ffDelayedPhase p g n (-𝟙)))
    a*a = b*b := by
  have he := ff_delay_diagonal_blind_all_rounds p g n k o
  have h (x : H p) :
      B p (X p g o) (P p (ffPhaseOutput g) x) = B p (X p g o) x := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,
      show P p (ffPhaseOutput g) (X p g o) = X p g o from
        ff_buffer_read_same p ffRegionalSeparationSite.node ffRegionalSeparationSite.arity ffRegionalSeparationSite.out o]
  unfold ffDelayDiagonal at he
  dsimp only at he
  rw [h,h] at he
  exact he

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffPrimitivePhasePartner
#print axioms LocalStar.Rootless.ff_primitive_phase_shadow
#print axioms LocalStar.Rootless.ff_primitive_phase_amplitude
#print axioms LocalStar.Rootless.ffPrimitivePhaseScore
#print axioms LocalStar.Rootless.ff_primitive_phase_exact_scores
#print axioms LocalStar.Rootless.ff_primitive_phase_delayed_separation

#print axioms LocalStar.Rootless.ff_primitive_phase_threshold
#print axioms LocalStar.Rootless.ff_primitive_phase_same_finite_window

#print axioms LocalStar.Rootless.ff_primitive_phase_zero_letters_blind
