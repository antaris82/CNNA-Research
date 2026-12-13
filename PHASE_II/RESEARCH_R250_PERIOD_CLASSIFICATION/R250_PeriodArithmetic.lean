import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R242_BINARY_RETURN.R242_ReturnProfiles
import RESEARCH_R243_CONCRETE_MODES.R243C_ModeNoncommute
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import RESEARCH_R250_PERIOD_CLASSIFICATION.R250_Bezout

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

abbrev r250TraceQ (l : QStar) : QStar := ((𝟙+𝟙)*l + -𝟙)+((𝟙+𝟙)*l + -𝟙)

theorem r250_trace_embed (l : QStar) (r : TreeR QStar) :
    TreeR.ofQ (r250TraceQ l) = (r240ModeCoord (TreeR.ofQ l) r).1+(r240ModeCoord (TreeR.ofQ l) r).1 := by
  unfold r250TraceQ
  simp only [TreeR.ofQ_add,TreeR.ofQ_mul,TreeR.ofQ_neg,TreeR.ofQ_one] <;> rfl

theorem r250_mode_no_period_noninteger (o : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : QStar) (U : R174Vector o) (hm : OmegaHaarAngleMode o a d (TreeR.ofQ l) U)
    (hp : (𝟘 : QStar) < (𝟙 + -l)*l) (hne : U ≠ omegaHaarCompletion_zero o)
    (hi : ∀ z : TreeZ, r250TraceQ l ≠ TreeQ.ofZ z) (n : TreeN) :
    ¬ (∀ X : R174Vector o, omegaHaarCompletion_responseIterate o a d (TreeN.succ n) X = X) := by
  let f := LocalStar.RatNF.canonQ (r250TraceQ l)
  obtain ⟨j,hj⟩ := TreeN.pos_iff_succ f.pos
  cases j with
  | nil =>
    exact False.elim (hi f.num (r250_canonical_den_one (r250TraceQ l) hj))
  | cons c j =>
    cases c
    have hc := r250_canonical_bezout (r250TraceQ l)
    have he := r250_canonical_cross (r250TraceQ l)
    change ∃ u v : TreeZ, f.num*u+TreeZ.ofN f.den*v = 𝟙 at hc
    change TreeQ.ofZ (TreeZ.ofN f.den)*r250TraceQ l = TreeQ.ofZ f.num at he
    rw [hj] at hc he
    have ht := congrArg (TreeR.ofQ (K := QStar)) he
    rw [TreeR.ofQ_mul,r250_trace_embed l (r240RationalNormalizer l)] at ht
    exact r240_mode_no_positive_period o a d (TreeR.ofQ l) (r240RationalNormalizer l) U hm
      (r240_rational_normalizer l hp) hne f.num j ht hc n

theorem r250_decay_unit (b k : TreeN) :
    (𝟘 : QStar) ≤ omegaNoteDecay (TreeN.succ b) k ∧ omegaNoteDecay (TreeN.succ b) k ≤ 𝟙 :=
  ⟨omegaNoteDecay_nonneg _ _,TOField.le_trans (omegaNoteBranching_decay_le_eps b k) (eps_le_one k)⟩

theorem r250_arity_minus_one (b : TreeN) : r249P b + -𝟙 = r249M b := by
  change (𝟙+r249M b)+-𝟙 = r249M b
  rw [add_comm 𝟙 (r249M b),add_assoc,add_neg_cancel,add_zero]

theorem r250_lambda_scaled_lt (b d k : TreeN) (h : TreeN.PathLE b d) :
    (r249P b+𝟙)*r249Lambda b d k < 𝟙 := by
  have hm : (𝟘 : QStar) < r249M b := natCast_pos (TreeN.zero_lt_succ _)
  have hP : (𝟙 : QStar) < r249P b := by
    change (𝟙 : QStar) < 𝟙+r249M b
    exact TOField.lt_add_of_pos_right hm
  have hdiff : r249P d + -r249P b < r249P d + -𝟙 :=
    TOField.add_lt_add_left (r249P d) (TOField.neg_lt_neg hP)
  have hd0 := (r248C_core b d h).2
  change (𝟘 : QStar) ≤ r249P d + -r249P b at hd0
  let z := omegaNoteDecay (TreeN.succ b) k
  have hz := r250_decay_unit b k
  have hzz : (𝟘 : QStar) ≤ z*z := TOField.mul_nonneg hz.1 hz.1
  have hsub : (𝟙 : QStar)+ -(z*z) ≤ 𝟙 := by
    have hh := TOField.add_le_add_left (𝟙 : QStar) (TOField.neg_le_neg hzz)
    rw [neg_zero,add_zero] at hh
    exact hh
  have hmul := TOField.mul_le_mul_of_nonneg_left hd0 hsub
  rw [mul_one] at hmul
  have hc := r249C_lambda_closed b d k
  change ((r249P b+𝟙)*(r249P d + -𝟙))*r249Lambda b d k = (r249P d + -r249P b)*(𝟙 + -(z*z)) at hc
  intro hn
  have hden : (𝟘 : QStar) ≤ r249P d + -𝟙 := by rw [r250_arity_minus_one]; exact TOField.natCast_nonneg _
  have hh := TOField.mul_le_mul_of_nonneg_left hden hn
  rw [mul_one,← mul_assoc,mul_comm (r249P d + -𝟙) (r249P b+𝟙),hc] at hh
  exact hdiff (TOField.le_trans hh hmul)

theorem r250_lambda_lt_inv (b d k : TreeN) (h : TreeN.PathLE b d) :
    r249Lambda b d k < inv (r249P b+𝟙) := by
  have hp : (𝟘 : QStar) < r249P b+𝟙 := by
    have hpos : (𝟘 : QStar) < r249P b := natCast_pos (TreeN.zero_lt_succ _)
    exact TOField.lt_of_lt_of_le hpos (TOField.le_add_of_nonneg_right TOField.zero_le_one)
  intro hn
  have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hp) hn
  rw [mul_inv_cancel' (LocalStar.ne_zero_of_pos hp)] at hh
  exact r250_lambda_scaled_lt b d k h hh

theorem r250_two_le_pplus (b : TreeN) : (𝟙+𝟙 : QStar) ≤ r249P b+𝟙 := by
  have hp : (𝟙+𝟙 : QStar) ≤ r249P b := by
    change (𝟙+(𝟙+𝟘) : QStar) ≤ 𝟙+(𝟙+natCast b)
    exact TOField.add_le_add_left 𝟙 (TOField.add_le_add_left 𝟙 (TOField.natCast_nonneg b))
  exact TOField.le_trans hp (TOField.le_add_of_nonneg_right TOField.zero_le_one)

theorem r250_trace_gap (b d : TreeN) (hlt : TreeN.PathLT b d) (x : Child (r248Arity b)) (ρ : R248Word b) :
    let l := r249Lambda b d (Word.depth (x :: ρ));
    -(𝟙+𝟙 : QStar) < r250TraceQ l ∧ r250TraceQ l < 𝟘 := by
  dsimp only
  let l := r249Lambda b d (Word.depth (x :: ρ))
  have hl : (𝟘 : QStar) < l := r249C_lambda_pos b d hlt x ρ
  have hscaled : (r249P b+𝟙)*l < 𝟙 := r250_lambda_scaled_lt b d _ (TreeN.le_of_lt hlt)
  have htwo : (𝟘 : QStar) < 𝟙+𝟙 := TOField.lt_of_lt_of_le TOField.zero_lt_one (TOField.le_add_of_nonneg_right TOField.zero_le_one)
  have ht : (𝟙+𝟙)*l < 𝟙 := TOField.lt_of_le_of_lt
    (TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt hl) (r250_two_le_pplus b)) hscaled
  have hc0 := TOField.add_lt_add_right (-𝟙 : QStar) (TOField.mul_pos htwo hl)
  rw [zero_add] at hc0
  have hc1 := TOField.add_lt_add_right (-𝟙 : QStar) ht
  rw [add_neg_cancel] at hc1
  change -(𝟙+𝟙 : QStar) < r250TraceQ l ∧ r250TraceQ l < 𝟘
  unfold r250TraceQ
  constructor
  · rw [neg_add]
    exact TOField.add_lt_add_of_lt_of_le hc0 (TOField.le_of_lt hc0)
  · have hh := TOField.add_lt_add_of_lt_of_le hc1 (TOField.le_of_lt hc1)
    rw [zero_add] at hh
    exact hh

theorem r250_integer_gap (z : TreeZ) (h0 : -(𝟙+𝟙 : QStar) < TreeQ.ofZ z) (h1 : (TreeQ.ofZ z : QStar) < 𝟘) :
    z = -𝟙 := by
  cases TreeZ.sign z with
  | zero hz =>
    rw [hz] at h1
    exact False.elim (TOField.lt_irrefl (𝟘 : QStar) h1)
  | pos n hz =>
    rw [hz,← TreeQ.natCast_eq_ofZ] at h1
    exact False.elim (h1 (TOField.natCast_nonneg _))
  | neg n hz =>
    cases n with
    | nil => exact hz
    | cons c n =>
      cases c
      have he : (TreeQ.ofZ z : QStar) = -natCast (TreeN.succ (TreeN.succ n)) := by
        rw [hz,TreeQ.ofZ_neg,← TreeQ.natCast_eq_ofZ]; rfl
      have hn : (𝟙+𝟙 : QStar) ≤ natCast (TreeN.succ (TreeN.succ n)) := by
        change (𝟙+(𝟙+𝟘) : QStar) ≤ 𝟙+(𝟙+natCast n)
        exact TOField.add_le_add_left 𝟙 (TOField.add_le_add_left 𝟙 (TOField.natCast_nonneg n))
      rw [he] at h0
      exact False.elim (h0 (TOField.neg_le_neg hn))

abbrev r250FourQ : QStar := (𝟙+𝟙)*(𝟙+𝟙)

theorem r250_four_quarter : r250FourQ*r242QuarterQ = 𝟙 := by
  have h2 : (𝟙+𝟙 : QStar)*r242HalfQ = 𝟙 := by rw [right_distrib,one_mul,r242_half_twice]
  unfold r250FourQ
  rw [← r242_half_sq,mul_mul_mul_comm,h2,mul_one]

private theorem r250_cert_trace_linear : polyCheck
  (((PE.one+PE.one)*PE.var TreeN.zero + -PE.one)+((PE.one+PE.one)*PE.var TreeN.zero + -PE.one))
  (((PE.one+PE.one)*(PE.one+PE.one))*PE.var TreeN.zero + -(PE.one+PE.one)) = true := by decide +kernel

theorem r250_trace_linear (l : QStar) : r250TraceQ l = r250FourQ*l + -(𝟙+𝟙) :=
  polyCheck_sound (ρ := lookup [l]) r250_cert_trace_linear

theorem r250_trace_quarter_iff (l : QStar) : r250TraceQ l = -𝟙 ↔ l = r242QuarterQ := by
  have hneg : (𝟙 : QStar) + -(𝟙+𝟙) = -𝟙 := by rw [neg_add,← add_assoc,add_neg_cancel,zero_add]
  have hn : r250FourQ ≠ 𝟘 := by
    intro e
    have hq := r250_four_quarter
    rw [e,zero_mul] at hq
    exact zero_ne_one hq
  constructor
  · intro h
    have he := (r250_trace_linear l).symm.trans (h.trans hneg.symm)
    exact mul_left_cancel' hn ((add_right_cancel he).trans r250_four_quarter.symm)
  · intro h
    calc
      r250TraceQ l = r250FourQ*l + -(𝟙+𝟙) := r250_trace_linear l
      _ = 𝟙 + -(𝟙+𝟙) := by rw [h,r250_four_quarter]
      _ = -𝟙 := hneg

theorem r250_trace_noninteger (b d : TreeN) (hlt : TreeN.PathLT b d) (x : Child (r248Arity b)) (ρ : R248Word b)
    (hne : r249Lambda b d (Word.depth (x :: ρ)) ≠ r242QuarterQ) :
    ∀ z : TreeZ, r250TraceQ (r249Lambda b d (Word.depth (x :: ρ))) ≠ TreeQ.ofZ z := by
  intro z he
  obtain ⟨h0,h1⟩ := r250_trace_gap b d hlt x ρ
  -- Host-Patch R250: `dsimp only at h0 h1` entfernt (keine Wirkung, Fehler)
  rw [he] at h0 h1
  have hz := r250_integer_gap z h0 h1
  apply hne
  apply (r250_trace_quarter_iff _).mp
  rw [he,hz]
  rfl

theorem r250_path_no_period (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b)
    (hne : r249Lambda b d (Word.depth (x :: ρ)) ≠ r242QuarterQ) (n : TreeN) :
    ¬ (∀ X : R174Vector o, omegaHaarCompletion_responseIterate o (r249Base o b) (r249Deep o b d (x::ρ)) (TreeN.succ n) X = X) :=
  r250_mode_no_period_noninteger o _ _ _ _ (r249_eta_angleMode o b d (TreeN.le_of_lt hlt) (x::ρ))
    (r249C_factor_pos b d hlt x ρ) (r249_eta_nonzero o b x ρ) (r250_trace_noninteger b d hlt x ρ hne) n

theorem r250_path_noncommute (o : OmegaNode TreeN.zero) (b d : TreeN) (hlt : TreeN.PathLT b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) :
    omegaHaarCompletion_commutator o (r249Base o b) (r249Deep o b d (x::ρ)) (r249Eta o b (x::ρ)) ≠ omegaHaarCompletion_zero o :=
  r243C_angleMode_noncommute o _ _ _ _ (r249_eta_angleMode o b d (TreeN.le_of_lt hlt) (x::ρ))
    (LocalStar.ne_zero_of_pos (r249C_factor_pos b d hlt x ρ)) (r249_eta_nonzero o b x ρ)

end LocalStar.Rootless
