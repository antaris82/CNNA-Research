import RESEARCH_R229_P55_SPECTRAL_CLASSIFICATION.R229_MiddleRank
import RESEARCH_R240_ROTATION_ORDERS.R240_RotationOrders
import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R242_BINARY_RETURN.R242_GaugeReturn
import RESEARCH_R242_BINARY_RETURN.R242_QLiftBridge
import RESEARCH_R242_BINARY_RETURN.R242_ReturnProfiles
import RESEARCH_R242_BINARY_RETURN.R242C_QLift

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

theorem r243_unit_mul {a b : QStar} (ha : 𝟘 ≤ a ∧ a ≤ 𝟙) (hb : 𝟘 ≤ b ∧ b ≤ 𝟙) :
    𝟘 ≤ a*b ∧ a*b ≤ 𝟙 := by
  refine ⟨TOField.mul_nonneg ha.1 hb.1,?_⟩
  have h := TOField.mul_le_mul ha.1 ha.2 hb.1 hb.2
  rw [one_mul] at h
  exact h

theorem r243_unit_sub {a b : QStar} (ha : a ≤ 𝟙) (hb : 𝟘 ≤ b) (h : b ≤ a) :
    𝟘 ≤ a + -b ∧ a + -b ≤ 𝟙 := by
  refine ⟨TOField.sub_nonneg_of_le h,?_⟩
  have hn := TOField.neg_le_neg hb
  rw [neg_zero] at hn
  have hh := TOField.add_le_add_left a hn
  rw [add_zero] at hh
  exact TOField.le_trans hh ha

theorem r243_half_unit : (𝟘 : QStar) ≤ r242HalfQ ∧ r242HalfQ ≤ 𝟙 :=
  ⟨eps_nonneg _,eps_le_one _⟩

private theorem r243_quarter_unit : (𝟘 : QStar) ≤ r242QuarterQ ∧ r242QuarterQ ≤ 𝟙 :=
  ⟨eps_nonneg _,eps_le_one _⟩

private theorem r243_quarter_le_half : r242QuarterQ ≤ r242HalfQ := eps_succ_le TreeN.one

private theorem r243_lambda4_unit : (𝟘 : QStar) ≤ r240LambdaQ4 ∧ r240LambdaQ4 ≤ 𝟙 := by
  rw [← r242_const4]
  exact r242_q_const_bounds TreeN.one

private theorem r243_c6_unit : (𝟘 : QStar) ≤ r242C6 ∧ r242C6 ≤ 𝟙 := by
  unfold r242C6
  refine ⟨r96C_add_nonneg (mul_self_nonneg _) (mul_self_nonneg _),?_⟩
  have hq := TOField.mul_le_mul_of_nonneg_left r243_quarter_unit.1 r243_quarter_unit.2
  rw [mul_one] at hq
  have hh := TOField.mul_le_mul_of_nonneg_left r243_half_unit.1 r243_half_unit.2
  rw [mul_one] at hh
  have he := TOField.add_le_add (TOField.le_trans hq r243_quarter_le_half) hh
  rw [r242_half_twice] at he
  exact he

private theorem r243_q6_second_coeff_unit : (𝟘 : QStar) ≤ r242QuarterQ*(r242HalfQ*r242HalfQ + -(r242QuarterQ*r242QuarterQ)) ∧
    r242QuarterQ*(r242HalfQ*r242HalfQ + -(r242QuarterQ*r242QuarterQ)) ≤ 𝟙 :=
  r243_unit_mul r243_quarter_unit (r243_unit_sub (r243_unit_mul r243_half_unit r243_half_unit).2
    (mul_self_nonneg _) (TOField.mul_le_mul r243_quarter_unit.1 r243_quarter_le_half r243_quarter_unit.1 r243_quarter_le_half))

theorem r243_weighted_bound {a d E : QStar} (ha : 𝟘 ≤ a ∧ a ≤ 𝟙) (hd : 𝟘 ≤ d) (h : d ≤ E) :
    𝟘 ≤ a*d ∧ a*d ≤ E := by
  refine ⟨TOField.mul_nonneg ha.1 hd,?_⟩
  have hh := TOField.mul_le_mul_of_nonneg_right hd ha.2
  rw [one_mul] at hh
  exact TOField.le_trans hh h

private theorem r243_square_interval {x E : QStar} (hl : -E ≤ x) (hu : x ≤ E) : x*x ≤ E*E := by
  cases TOField.le_total x 𝟘 with
  | inl h => exact r96E_sq_le hl h
  | inr h => exact TOField.mul_le_mul h hu h hu

theorem r243_diff_square {a b E : QStar} (ha : 𝟘 ≤ a ∧ a ≤ E) (hb : 𝟘 ≤ b ∧ b ≤ E) :
    (-a+b)*(-a+b) ≤ E*E := by
  apply r243_square_interval
  · have h := TOField.add_le_add (TOField.neg_le_neg ha.2) hb.1
    rw [add_zero] at h
    exact h
  · have h := TOField.add_le_add (TOField.neg_le_neg ha.1) hb.2
    rw [neg_zero,zero_add] at h
    exact h

theorem r243_neg_square {a E : QStar} (h : 𝟘 ≤ a ∧ a ≤ E) : (-a)*(-a) ≤ E*E := by
  rw [neg_mul_neg]
  exact TOField.mul_le_mul h.1 h.2 h.1 h.2

theorem r243_real_square_ofQ {a : QStar} (k : TreeN) (h : a*a ≤ eps (K := QStar) k*eps k) :
    TreeR.ofQ a*TreeR.ofQ a ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rw [← TreeR.ofQ_mul]
  apply TreeR.ofQ_le_ofQ
  have he := TOField.mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) k) (eps_le_one (K := QStar) k)
  rw [mul_one] at he
  exact TOField.le_trans h he

theorem r243_depth_strip_one {k n : TreeN} (h : TreeN.PathLE (TreeN.succ (TreeN.succ k)) (TreeN.succ n)) : TreeN.PathLE k n := by
  have h' : TreeN.PathLE (TreeN.succ k) n := TreeN.le_of_add_le_add_left (k := TreeN.one) h
  exact TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self k)) h'

private theorem r243_depth_strip_two {k n : TreeN} (h : TreeN.PathLE (TreeN.succ (TreeN.succ k)) (TreeN.succ (TreeN.succ n))) : TreeN.PathLE k n :=
  TreeN.le_of_add_le_add_left (k := TreeN.succ TreeN.one) h

theorem r243_binary_zero_child (c : Child (TreeN.succ TreeN.one)) (h : c.idx = TreeN.zero) : c = r96D_c0b := by
  cases c with
  | mk i hi =>
    change i = TreeN.zero at h
    subst h
    rfl

theorem r243_q4_inside_square (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one))) (k : TreeN)
    (hk : TreeN.PathLE k (Word.depth s)) :
    r242Q4Error o (omegaSelectedWordNode TreeN.zero o (appL s [r96D_c0b])) *
      r242Q4Error o (omegaSelectedWordNode TreeN.zero o (appL s [r96D_c0b])) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rw [r242C_q4_inside_error]
  apply r243_real_square_ofQ
  apply r243_diff_square
  · exact r243_weighted_bound (r243_unit_mul r243_half_unit (r243_unit_sub (TOField.le_refl (𝟙 : QStar)) r243_lambda4_unit.1 r243_lambda4_unit.2)) (eps_nonneg _) (eps_le_eps hk)
  · exact r243_weighted_bound r243_lambda4_unit (omegaNoteDecay_nonneg _ _)
      (TOField.le_trans (omegaNoteBranching_decay_le_eps (TreeN.succ TreeN.one) _) (eps_le_eps hk))

theorem r243_q4_outside_square (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) (k : TreeN)
    (hk : TreeN.PathLE k (Word.depth s)) :
    r242Q4Error o (omegaSelectedWordNode TreeN.zero o (appL s [c])) *
      r242Q4Error o (omegaSelectedWordNode TreeN.zero o (appL s [c])) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rw [r242C_q4_outside_error o s c hc]
  apply r243_real_square_ofQ
  exact r243_neg_square (r243_weighted_bound r243_lambda4_unit (eps_nonneg _)
    (eps_le_eps (TreeN.le_trans hk (TreeN.le_of_lt (TreeN.lt_succ_self _)))))

theorem r243_q6_inside_square (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one))) (k : TreeN)
    (hk : TreeN.PathLE k (Word.depth s)) :
    r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL (appL s [r96D_c0b]) [r96D_c0b])) *
      r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL (appL s [r96D_c0b]) [r96D_c0b])) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rw [r242C_q6_inside_error]
  apply r243_real_square_ofQ
  apply r243_diff_square
  · exact r243_weighted_bound (r243_unit_mul r243_c6_unit (r243_unit_sub (TOField.le_refl (𝟙 : QStar)) r243_quarter_unit.1 r243_quarter_unit.2)) (eps_nonneg _) (eps_le_eps hk)
  · exact r243_weighted_bound (r243_unit_mul r243_quarter_unit r243_quarter_unit) (omegaNoteDecay_nonneg _ _)
      (TOField.le_trans (omegaNoteBranching_decay_le_eps (TreeN.succ r241Q6Parameter) _) (eps_le_eps hk))

theorem r243_q6_outside_first_square (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) (k : TreeN)
    (hk : TreeN.PathLE k (Word.depth s)) :
    r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL s [c])) *
      r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL s [c])) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rw [r242C_q6_outside_first_error o s c hc]
  apply r243_real_square_ofQ
  exact r243_neg_square (r243_weighted_bound (r243_unit_mul r243_quarter_unit r243_quarter_unit) (eps_nonneg _)
    (eps_le_eps (TreeN.le_trans hk (TreeN.le_of_lt (TreeN.lt_succ_self _)))))

theorem r243_q6_outside_second_square (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) (k : TreeN)
    (hk : TreeN.PathLE k (Word.depth s)) :
    r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) [r96D_c0b])) *
      r242Q6Error o (omegaSelectedWordNode TreeN.zero o (appL (appL s [c]) [r96D_c0b])) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rw [r242C_q6_outside_second_error o s c hc]
  apply r243_real_square_ofQ
  exact r243_neg_square (r243_weighted_bound r243_q6_second_coeff_unit (eps_nonneg _) (eps_le_eps hk))

theorem r243_q4_return_bound (o : OmegaNode TreeN.zero) (k : TreeN) (w : Word (Child (TreeN.succ TreeN.one)))
    (h : TreeN.PathLE (TreeN.succ (TreeN.succ k)) (Word.depth w)) :
    r242Q4Error o (omegaSelectedWordNode TreeN.zero o w) * r242Q4Error o (omegaSelectedWordNode TreeN.zero o w) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rcases r96E_word_last w with rfl | ⟨s,c,rfl⟩
  · cases h
  · rw [r96E_depth_last] at h
    have hk := r243_depth_strip_one h
    by_cases hc : c.idx = TreeN.zero
    · rw [r243_binary_zero_child c hc]
      exact r243_q4_inside_square o s k hk
    · exact r243_q4_outside_square o s c hc k hk

theorem r243_q6_return_bound (o : OmegaNode TreeN.zero) (k : TreeN) (w : Word (Child (TreeN.succ TreeN.one)))
    (h : TreeN.PathLE (TreeN.succ (TreeN.succ k)) (Word.depth w)) :
    r242Q6Error o (omegaSelectedWordNode TreeN.zero o w) * r242Q6Error o (omegaSelectedWordNode TreeN.zero o w) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rcases r96E_word_last w with rfl | ⟨s,c,rfl⟩
  · cases h
  · rw [r96E_depth_last] at h
    by_cases hc : c.idx = TreeN.zero
    · rw [r243_binary_zero_child c hc]
      rcases r96E_word_last s with rfl | ⟨t,d,rfl⟩
      · cases h with
        | succ_le _ _ h' => cases h'
      · rw [r96E_depth_last] at h
        have hk := r243_depth_strip_two h
        by_cases hd : d.idx = TreeN.zero
        · rw [r243_binary_zero_child d hd]
          exact r243_q6_inside_square o t k hk
        · exact r243_q6_outside_second_square o t d hd k hk
    · exact r243_q6_outside_first_square o s c hc k (r243_depth_strip_one h)

theorem r243_q4_meanSquareNull (o : OmegaNode TreeN.zero) :
    OmegaSelectedRealMeanSquareNull o (TreeN.succ TreeN.one) (r242Q4Error o) := by
  intro k
  refine ⟨TreeN.succ (TreeN.succ k),?_⟩
  intro n hn
  apply omegaRealCylinderPair_square_bound (TreeN.succ TreeN.one) n (natCast_pos (TreeN.zero_lt_succ _))
  intro w hw
  apply r243_q4_return_bound o k w
  rw [omegaSectorWords_depth _ _ _ hw]
  exact hn

theorem r243_q6_meanSquareNull (o : OmegaNode TreeN.zero) :
    OmegaSelectedRealMeanSquareNull o (TreeN.succ TreeN.one) (r242Q6Error o) := by
  intro k
  refine ⟨TreeN.succ (TreeN.succ k),?_⟩
  intro n hn
  apply omegaRealCylinderPair_square_bound (TreeN.succ TreeN.one) n (natCast_pos (TreeN.zero_lt_succ _))
  intro w hw
  apply r243_q6_return_bound o k w
  rw [omegaSectorWords_depth _ _ _ hw]
  exact hn

theorem r243_q4_angleMode (o : OmegaNode TreeN.zero) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r240QuaternaryIndex o) (TreeR.ofQ r240LambdaQ4) (r229Witness o) := by
  have hU := (r96E_P55 o).1.1
  have he := r242_reminimize_of_offset_null o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarCompletion_reminimize o (r240QuaternaryIndex o) (r229Witness o))
    (omegaHaarCompletion_scale o (TreeR.ofQ r240LambdaQ4) (r229Witness o)) r240LambdaQ4 (r243_q4_meanSquareNull o)
  refine ⟨hU,?_⟩
  unfold omegaHaarAngle
  rw [hU,he,omegaHaarCompletion_reminimize_scale,hU]

theorem r243_q6_angleMode (o : OmegaNode TreeN.zero) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o) (TreeR.ofQ r240LambdaQ6) (r240DepthTwoWitness o) := by
  have hU := r240_depth_two_fixed o
  have he := r242_reminimize_of_offset_null o (omegaHaarWitnessBinaryIndex o)
    (omegaHaarCompletion_reminimize o (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o))
    (omegaHaarCompletion_scale o (TreeR.ofQ r240LambdaQ6) (r240DepthTwoWitness o)) (r242QuarterQ*r242QuarterQ) (r243_q6_meanSquareNull o)
  refine ⟨hU,?_⟩
  unfold omegaHaarAngle
  rw [hU,he,omegaHaarCompletion_reminimize_scale,hU]

theorem r243_q4_compression (o : OmegaNode TreeN.zero) :
    omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r240QuaternaryIndex o) (r229Witness o) =
      omegaHaarCompletion_scale o (TreeR.ofQ r240LambdaQ4) (r229Witness o) := (r243_q4_angleMode o).2

theorem r243_q6_compression (o : OmegaNode TreeN.zero) :
    omegaHaarAngle o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o) (r240DepthTwoWitness o) =
      omegaHaarCompletion_scale o (TreeR.ofQ r240LambdaQ6) (r240DepthTwoWitness o) := (r243_q6_angleMode o).2

theorem r243_quaternary_no_positive_period (o : OmegaNode TreeN.zero) (n : TreeN) :
    ¬ (∀ X : R174Vector o, omegaHaarCompletion_responseIterate o (omegaHaarWitnessBinaryIndex o)
      (r240QuaternaryIndex o) (TreeN.succ n) X = X) :=
  r240_quaternary_no_positive_period o (r243_q4_angleMode o) n

theorem r243_senary_three_steps (o : OmegaNode TreeN.zero) (x y : TreeR QStar) :
    omegaHaarCompletion_responseIterate o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)
      (TreeN.succ (TreeN.succ TreeN.one))
      (omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)
        (r240RationalNormalizer r240LambdaQ6) (r240DepthTwoWitness o) x y) =
      omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)
        (r240RationalNormalizer r240LambdaQ6) (r240DepthTwoWitness o) x y :=
  r240_senary_depth_two_three_steps o (r243_q6_angleMode o) x y

abbrev r243SenaryPlane (o : OmegaNode TreeN.zero) :=
  omegaHaarSpectralPlane o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)
    (r240RationalNormalizer r240LambdaQ6) (r240DepthTwoWitness o)

abbrev r243SenaryIter (o : OmegaNode TreeN.zero) :=
  omegaHaarCompletion_responseIterate o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)

local instance r243QDecEq : DecidableEq QStar := fun x y => decEqK x y

theorem r243_senary_normalizes :
    (r240RationalNormalizer r240LambdaQ6*r240RationalNormalizer r240LambdaQ6)*
      ((𝟙 + -TreeR.ofQ r240LambdaQ6)*TreeR.ofQ r240LambdaQ6) = 𝟙 := by
  apply r240_rational_normalizer
  decide +kernel

theorem r243_senary_not_one (o : OmegaNode TreeN.zero) :
    ¬ (∀ x y : TreeR QStar, r243SenaryIter o TreeN.one (r243SenaryPlane o x y) = r243SenaryPlane o x y) := by
  intro h
  have he := (r240_mode_return_iff o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)
    (TreeR.ofQ r240LambdaQ6) (r240RationalNormalizer r240LambdaQ6) (r240DepthTwoWitness o)
    (r243_q6_angleMode o) r243_senary_normalizes (r240_depth_two_nonzero o) TreeN.one).mp h
  rw [r240_power_one] at he
  exact r240_order_three_not_one _ (r240_q6_trace _) he

theorem r243_senary_not_two (o : OmegaNode TreeN.zero) :
    ¬ (∀ x y : TreeR QStar, r243SenaryIter o (TreeN.succ TreeN.one) (r243SenaryPlane o x y) = r243SenaryPlane o x y) := by
  intro h
  have he := (r240_mode_return_iff o (omegaHaarWitnessBinaryIndex o) (r240SenaryDepthTwoIndex o)
    (TreeR.ofQ r240LambdaQ6) (r240RationalNormalizer r240LambdaQ6) (r240DepthTwoWitness o)
    (r243_q6_angleMode o) r243_senary_normalizes (r240_depth_two_nonzero o) (TreeN.succ TreeN.one)).mp h
  rw [r240_power_succ,r240_power_one] at he
  exact r240_order_three_not_two _ (r240_mode_coord_unit _ _ r243_senary_normalizes) (r240_q6_trace _) he

end LocalStar.Rootless
