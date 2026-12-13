import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R239_DIHEDRAL_FORMS.R239C_ReflectionNotRotation
import RESEARCH_R240_ROTATION_ORDERS.R240_RotationOrders
import RESEARCH_R240_ROTATION_ORDERS.R240_ModeTransfer
import RESEARCH_R240_ROTATION_ORDERS.R240_ConcretePairs
import RESEARCH_R242_BINARY_RETURN.R242_AncestorInput
import RESEARCH_R243_CONCRETE_MODES.R243_ConcreteModes
import RESEARCH_R247_GLOBAL_ORDER.R247_ResponseOrder
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

abbrev r250PathIter (o : OmegaNode TreeN.zero) (b d : TreeN) (π : R248Word b) :=
  omegaHaarCompletion_responseIterate o (r249Base o b) (r249Deep o b d π)

abbrev r250QuarterPlane (o : OmegaNode TreeN.zero) (b d : TreeN) (π : R248Word b) :=
  omegaHaarSpectralPlane o (r249Base o b) (r249Deep o b d π) (r240RationalNormalizer r240LambdaQ6) (r249Eta o b π)

theorem r250_quarter_angleMode (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (π : R248Word b) (hl : r249Lambda b d (Word.depth π) = r242QuarterQ) :
    OmegaHaarAngleMode o (r249Base o b) (r249Deep o b d π) r247L4 (r249Eta o b π) := by
  have he := r249_eta_angleMode o b d h π
  rw [hl] at he
  exact he

theorem r250_quarter_global_six (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (hl : r249Lambda b d (Word.depth (x::ρ)) = r242QuarterQ)
    (X : R174Vector o) : r250PathIter o b d (x::ρ) r247Six X = X := by
  apply r247_period_six_of_cubic o (r249Base o b) (r249Deep o b d (x::ρ))
  intro Y
  have he := r249C_path_poly o b d h x ρ Y
  change r228AnglePoly o (r249Base o b) (r249Deep o b d (x::ρ))
    (TreeR.ofQ (r249Lambda b d (Word.depth (x::ρ)))) Y = _ at he
  rw [hl] at he
  exact he

theorem r250_quarter_three_steps (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (hl : r249Lambda b d (Word.depth (x::ρ)) = r242QuarterQ)
    (u v : TreeR QStar) : r250PathIter o b d (x::ρ) r247Three (r250QuarterPlane o b d (x::ρ) u v) = r250QuarterPlane o b d (x::ρ) u v :=
  r240_mode_three_steps o _ _ r247L4 _ _ (r250_quarter_angleMode o b d h (x::ρ) hl)
    r243_senary_normalizes (r249_eta_nonzero o b x ρ) (r240_q6_trace _) u v

theorem r250_quarter_not_one (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (hl : r249Lambda b d (Word.depth (x::ρ)) = r242QuarterQ) :
    ¬ (∀ u v : TreeR QStar, r250PathIter o b d (x::ρ) TreeN.one (r250QuarterPlane o b d (x::ρ) u v) = r250QuarterPlane o b d (x::ρ) u v) := by
  intro he
  have hh := (r240_mode_return_iff o (r249Base o b) (r249Deep o b d (x::ρ)) r247L4
    (r240RationalNormalizer r240LambdaQ6) (r249Eta o b (x::ρ)) (r250_quarter_angleMode o b d h (x::ρ) hl)
    r243_senary_normalizes (r249_eta_nonzero o b x ρ) TreeN.one).mp he
  rw [r240_power_one] at hh
  exact r240_order_three_not_one _ (r240_q6_trace _) hh

theorem r250_quarter_not_two (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (hl : r249Lambda b d (Word.depth (x::ρ)) = r242QuarterQ) :
    ¬ (∀ u v : TreeR QStar, r250PathIter o b d (x::ρ) (TreeN.succ TreeN.one) (r250QuarterPlane o b d (x::ρ) u v) = r250QuarterPlane o b d (x::ρ) u v) := by
  intro he
  have hh := (r240_mode_return_iff o (r249Base o b) (r249Deep o b d (x::ρ)) r247L4
    (r240RationalNormalizer r240LambdaQ6) (r249Eta o b (x::ρ)) (r250_quarter_angleMode o b d h (x::ρ) hl)
    r243_senary_normalizes (r249_eta_nonzero o b x ρ) (TreeN.succ TreeN.one)).mp he
  rw [r240_power_succ,r240_power_one] at hh
  exact r240_order_three_not_two _ (r240_mode_coord_unit _ _ r243_senary_normalizes) (r240_q6_trace _) hh

theorem r250_sibling_minus (o : OmegaNode TreeN.zero) (b d : TreeN) (x y : Child (r248Arity b)) (ρ : R248Word b)
    (hxy : x ≠ y) (c : Child (r248Arity b)) :
    OmegaHaarAngleMode o (r249Base o b) (r249Deep o b d (x::ρ)) 𝟘 (r249Eval o b (y::ρ) c) := by
  exact ⟨r249C_block_fixed o b _ _,(r249C_block_disjoint o b d (x::ρ) (y::ρ) (r249Amplitude b c)
    (r249_amp_balanced b c) (r249C_sibling_disjoint o b x y ρ hxy)).1⟩

theorem r250_minus_ne (o : OmegaNode TreeN.zero) (b : TreeN) (w : R248Word b) (c : Child (r248Arity b)) :
    omegaHaarCompletion_neg o (r249Eval o b w c) ≠ r249Eval o b w c := by
  intro he
  have hh := congrArg (omegaHaarCompletion_pair o (r249Eval o b w c)) he
  rw [omegaHaarCompletion_pair_neg_right,r249_eval_unit] at hh
  exact r239C_neg_one_ne_one hh

theorem r250_has_minus (o : OmegaNode TreeN.zero) (b d : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    ∃ U : R174Vector o, OmegaHaarAngleMode o (r249Base o b) (r249Deep o b d (x::ρ)) 𝟘 U ∧ omegaHaarCompletion_neg o U ≠ U := by
  let c0 : Child (r248Arity b) := Child.first (TreeN.zero_lt_succ _)
  let c1 : Child (r248Arity b) := Child.second (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ b)))
  cases Child.decEq x c0 with
  | isTrue hx =>
    have hxy : x ≠ c1 := by rw [hx]; exact Child.first_ne_second _ _
    exact ⟨r249Eval o b (c1::ρ) c0,r250_sibling_minus o b d x c1 ρ hxy c0,r250_minus_ne o b _ c0⟩
  | isFalse hx =>
    exact ⟨r249Eval o b (c0::ρ) c0,r250_sibling_minus o b d x c0 ρ hx c0,r250_minus_ne o b _ c0⟩

theorem r250_quarter_not_three_global (o : OmegaNode TreeN.zero) (b d : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    ¬ (∀ X : R174Vector o, r250PathIter o b d (x::ρ) r247Three X = X) := by
  intro he
  obtain ⟨U,hm,hne⟩ := r250_has_minus o b d x ρ
  exact hne ((r247_three_zero_mode o _ _ U hm).symm.trans (he U))

theorem r250_quarter_not_four_global (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (hl : r249Lambda b d (Word.depth (x::ρ)) = r242QuarterQ) :
    ¬ (∀ X : R174Vector o, r250PathIter o b d (x::ρ) (TreeN.succ r247Three) X = X) := by
  intro he
  apply r250_quarter_not_one o b d h x ρ hl
  intro u v
  have hh := he (r250QuarterPlane o b d (x::ρ) u v)
  change r250PathIter o b d (x::ρ) TreeN.one (r250PathIter o b d (x::ρ) r247Three (r250QuarterPlane o b d (x::ρ) u v)) = _ at hh
  rw [r250_quarter_three_steps o b d h x ρ hl u v] at hh
  exact hh

theorem r250_quarter_not_five_global (o : OmegaNode TreeN.zero) (b d : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) :
    ¬ (∀ X : R174Vector o, r250PathIter o b d (x::ρ) (TreeN.succ (TreeN.succ r247Three)) X = X) := by
  intro he
  obtain ⟨U,hm,hne⟩ := r250_has_minus o b d x ρ
  have h1 : r250PathIter o b d (x::ρ) TreeN.one U = omegaHaarCompletion_neg o U := r247_step_zero_mode o _ _ U hm
  have h3 : r250PathIter o b d (x::ρ) r247Three U = omegaHaarCompletion_neg o U := r247_three_zero_mode o _ _ U hm
  have hneg : r250PathIter o b d (x::ρ) TreeN.one (omegaHaarCompletion_neg o U) = U := by
    change r247I o (r249Base o b) (r249Deep o b d (x::ρ)) TreeN.one (omegaHaarCompletion_neg o U) = U
    rw [r247_iter_neg]
    change omegaHaarCompletion_neg o (r250PathIter o b d (x::ρ) TreeN.one U) = U
    rw [h1,r247_neg_neg]
  have hh := he U
  change r250PathIter o b d (x::ρ) TreeN.one (r250PathIter o b d (x::ρ) TreeN.one (r250PathIter o b d (x::ρ) r247Three U)) = U at hh
  rw [h3,hneg,h1] at hh
  exact hne hh

theorem r250_quarter_exact_six (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (x : Child (r248Arity b)) (ρ : R248Word b) (hl : r249Lambda b d (Word.depth (x::ρ)) = r242QuarterQ) :
    (∀ X : R174Vector o, r250PathIter o b d (x::ρ) r247Six X = X) ∧
    ¬ (∀ X : R174Vector o, r250PathIter o b d (x::ρ) TreeN.one X = X) ∧
    ¬ (∀ X : R174Vector o, r250PathIter o b d (x::ρ) (TreeN.succ TreeN.one) X = X) ∧
    ¬ (∀ X : R174Vector o, r250PathIter o b d (x::ρ) r247Three X = X) ∧
    ¬ (∀ X : R174Vector o, r250PathIter o b d (x::ρ) (TreeN.succ r247Three) X = X) ∧
    ¬ (∀ X : R174Vector o, r250PathIter o b d (x::ρ) (TreeN.succ (TreeN.succ r247Three)) X = X) :=
  ⟨r250_quarter_global_six o b d h x ρ hl,
    fun he => r250_quarter_not_one o b d h x ρ hl (fun u v => he (r250QuarterPlane o b d (x::ρ) u v)),
    fun he => r250_quarter_not_two o b d h x ρ hl (fun u v => he (r250QuarterPlane o b d (x::ρ) u v)),
    r250_quarter_not_three_global o b d x ρ,r250_quarter_not_four_global o b d h x ρ hl,r250_quarter_not_five_global o b d x ρ⟩

end LocalStar.Rootless
