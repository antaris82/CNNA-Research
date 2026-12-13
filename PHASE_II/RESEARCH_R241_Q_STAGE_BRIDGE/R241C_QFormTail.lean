import RESEARCH_R228_P55_CLASSIFICATION.R228_ParametricCorrection
import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge

set_option maxHeartbeats 10000000

-- R241C (Claude): R228QFormTail for every q-parametric correction stage b
-- (q = b+3), by transfer of the R96C layer mechanics. Covers q = 4 (b = one)
-- and q = 6 (b = succ (succ one)) as special cases.
open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

/-! ## Amplitude bound: Σ A_n(c)² ≤ ε_n · ε_{n+3} for every b -/

private theorem r241C_cert_s0 : polyCheck
    ((((PE.one+PE.one)*(PE.one+(PE.var TreeN.zero)))*(((PE.one+(PE.var TreeN.zero))+(-(PE.one+PE.one)))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))+
      ((PE.one+PE.one)*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))))
    ((PE.one+PE.one)*(((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))) = true := by
  decide +kernel

private theorem r241C_alg_s0 (m u : QStar) :
    ((𝟙+𝟙)*(𝟙+m))*(((𝟙+m)+-(𝟙+𝟙))*(u*u))+(𝟙+𝟙)*(u*u) = (𝟙+𝟙)*((m*m)*(u*u)) :=
  polyCheck_sound (ρ := lookup [m,u]) r241C_cert_s0

private theorem r241C_cert_eight_w : polyCheck
    ((((PE.one+PE.one)+(PE.one+PE.one))+((PE.one+PE.one)+(PE.one+PE.one)))*((PE.one+PE.one)*(((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero))))))
    (((((PE.one+PE.one)+(PE.one+PE.one))*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))*((((PE.one+PE.one)+(PE.one+PE.one))*(PE.var TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))) = true := by
  decide +kernel

private theorem r241C_alg_eight_w (m u : QStar) :
    (((𝟙+𝟙)+(𝟙+𝟙))+((𝟙+𝟙)+(𝟙+𝟙)))*((𝟙+𝟙)*((m*m)*(u*u))) = ((((𝟙+𝟙)+(𝟙+𝟙))*m)*u)*((((𝟙+𝟙)+(𝟙+𝟙))*m)*u) :=
  polyCheck_sound (ρ := lookup [m,u]) r241C_cert_eight_w

private theorem r241C_cert_eight_e : polyCheck
    ((((PE.one+PE.one)+(PE.one+PE.one))+((PE.one+PE.one)+(PE.one+PE.one)))*(PE.var TreeN.zero))
    ((((PE.var TreeN.zero)+(PE.var TreeN.zero))+((PE.var TreeN.zero)+(PE.var TreeN.zero)))+(((PE.var TreeN.zero)+(PE.var TreeN.zero))+((PE.var TreeN.zero)+(PE.var TreeN.zero)))) = true := by
  decide +kernel

private theorem r241C_alg_eight_e (e : QStar) :
    (((𝟙+𝟙)+(𝟙+𝟙))+((𝟙+𝟙)+(𝟙+𝟙)))*e = ((e+e)+(e+e))+((e+e)+(e+e)) :=
  polyCheck_sound (ρ := lookup [e]) r241C_cert_eight_e

theorem r241C_two_pos : (𝟘 : QStar) < 𝟙+𝟙 :=
  TOField.lt_of_lt_of_le zero_lt_one (TOField.le_add_of_nonneg_right zero_le_one)

private theorem r241C_four_pos : (𝟘 : QStar) < (𝟙+𝟙)+(𝟙+𝟙) :=
  TOField.lt_of_lt_of_le r241C_two_pos (TOField.le_add_of_nonneg_right (le_of_lt r241C_two_pos))

private theorem r241C_eight_pos : (𝟘 : QStar) < ((𝟙+𝟙)+(𝟙+𝟙))+((𝟙+𝟙)+(𝟙+𝟙)) :=
  TOField.lt_of_lt_of_le r241C_four_pos (TOField.le_add_of_nonneg_right (le_of_lt r241C_four_pos))

private theorem r241C_eight_eps : (((𝟙+𝟙)+(𝟙+𝟙))+((𝟙+𝟙)+(𝟙+𝟙)))*eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) = 𝟙 := by
  rw [r241C_alg_eight_e,eps_succ_add,eps_succ_add,eps_succ_add,eps_zero]

/-- The zeroth table square sum is bounded by ε₃ = 1/8, uniformly in b. -/
theorem r241C_table0_le (b : TreeN) :
    FinSum.sumC (r228Q b) (fun c => r228QTable b TreeN.zero c*r228QTable b TreeN.zero c) ≤
      eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) := by
  rw [r241_q_table_sq_closed]
  unfold r228QScale
  rw [eps_zero,one_mul]
  have hm : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) := natCast_pos (TreeN.zero_lt_succ _)
  have hx : ((𝟙+𝟙)+(𝟙+𝟙))*natCast (K := QStar) (TreeN.succ (TreeN.succ b)) ≠ 𝟘 :=
    ne_zero_of_pos (mul_pos r241C_four_pos hm)
  have hy : (((𝟙+𝟙)+(𝟙+𝟙))+((𝟙+𝟙)+(𝟙+𝟙)) : QStar) ≠ 𝟘 := ne_zero_of_pos r241C_eight_pos
  have hu := mul_inv_cancel' hx
  generalize inv (((𝟙+𝟙)+(𝟙+𝟙))*natCast (K := QStar) (TreeN.succ (TreeN.succ b))) = u at hu ⊢
  change ((𝟙+𝟙)*(𝟙+natCast (K := QStar) (TreeN.succ (TreeN.succ b))))*
    (((𝟙+natCast (K := QStar) (TreeN.succ (TreeN.succ b)))+-(𝟙+𝟙))*(u*u)) ≤ _
  generalize natCast (K := QStar) (TreeN.succ (TreeN.succ b)) = m at hu ⊢
  have hw : (((𝟙+𝟙)+(𝟙+𝟙))+((𝟙+𝟙)+(𝟙+𝟙)))*((𝟙+𝟙)*((m*m)*(u*u))) = 𝟙 := by
    rw [r241C_alg_eight_w,hu,one_mul]
  have he1 : (𝟙+𝟙)*((m*m)*(u*u)) = 𝟙*inv (((𝟙+𝟙)+(𝟙+𝟙))+((𝟙+𝟙)+(𝟙+𝟙))) := r241_eq_mul_inv hy hw
  have he2 : eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) =
      𝟙*inv (((𝟙+𝟙)+(𝟙+𝟙))+((𝟙+𝟙)+(𝟙+𝟙))) := r241_eq_mul_inv hy r241C_eight_eps
  rw [he2,← he1,← r241C_alg_s0 m u]
  exact TOField.le_add_of_nonneg_right
    (TOField.mul_nonneg (le_of_lt r241C_two_pos) (mul_self_nonneg u))

theorem r241C_ampNorm_le (b n : TreeN) :
    FinSum.sumC (r228Q b) (fun c => r228QAmplitude b n c.idx*r228QAmplitude b n c.idx) ≤
      eps (K := QStar) n*eps (TreeN.succ (TreeN.succ (TreeN.succ n))) := by
  rw [r241_q_amplitude_sq_scale]
  have h3 : eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ n))) =
      eps (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))*eps n :=
    eps_add (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) n
  rw [h3,mul_comm (eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) (eps n),← mul_assoc]
  exact TOField.mul_le_mul_of_nonneg_left
    (TOField.mul_nonneg (eps_nonneg n) (eps_nonneg n)) (r241C_table0_le b)

/-! ## Layer mechanics (transfer of R96C) -/

theorem r241C_weightedPair_blockSum (b : TreeN) (A : Word (Child (r228Q b)) → TreeN → QStar)
    (L : List (Word (Child (r228Q b)))) (p : FinPot (r228Q b)) :
    omegaHaarWeightedPair (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L) p =
      sumL L (fun u => omegaHaarWeightedPair
        (omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode u (A u))) p) := by
  induction L with
  | nil =>
    apply omegaHaarWeightedPair_zero_of_product
    intro w
    exact zero_mul _
  | cons u L ih =>
    change omegaHaarWeightedPair ((omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _))
      (omegaHaarBlockCode u (A u))).add (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)) p = _
    rw [omegaHaarWeightedPair_add_left, ih]
    rfl

theorem r241C_trunc_vanish (b n : TreeN) : VanishFrom (r228QTrunc b n).fn (TreeN.succ n) := by
  induction n with
  | nil =>
    intro w hw
    cases w with
    | nil => exact absurd (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ TreeN.zero) hw) (TreeN.lt_irrefl _)
    | cons c v => exact omegaHaarConstantCodePot_cons _ _ _ c v
  | cons c n ih =>
    cases c
    intro w hw
    change (r228QTrunc b n).fn w + (r228QLayer b n).fn w = 𝟘
    rw [vanishFrom_mono ih (TreeN.le_of_lt (TreeN.lt_succ_self _)) w hw, zero_add]
    apply r241_q_layer_support
    intro he
    rw [he] at hw
    exact TreeN.lt_irrefl _ (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) hw)

theorem r241C_layer_cross (b n : TreeN) (p : FinPot (r228Q b)) (h : VanishFrom p.fn (TreeN.succ n)) :
    (omegaHaarStageForm (TreeN.succ b)).form p (r228QLayer b n) = 𝟘 := by
  have hz : ∀ (r : FinPot (r228Q b)), VanishFrom r.fn (TreeN.succ n) →
      omegaHaarWeightedPair r (r228QLayer b n) = 𝟘 := by
    intro r hr
    apply omegaHaarWeightedPair_zero_of_product
    intro w
    by_cases hd : Word.depth w = TreeN.succ n
    · rw [hr w (by rw [hd]; exact TreeN.le_refl _), zero_mul]
    · rw [r241_q_layer_support b n w hd, mul_zero]
  change omegaHaarWeightedPair p (r228QLayer b n) +
    omegaHaarWeightedPair (omegaHaarSpectralPot p) (r228QLayer b n) = 𝟘
  rw [hz p h, hz _ (omegaHaarSeriesSpectral_vanish p h), add_zero]

private theorem r241C_one_le_q (b : TreeN) : (𝟙 : QStar) ≤ natCast (r228Q b) := by
  change (𝟙 : QStar) ≤ 𝟙 + natCast (TreeN.succ (TreeN.succ b))
  exact TOField.le_add_of_nonneg_right (le_of_lt (natCast_pos (TreeN.zero_lt_succ _)))

theorem r241C_weight_le_one (b n : TreeN) :
    omegaSectorCylinderWeight (r228Q b) n ≤ 𝟙 := by
  have hq : (𝟘 : QStar) < natCast (r228Q b) := natCast_pos (TreeN.zero_lt_succ _)
  have hc : 𝟙 ≤ omegaWordLevelCount (r228Q b) n := by
    induction n with
    | nil => exact TOField.le_refl _
    | cons c n ih =>
      change 𝟙 ≤ natCast (r228Q b) * omegaWordLevelCount (r228Q b) n
      have h := TOField.mul_le_mul (zero_le_one (K := QStar)) (r241C_one_le_q b) (zero_le_one (K := QStar)) ih
      rw [one_mul] at h
      exact h
  have hW := omegaSectorCylinderWeight_nonneg (r228Q b) hq n
  have hpos := omegaCylinderLevelCount_pos (r228Q b) n hq
  have hm : omegaSectorCylinderWeight (r228Q b) n * omegaWordLevelCount (r228Q b) n = 𝟙 :=
    LocalStar.inv_mul_self (ne_zero_of_pos hpos)
  have h := TOField.mul_le_mul_of_nonneg_left hW hc
  rw [mul_one, hm] at h
  exact h

/-- **Layer norm** for every b: sq(L_n) ≤ ε_{n+1}. -/
theorem r241C_layer_sq (b n : TreeN) :
    (omegaHaarStageForm (TreeN.succ b)).sq (r228QLayer b n) ≤ eps (K := QStar) (TreeN.succ n) := by
  let hq : (𝟘 : QStar) < natCast (r228Q b) := natCast_pos (TreeN.zero_lt_succ _)
  let A := fun _ : Word (Child (r228Q b)) => r228QAmplitude b n
  let S := FinSum.sumC (r228Q b) (fun c => r228QAmplitude b n c.idx * r228QAmplitude b n c.idx)
  let W := omegaSectorCylinderWeight (r228Q b) (TreeN.succ n)
  let K := W + (𝟙 + -inv (natCast (r228Q b)))
  have hblock : ∀ u, InL u (r228QLayerWords b n) →
      omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (r228QLayer b n) = W * S := by
    intro u hu
    rw [omegaHaarWeightedPair_block_test hq u (A u) (r228_q_amplitude_balanced b n), r241_q_layer_depth b n u hu]
    apply congrArg (fun x => W * x)
    apply FinSum.sumC_congr
    intro c
    rw [r241_q_layer_coeff b n u hu c]
  have hsplit : (omegaHaarStageForm (TreeN.succ b)).sq (r228QLayer b n) =
      sumL (r228QLayerWords b n) (fun _ => K * S) := by
    change omegaHaarWeightedPair (r228QLayer b n) (r228QLayer b n) +
      omegaHaarFiniteEnergyPair (r228QLayer b n) (r228QLayer b n) = _
    unfold r228QLayer
    rw [r241C_weightedPair_blockSum, omegaHaarFiniteEnergyPair_sum, ← sumL_add]
    apply sumL_congr
    intro u hu
    rw [omegaHaarFiniteEnergyPair_block_test hq u (A u) (r228_q_amplitude_balanced b n)]
    change omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (r228QLayer b n) +
      omegaHaarEnergyRate (r228Q b) (Word.depth u) *
        omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (r228QLayer b n) = _
    rw [hblock u hu, r241_q_layer_depth b n u hu, ← mul_assoc, omegaHaarEnergyRate_weight _ _ hq]
    exact (right_distrib W _ S).symm
  rw [hsplit]
  unfold r228QLayerWords
  rw [FTree.sumL_mapL, omegaSectorWords_sum, omegaWordLevelSum_const, omegaBinaryCylinderLevelCount]
  have hS0 : 𝟘 ≤ S := LocalStar.sumC_nonneg _ _ (fun c => mul_self_nonneg _)
  have hK : K ≤ 𝟙 + 𝟙 := by
    apply add_le_add (r241C_weight_le_one b _)
    have hi : (𝟘 : QStar) ≤ inv (natCast (r228Q b)) := le_of_lt (inv_pos hq)
    have h := add_le_add_left (𝟙 : QStar) (neg_le_neg hi)
    rw [neg_zero, add_zero] at h
    exact h
  have hK0 : 𝟘 ≤ K := r96C_add_nonneg (omegaSectorCylinderWeight_nonneg _ hq _)
    (by
      have h3 : inv (natCast (K := QStar) (r228Q b)) ≤ 𝟙 := by
        have h := TOField.inv_le_inv (zero_lt_one (K := QStar)) (r241C_one_le_q b)
        rw [inv_one] at h
        exact h
      have h := add_le_add_left (𝟙 : QStar) (neg_le_neg h3)
      rw [add_neg_cancel] at h
      exact h)
  have hKS : K * S ≤ (𝟙 + 𝟙) * (eps n * eps (TreeN.succ (TreeN.succ (TreeN.succ n)))) :=
    TOField.mul_le_mul hK0 hK hS0 (r241C_ampNorm_le b n)
  have h2 : (𝟘 : QStar) ≤ natCast (twoPow n) := le_of_lt (natCast_twoPow_pos n)
  refine le_trans (TOField.mul_le_mul_of_nonneg_left h2 hKS) ?_
  have he : natCast (K := QStar) (twoPow n) * ((𝟙 + 𝟙) * (eps n * eps (TreeN.succ (TreeN.succ (TreeN.succ n))))) =
      eps (TreeN.succ (TreeN.succ n)) := by
    rw [mul_left_comm, ← mul_assoc (natCast (twoPow n)), natCast_twoPow_mul_eps, one_mul,
      right_distrib, one_mul, eps_succ_add]
  rw [he]
  exact eps_succ_le _

/-! ## Telescoping (transfer of R96C) -/

theorem r241C_sq_step (b n : TreeN) :
    (omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b (TreeN.succ n)) =
      (omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b n) +
        (omegaHaarStageForm (TreeN.succ b)).sq (r228QLayer b n) := by
  change (omegaHaarStageForm (TreeN.succ b)).sq ((r228QTrunc b n).add (r228QLayer b n)) = _
  rw [(omegaHaarStageForm (TreeN.succ b)).sq_add, r241C_layer_cross b n _ (r241C_trunc_vanish b n),
    add_zero, add_zero]

theorem r241C_nested_pair (b i m : TreeN) :
    (omegaHaarStageForm (TreeN.succ b)).form (r228QTrunc b i) (r228QTrunc b (m+i)) =
      (omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b i) := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    cases c
    change (omegaHaarStageForm (TreeN.succ b)).form (r228QTrunc b i)
      ((r228QTrunc b (m+i)).add (r228QLayer b (m+i))) = _
    rw [(omegaHaarStageForm (TreeN.succ b)).add_right, ih]
    have hi : TreeN.PathLE i (m+i) := by
      rw [TreeN.add_comm m i]
      exact TreeN.le_add i m
    rw [r241C_layer_cross b (m+i) _ (vanishFrom_mono (r241C_trunc_vanish b i) (succ_le_succ' hi)), add_zero]

theorem r241C_difference_sq (b i m : TreeN) :
    (omegaHaarStageForm (TreeN.succ b)).sq ((r228QTrunc b i).sub (r228QTrunc b (m+i))) =
      (omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b (m+i)) +
        -(omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b i) := by
  rw [(omegaHaarStageForm (TreeN.succ b)).sq_sub, r241C_nested_pair b i m, add_neg_cancel, zero_add, add_comm]

theorem r241C_tail (b i m : TreeN) :
    (omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b (m+i)) +
      -(omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b i) ≤ eps i + -eps (m+i) := by
  induction m with
  | nil =>
    change (omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b i) +
      -(omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b i) ≤ eps i + -eps i
    rw [add_neg_cancel, add_neg_cancel]
    exact TOField.le_refl _
  | cons c m ih =>
    cases c
    change (omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b (TreeN.succ (m+i))) +
      -(omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b i) ≤ eps i + -eps (TreeN.succ (m+i))
    rw [r241C_sq_step, add_right_comm ((omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b (m+i)))
      ((omegaHaarStageForm (TreeN.succ b)).sq (r228QLayer b (m+i)))
      (-(omegaHaarStageForm (TreeN.succ b)).sq (r228QTrunc b i))]
    refine le_trans (add_le_add ih (r241C_layer_sq b (m+i))) ?_
    apply le_of_eq
    rw [add_assoc (eps i) (-eps (m+i)) (eps (TreeN.succ (m+i)))]
    have he : -eps (K := QStar) (m+i) + eps (TreeN.succ (m+i)) = -eps (TreeN.succ (m+i)) := by
      rw [← eps_succ_add (m+i), neg_add, add_assoc, neg_add_cancel, add_zero]
    rw [he]

/-- **R228QFormTail for every b**, without any further hypothesis. -/
theorem r241C_q_formTail (b : TreeN) : R228QFormTail b := by
  intro i j hij
  obtain ⟨m,hm⟩ := TreeN.exists_of_le hij
  subst j
  rw [TreeN.add_comm i m, (omegaHaarStageForm (TreeN.succ b)).sq_sub_comm, r241C_difference_sq]
  refine le_trans (r241C_tail b i m) ?_
  have h := add_le_add_left (eps (K := QStar) i) (neg_le_neg (eps_nonneg (K := QStar) (m+i)))
  rw [neg_zero, add_zero] at h
  exact h

/-- Quaternary pair (q = 4, stage index 2). -/
theorem r241C_q4_formTail : R228QFormTail TreeN.one := r241C_q_formTail TreeN.one

/-- Senary pair (q = 6, stage index 4). -/
theorem r241C_q6_formTail : R228QFormTail r241Q6Parameter := r241C_q_formTail r241Q6Parameter

/-- The completed q-parametric stages now exist unconditionally. -/
abbrev r241C_q4_stage (root : OmegaNode TreeN.zero) : OmegaHaarBalancedStage (TreeN.succ TreeN.one) :=
  r228QStage root TreeN.one r241C_q4_formTail

abbrev r241C_q6_stage (root : OmegaNode TreeN.zero) : OmegaHaarBalancedStage (TreeN.succ r241Q6Parameter) :=
  r228QStage root r241Q6Parameter r241C_q6_formTail

end LocalStar.Rootless
