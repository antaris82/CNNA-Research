import ConsolidatedR95.P55TernaryLift
import Rootless_Global.G464HaarSeriesFormWitness
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy FTree Ground PolyId

/-! # R96C – T2: `P55HFormTailBound` (Claude)

Übertragung der G464-Schichtmechanik (binäre Haar-Reihe) auf die ternären Korrekturschichten
`p55H_layerPot`; Schichtnorm über die G449-Blocktests. -/

abbrev r96C_Q : PosForm p55H_ternaryQ := omegaHaarStageForm TreeN.one

theorem r96C_weightedPair_blockSum (A : Word (Child p55H_ternaryQ) → TreeN → QStar)
    (L : List (Word (Child p55H_ternaryQ))) (p : FinPot p55H_ternaryQ) :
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

theorem r96C_layer_depth (n : TreeN) (u : Word (Child p55H_ternaryQ))
    (hu : InL u (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) n))) :
    Word.depth u = n := by
  obtain ⟨u',hu',rfl⟩ := inL_mapL_inv hu
  rw [r95C_binDepth]
  exact omegaSectorWords_depth _ n u' hu'

/-- Träger der Schicht `n`: nur Wörter der Tiefe `n+1`. -/
theorem r96C_layer_support (n : TreeN) (w : Word (Child p55H_ternaryQ))
    (hw : Word.depth w ≠ TreeN.succ n) : (p55H_layerPot n).fn w = 𝟘 := by
  rw [p55H_layerPot_values]
  apply sumL_eq_zero
  intro u hu
  cases w with
  | nil => rfl
  | cons c v =>
    unfold omegaHaarBlockValue
    apply ite_eq_right
    intro hv
    apply hw
    change TreeN.succ (Word.depth v) = TreeN.succ n
    rw [hv, r96C_layer_depth n u hu]

/-- Koeffizient der Schicht `n` an `c::u` für ein Schichtwort `u`. -/
theorem r96C_layer_coeff (n : TreeN) (u : Word (Child p55H_ternaryQ))
    (hu : InL u (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) n)))
    (c : Child p55H_ternaryQ) : (p55H_layerPot n).fn (c::u) = p55H_layerAmplitude n c.idx := by
  rw [p55H_layerPot_values]
  have hn : NodupL (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) n)) :=
    sectorNodupMap _ _ omegaBinaryIntoTernary_injective (omegaSectorWords_nodup _ _)
  have he : sumL (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) n))
      (fun u' => omegaHaarBlockValue u' (p55H_layerAmplitude n) (c::u)) =
      sumL (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) n))
        (fun u' => pt u u' * p55H_layerAmplitude n c.idx) := by
    apply sumL_congr
    intro u' _
    change (if u = u' then p55H_layerAmplitude n c.idx else 𝟘) = _
    by_cases h : u = u'
    · subst u'
      rw [ite_eq_left rfl, pt_self, one_mul]
    · rw [ite_eq_right h, pt_ne (fun e => h e.symm), zero_mul]
  rw [he]
  exact sumL_pt_mem hn hu (fun _ => p55H_layerAmplitude n c.idx)

theorem r96C_trunc_vanish (n : TreeN) : VanishFrom (p55H_trunc n).fn (TreeN.succ n) := by
  induction n with
  | nil =>
    intro w hw
    cases w with
    | nil => exact absurd (TreeN.lt_of_lt_of_le (TreeN.zero_lt_succ TreeN.zero) hw) (TreeN.lt_irrefl _)
    | cons c v => exact omegaHaarConstantCodePot_cons _ _ _ c v
  | cons c n ih =>
    cases c
    intro w hw
    change (p55H_trunc n).fn w + (p55H_layerPot n).fn w = 𝟘
    rw [vanishFrom_mono ih (TreeN.le_of_lt (TreeN.lt_succ_self _)) w hw, zero_add]
    apply r96C_layer_support
    intro he
    rw [he] at hw
    exact TreeN.lt_irrefl _ (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) hw)

theorem r96C_layer_cross (n : TreeN) (p : FinPot p55H_ternaryQ) (h : VanishFrom p.fn (TreeN.succ n)) :
    r96C_Q.form p (p55H_layerPot n) = 𝟘 := by
  have hz : ∀ (r : FinPot p55H_ternaryQ), VanishFrom r.fn (TreeN.succ n) →
      omegaHaarWeightedPair r (p55H_layerPot n) = 𝟘 := by
    intro r hr
    apply omegaHaarWeightedPair_zero_of_product
    intro w
    by_cases hd : Word.depth w = TreeN.succ n
    · rw [hr w (by rw [hd]; exact TreeN.le_refl _), zero_mul]
    · rw [r96C_layer_support n w hd, mul_zero]
  change omegaHaarWeightedPair p (p55H_layerPot n) +
    omegaHaarWeightedPair (omegaHaarSpectralPot p) (p55H_layerPot n) = 𝟘
  rw [hz p h, hz _ (omegaHaarSeriesSpectral_vanish p h), add_zero]

theorem r96C_weight_le_one (n : TreeN) :
    omegaSectorCylinderWeight p55H_ternaryQ n ≤ 𝟙 := by
  have hq : (𝟘 : QStar) < natCast p55H_ternaryQ := natCast_pos (TreeN.zero_lt_succ _)
  have hc : 𝟙 ≤ omegaWordLevelCount p55H_ternaryQ n := by
    induction n with
    | nil => exact TOField.le_refl _
    | cons c n ih =>
      change 𝟙 ≤ natCast p55H_ternaryQ * omegaWordLevelCount p55H_ternaryQ n
      have h3 : (𝟙 : QStar) ≤ natCast p55H_ternaryQ := by
        change (𝟙 : QStar) ≤ 𝟙 + natCast (TreeN.succ TreeN.one)
        exact TOField.le_add_of_nonneg_right (le_of_lt (natCast_pos (TreeN.zero_lt_succ _)))
      have h := TOField.mul_le_mul (zero_le_one (K := QStar)) h3 (zero_le_one (K := QStar)) ih
      rw [one_mul] at h
      exact h
  have hW := omegaSectorCylinderWeight_nonneg p55H_ternaryQ hq n
  have hpos := omegaCylinderLevelCount_pos p55H_ternaryQ n hq
  have hm : omegaSectorCylinderWeight p55H_ternaryQ n * omegaWordLevelCount p55H_ternaryQ n = 𝟙 :=
    LocalStar.inv_mul_self (ne_zero_of_pos hpos)
  have h := TOField.mul_le_mul_of_nonneg_left hW hc
  rw [mul_one, hm] at h
  exact h

theorem r96C_add_nonneg {a b : QStar} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a + b := by
  have h := add_le_add ha hb
  rw [add_zero] at h
  exact h

def r96C_v (i : TreeN) : PE := PE.var i

/-- `8 t² = 6 t² + 2 t²` mit den Amplituden `(t,t,-2t)`. -/
theorem r96C_cert_amp : polyCheck
    ((r96C_v TreeN.zero + r96C_v TreeN.zero + (r96C_v TreeN.zero + r96C_v TreeN.zero) +
      (r96C_v TreeN.zero + r96C_v TreeN.zero + (r96C_v TreeN.zero + r96C_v TreeN.zero))) * r96C_v TreeN.zero)
    ((PE.zero + r96C_v TreeN.zero * r96C_v TreeN.zero + r96C_v TreeN.zero * r96C_v TreeN.zero +
      -(r96C_v TreeN.zero + r96C_v TreeN.zero) * -(r96C_v TreeN.zero + r96C_v TreeN.zero)) +
      (r96C_v TreeN.zero * r96C_v TreeN.zero + r96C_v TreeN.zero * r96C_v TreeN.zero)) = true := by
  decide +kernel

theorem r96C_ampNorm_le (n : TreeN) :
    FinSum.sumC p55H_ternaryQ (fun c => p55H_layerAmplitude n c.idx * p55H_layerAmplitude n c.idx) ≤
      eps (K := QStar) n * eps (TreeN.succ (TreeN.succ (TreeN.succ n))) := by
  let t := eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ n)))
  change (𝟘 : QStar) + t*t + t*t + -(t+t) * -(t+t) ≤ eps n * t
  rw [← eps_succ_add n, ← eps_succ_add (TreeN.succ n), ← eps_succ_add (TreeN.succ (TreeN.succ n))]
  exact TOField.le_trans (TOField.le_add_of_nonneg_right (r96C_add_nonneg (mul_self_nonneg t) (mul_self_nonneg t)))
    (TOField.le_of_eq (polyCheck_sound (ρ := lookup [t]) r96C_cert_amp).symm)

/-- **Schichtnorm.** -/
theorem r96C_layer_sq (n : TreeN) : r96C_Q.sq (p55H_layerPot n) ≤ eps (K := QStar) (TreeN.succ n) := by
  let hq : (𝟘 : QStar) < natCast p55H_ternaryQ := natCast_pos (TreeN.zero_lt_succ _)
  let L := mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) n)
  let A := fun _ : Word (Child p55H_ternaryQ) => p55H_layerAmplitude n
  let S := FinSum.sumC p55H_ternaryQ (fun c => p55H_layerAmplitude n c.idx * p55H_layerAmplitude n c.idx)
  let W := omegaSectorCylinderWeight p55H_ternaryQ (TreeN.succ n)
  let K := W + (𝟙 + -inv (natCast p55H_ternaryQ))
  have hblock : ∀ u, InL u L →
      omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (p55H_layerPot n) = W * S := by
    intro u hu
    rw [omegaHaarWeightedPair_block_test hq u (A u) (p55H_layerAmplitude_balanced n), r96C_layer_depth n u hu]
    apply congrArg (fun x => W * x)
    apply FinSum.sumC_congr
    intro c
    rw [r96C_layer_coeff n u hu c]
  have hsplit : r96C_Q.sq (p55H_layerPot n) = sumL L (fun _ => K * S) := by
    change omegaHaarWeightedPair (p55H_layerPot n) (p55H_layerPot n) +
      omegaHaarFiniteEnergyPair (p55H_layerPot n) (p55H_layerPot n) = _
    unfold p55H_layerPot
    rw [r96C_weightedPair_blockSum, omegaHaarFiniteEnergyPair_sum, ← sumL_add]
    apply sumL_congr
    intro u hu
    rw [omegaHaarFiniteEnergyPair_block_test hq u (A u) (p55H_layerAmplitude_balanced n)]
    change omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (p55H_layerPot n) +
      omegaHaarEnergyRate p55H_ternaryQ (Word.depth u) *
        omegaHaarWeightedPair (omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))) (p55H_layerPot n) = _
    rw [hblock u hu, r96C_layer_depth n u hu, ← mul_assoc, omegaHaarEnergyRate_weight _ _ hq]
    exact (right_distrib W _ S).symm
  rw [hsplit, FTree.sumL_mapL, omegaSectorWords_sum, omegaWordLevelSum_const, omegaBinaryCylinderLevelCount]
  -- 2^n · K · S ≤ 2^n · 2 · (eps n · t) = 2 t = eps(n+2) ≤ eps(n+1)
  have hS0 : 𝟘 ≤ S := by
    let t := eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ n)))
    change (𝟘 : QStar) ≤ 𝟘 + t*t + t*t + -(t+t) * -(t+t)
    rw [zero_add]
    exact r96C_add_nonneg (r96C_add_nonneg (mul_self_nonneg t) (mul_self_nonneg t)) (mul_self_nonneg _)
  have hK : K ≤ 𝟙 + 𝟙 := by
    apply add_le_add (r96C_weight_le_one _)
    have hi : (𝟘 : QStar) ≤ inv (natCast p55H_ternaryQ) := le_of_lt (inv_pos hq)
    have h := add_le_add_left (𝟙 : QStar) (neg_le_neg hi)
    rw [neg_zero, add_zero] at h
    exact h
  have hK0 : 𝟘 ≤ K := r96C_add_nonneg (omegaSectorCylinderWeight_nonneg _ hq _)
    (by
      have h3 : inv (natCast (K := QStar) p55H_ternaryQ) ≤ 𝟙 := by
        have h1 : (𝟙 : QStar) ≤ natCast p55H_ternaryQ := by
          change (𝟙 : QStar) ≤ 𝟙 + natCast (TreeN.succ TreeN.one)
          exact TOField.le_add_of_nonneg_right (le_of_lt (natCast_pos (TreeN.zero_lt_succ _)))
        have h := TOField.inv_le_inv (zero_lt_one (K := QStar)) h1
        rw [inv_one] at h
        exact h
      have h := add_le_add_left (𝟙 : QStar) (neg_le_neg h3)
      rw [add_neg_cancel] at h
      exact h)
  have hKS : K * S ≤ (𝟙 + 𝟙) * (eps n * eps (TreeN.succ (TreeN.succ (TreeN.succ n)))) :=
    TOField.mul_le_mul hK0 hK hS0 (r96C_ampNorm_le n)
  have h2 : (𝟘 : QStar) ≤ natCast (twoPow n) := le_of_lt (natCast_twoPow_pos n)
  refine le_trans (TOField.mul_le_mul_of_nonneg_left h2 hKS) ?_
  have he : natCast (K := QStar) (twoPow n) * ((𝟙 + 𝟙) * (eps n * eps (TreeN.succ (TreeN.succ (TreeN.succ n))))) =
      eps (TreeN.succ (TreeN.succ n)) := by
    rw [mul_left_comm, ← mul_assoc (natCast (twoPow n)), natCast_twoPow_mul_eps, one_mul,
      right_distrib, one_mul, eps_succ_add]
  rw [he]
  exact eps_succ_le _

theorem r96C_sq_step (n : TreeN) :
    r96C_Q.sq (p55H_trunc (TreeN.succ n)) = r96C_Q.sq (p55H_trunc n) + r96C_Q.sq (p55H_layerPot n) := by
  rw [p55H_trunc_step, r96C_Q.sq_add, r96C_layer_cross n _ (r96C_trunc_vanish n), add_zero, add_zero]

theorem r96C_nested_pair (i m : TreeN) :
    r96C_Q.form (p55H_trunc i) (p55H_trunc (m+i)) = r96C_Q.sq (p55H_trunc i) := by
  induction m with
  | nil => rfl
  | cons c m ih =>
    cases c
    change r96C_Q.form (p55H_trunc i) (p55H_trunc (TreeN.succ (m+i))) = _
    rw [p55H_trunc_step, r96C_Q.add_right, ih]
    have hi : TreeN.PathLE i (m+i) := by
      rw [TreeN.add_comm m i]
      exact TreeN.le_add i m
    rw [r96C_layer_cross (m+i) _ (vanishFrom_mono (r96C_trunc_vanish i) (succ_le_succ' hi)), add_zero]

theorem r96C_difference_sq (i m : TreeN) :
    r96C_Q.sq ((p55H_trunc i).sub (p55H_trunc (m+i))) =
      r96C_Q.sq (p55H_trunc (m+i)) + -r96C_Q.sq (p55H_trunc i) := by
  rw [r96C_Q.sq_sub, r96C_nested_pair i m, add_neg_cancel, zero_add, add_comm]

theorem r96C_tail (i m : TreeN) :
    r96C_Q.sq (p55H_trunc (m+i)) + -r96C_Q.sq (p55H_trunc i) ≤ eps i + -eps (m+i) := by
  induction m with
  | nil =>
    change r96C_Q.sq (p55H_trunc i) + -r96C_Q.sq (p55H_trunc i) ≤ eps i + -eps i
    rw [add_neg_cancel, add_neg_cancel]
    exact TOField.le_refl _
  | cons c m ih =>
    cases c
    change r96C_Q.sq (p55H_trunc (TreeN.succ (m+i))) + -r96C_Q.sq (p55H_trunc i) ≤
      eps i + -eps (TreeN.succ (m+i))
    rw [r96C_sq_step, add_right_comm (r96C_Q.sq (p55H_trunc (m+i)))
      (r96C_Q.sq (p55H_layerPot (m+i))) (-r96C_Q.sq (p55H_trunc i))]
    refine le_trans (add_le_add ih (r96C_layer_sq (m+i))) ?_
    apply le_of_eq
    rw [add_assoc (eps i) (-eps (m+i)) (eps (TreeN.succ (m+i)))]
    have he : -eps (K := QStar) (m+i) + eps (TreeN.succ (m+i)) = -eps (TreeN.succ (m+i)) := by
      rw [← eps_succ_add (m+i), neg_add, add_assoc, neg_add_cancel, add_zero]
    rw [he]

/-- **T2.** Die Formnorm-Schwanzschranke gilt ohne Voraussetzung. -/
theorem r96C_formTailBound : P55HFormTailBound := by
  intro i j hij
  obtain ⟨m,hm⟩ := TreeN.exists_of_le hij
  subst j
  rw [TreeN.add_comm i m, r96C_Q.sq_sub_comm, r96C_difference_sq]
  refine le_trans (r96C_tail i m) ?_
  have h := add_le_add_left (eps (K := QStar) i) (neg_le_neg (eps_nonneg (K := QStar) (m+i)))
  rw [neg_zero, add_zero] at h
  exact h

/-- Die ternäre Stufe `p55H_stage` ohne Zusatzannahme. -/
abbrev r96C_stage : OmegaHaarBalancedStage TreeN.one := p55H_stage r96C_formTailBound


-- (f D)(f D) = (f f)(D D)
theorem r96D_cert_sq : polyCheck ((r96C_v TreeN.zero * r96C_v TreeN.one) * (r96C_v TreeN.zero * r96C_v TreeN.one))
    ((r96C_v TreeN.zero * r96C_v TreeN.zero) * (r96C_v TreeN.one * r96C_v TreeN.one)) = true := by decide +kernel

-- f, E, D;  rein binär
theorem r96D_cert_bin : polyCheck
    (PE.one * (PE.one + -(r96C_v TreeN.one + r96C_v TreeN.one)) + PE.one + -(PE.zero + PE.one) +
      -(PE.one * (PE.one + -(r96C_v TreeN.zero + r96C_v TreeN.zero)) + PE.one + -(PE.zero + PE.one)) +
      -(r96C_v TreeN.zero + (r96C_v TreeN.zero + -r96C_v TreeN.one + -(PE.one * r96C_v TreeN.one) +
        r96C_v TreeN.zero * r96C_v r95C_i2)))
    (-(r96C_v TreeN.zero * r96C_v r95C_i2)) = true := by decide +kernel

-- f, E, D;  Austritt
theorem r96D_cert_exit : polyCheck
    (PE.one * (PE.one + -(r96C_v TreeN.one + r96C_v TreeN.one)) + PE.one + -(PE.zero + PE.one) +
      -(PE.one * (PE.one + -(r96C_v TreeN.zero + r96C_v TreeN.zero)) + PE.one + -(PE.zero + PE.one)) +
      -(r96C_v TreeN.zero + (r96C_v TreeN.zero + -(r96C_v TreeN.one + r96C_v TreeN.one) +
        r96C_v TreeN.zero * r96C_v r95C_i2)))
    (-(r96C_v TreeN.zero * r96C_v r95C_i2)) = true := by decide +kernel

/-! ## R96D – T7: ternäre Spur des binären Zeugen (Claude) -/

def r96D_c0b : Child (TreeN.succ TreeN.one) := Child.first (TreeN.zero_lt_succ _)
def r96D_c0t : Child p55H_ternaryQ := Child.first (TreeN.zero_lt_succ _)
abbrev r96D_two : Child p55H_ternaryQ := Child.last UnitChild.only (TreeN.succ TreeN.one)

/-- Wortzerlegung (R96-Kandidat von ChatGPT, unverändert übernommen). -/
theorem r96D_word_split (w : Word (Child p55H_ternaryQ)) :
    (∃ u : Word (Child (TreeN.succ TreeN.one)), w = omegaBinaryIntoTernary u) ∨
    (∃ t : Word (Child p55H_ternaryQ),
       ∃ u : Word (Child (TreeN.succ TreeN.one)),
         w = appL t (r96D_two :: omegaBinaryIntoTernary u)) := by
  induction w with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons c w ih =>
    cases ih with
    | inl h =>
      obtain ⟨u, hu⟩ := h
      cases Child.decomp UnitChild.only c with
      | old y he =>
        exact Or.inl ⟨y :: u, by rw [he, hu]; rfl⟩
      | new he =>
        exact Or.inr ⟨[], u, by rw [he, hu]; rfl⟩
    | inr h =>
      obtain ⟨t, u, hu⟩ := h
      exact Or.inr ⟨c :: t, u, by rw [hu]; rfl⟩

theorem r96D_wordOmega_bin (u : Word (Child (TreeN.succ TreeN.one))) :
    ArityEmbedding.wordOmega (omegaBinaryIntoTernary u) = ArityEmbedding.wordOmega u := by
  induction u with
  | nil => rfl
  | cons c u ih => exact congrArg (List.cons c.idx) ih

theorem r96D_bin_appL (u : Word (Child (TreeN.succ TreeN.one))) :
    omegaBinaryIntoTernary (appL u [r96D_c0b]) = appL (omegaBinaryIntoTernary u) [r96D_c0t] := by
  induction u with
  | nil => rfl
  | cons c u ih => exact congrArg (List.cons _) ih

theorem r96D_decay1 (k : TreeN) : omegaNoteDecay TreeN.one k = eps (K := QStar) k := by
  induction k with
  | nil => exact (eps_zero (K := QStar)).symm
  | cons c k ih =>
    cases c
    change omegaNoteChildValue TreeN.one (omegaNoteDecay TreeN.one k) = eps (TreeN.succ k)
    rw [ih]
    unfold omegaNoteChildValue omegaNoteArity
    have h2 : natCast (K := QStar) (TreeN.succ TreeN.one) * eps (TreeN.succ k) = eps k := by
      change (𝟙 + (𝟙 + 𝟘)) * eps (K := QStar) (TreeN.succ k) = _
      rw [add_zero, right_distrib, one_mul, eps_succ_add]
    rw [← h2, ← mul_assoc, LocalStar.inv_mul_self (natCast_succ_ne_zero (K := QStar) TreeN.one), one_mul]

theorem r96D_depth_c0 (u : Word (Child (TreeN.succ TreeN.one))) :
    Word.depth (appL u [r96D_c0b]) = TreeN.succ (Word.depth u) := by
  rw [WordAlg.depth_appL, show Word.depth ([r96D_c0b] : Word (Child (TreeN.succ TreeN.one))) = TreeN.one from rfl,
    TreeN.add_comm (Word.depth u) TreeN.one]
  rfl

theorem r96D_scan_exit : ∀ (x y : Word (Child p55H_ternaryQ)),
    omegaSectorScan (TreeN.succ TreeN.one) (ArityEmbedding.wordOmega (appL x (r96D_two :: y))) =
      (false, (omegaSectorScan (TreeN.succ TreeN.one) (ArityEmbedding.wordOmega y)).2) := by
  intro x
  induction x with
  | nil =>
    intro y
    exact omegaSectorScan_exit (TreeN.succ TreeN.one) (TreeN.succ TreeN.one) _ (TreeN.lt_irrefl _)
  | cons d x ih =>
    intro y
    change omegaSectorScan (TreeN.succ TreeN.one) (d.idx :: ArityEmbedding.wordOmega (appL x (r96D_two :: y))) = _
    rw [omegaSectorScan_frozen _ _ _ (by rw [ih y]), ih y]

/-- Wert des binären Zeugen auf rein binären Wörtern unter `c0`. -/
theorem r96D_W_bin (o : OmegaNode TreeN.zero) (u : Word (Child (TreeN.succ TreeN.one))) :
    omegaHaarWitnessBinaryPotential o
        (omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) (omegaBinaryIntoTernary u)) =
      TreeR.ofQ (omegaNoteSectorProfile TreeN.one (TreeN.succ (Word.depth u)) 𝟙 + 𝟙) := by
  have hn : omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) (omegaBinaryIntoTernary u) =
      omegaSelectedWordNode TreeN.zero o (appL u [r96D_c0b]) := by
    rw [omegaSelectedWordNode_appL]
    unfold omegaSelectedWordNode
    rw [r96D_wordOmega_bin]
    rfl
  rw [hn, omegaHaarWitnessBinary_suffix]
  rfl

/-- Wert des binären Zeugen auf Austrittswörtern unter `c0`: konstant hinter dem Buchstaben 2. -/
theorem r96D_W_exit (o : OmegaNode TreeN.zero) (t : Word (Child p55H_ternaryQ))
    (u : Word (Child (TreeN.succ TreeN.one))) :
    omegaHaarWitnessBinaryPotential o
        (omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero)
          (appL t (r96D_two :: omegaBinaryIntoTernary u))) =
      TreeR.ofQ (omegaNoteSectorProfile TreeN.one (TreeN.succ (Word.depth u)) 𝟙 + 𝟙) := by
  let w' := appL (appL t (r96D_two :: omegaBinaryIntoTernary u)) [r96D_c0t]
  have hn : omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero)
      (appL t (r96D_two :: omegaBinaryIntoTernary u)) = omegaDescend TreeN.zero o (ArityEmbedding.wordOmega w') := by
    change _ = omegaSelectedWordNode TreeN.zero o
      (appL (appL t (r96D_two :: omegaBinaryIntoTernary u)) [r96D_c0t])
    rw [omegaSelectedWordNode_appL TreeN.zero o (appL t (r96D_two :: omegaBinaryIntoTernary u)) [r96D_c0t]]
    rfl
  have hw' : w' = appL t (r96D_two :: omegaBinaryIntoTernary (appL u [r96D_c0b])) := by
    change appL (appL t (r96D_two :: omegaBinaryIntoTernary u)) [r96D_c0t] = _
    rw [appL_assoc, r96D_bin_appL]
    rfl
  have hscan : (omegaSectorScan (TreeN.succ TreeN.one) (ArityEmbedding.wordOmega w')).2 = TreeN.succ (Word.depth u) := by
    rw [hw', r96D_scan_exit, r96D_wordOmega_bin, omegaSectorScan_selected, r96D_depth_c0]
  have hfirst : omegaSectorFirst (ArityEmbedding.wordOmega w') = TreeN.zero :=
    (omegaSectorFirst_wordOmega_suffix (appL t (r96D_two :: omegaBinaryIntoTernary u)) [] r96D_c0t).trans rfl
  rw [hn, omegaHaarWitnessBinary_formula]
  dsimp only
  rw [omegaShiftedHaarMode_descend, hscan, hfirst]
  have ha : omegaFiniteSectorAmplitudeExtend TreeN.zero omegaHaarWitnessBinaryAmplitude TreeN.zero = 𝟙 :=
    (congrFun (omegaFiniteSectorAmplitudeTable_extend TreeN.zero omegaHaarWitnessBinaryAmplitude) r96D_c0b).trans
      (ite_eq_left rfl)
  rw [ha]

theorem r96D_W_root (o : OmegaNode TreeN.zero) :
    omegaHaarWitnessBinaryPotential o o = TreeR.ofQ (𝟘 + 𝟙) := by
  rw [omegaHaarWitnessBinary_formula]
  dsimp only
  rw [omegaShiftedHaarMode_root]

theorem r96D_input_eq (o v : OmegaNode TreeN.zero) :
    p55C_ternaryInput o v =
      (omegaHaarWitnessBinaryPotential o v + -omegaHaarWitnessBinaryPotential o o) +
        -(omegaHaarWitnessBinaryPotential o (omegaStep TreeN.zero o TreeN.zero) +
          -omegaHaarWitnessBinaryPotential o o) := by
  change (omegaHaarNamedEnergyCompletion_pinned o (omegaHaarBinarySpectralVector o)).potential v +
    -(omegaHaarNamedEnergyCompletion_pinned o (omegaHaarBinarySpectralVector o)).potential
      (omegaStep TreeN.zero o TreeN.zero) = _
  rw [p55G_binaryVector_pinned]

theorem r96D_c0_node (o : OmegaNode TreeN.zero) :
    omegaStep TreeN.zero o TreeN.zero =
      omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) (omegaBinaryIntoTernary []) := rfl

theorem r96D_eps_one :
    eps (K := QStar) (TreeN.succ (Word.depth ([] : Word (Child (TreeN.succ TreeN.one))))) =
      eps (TreeN.succ (TreeN.succ TreeN.zero)) + eps (TreeN.succ (TreeN.succ TreeN.zero)) :=
  (eps_succ_add (TreeN.succ TreeN.zero)).symm

/-- Abschluss der Spur-Schranke aus einer exakten rationalen Fehlerdarstellung. -/
theorem r96D_sq_bound (a b c s f D : QStar)
    (he : a + -b + -(c + -b) + -s = -(f * D)) (hf : f * f ≤ 𝟙) :
    (TreeR.ofQ a + -TreeR.ofQ b + -(TreeR.ofQ c + -TreeR.ofQ b) + -TreeR.ofQ s) *
      (TreeR.ofQ a + -TreeR.ofQ b + -(TreeR.ofQ c + -TreeR.ofQ b) + -TreeR.ofQ s) ≤
      TreeR.ofQ D * TreeR.ofQ D := by
  simp only [← TreeR.ofQ_neg, ← TreeR.ofQ_add, ← TreeR.ofQ_mul]
  rw [he]
  apply TreeR.ofQ_le_ofQ
  have hc : f * D * (f * D) = (f * f) * (D * D) := polyCheck_sound (ρ := lookup [f, D]) r96D_cert_sq
  rw [neg_mul_neg, hc]
  have h := TOField.mul_le_mul_of_nonneg_right (mul_self_nonneg D) hf
  rw [one_mul] at h
  exact h

/-- **T7.** Geometrische Spurschranke der ternären Eingangsfunktion gegen `r96C_stage`. -/
theorem r96D_ternary_hbound (o : OmegaNode TreeN.zero) :
    ∀ w : Word (Child (TreeN.succ (TreeN.succ TreeN.one))),
      (p55C_ternaryInput o
        (omegaSelectedWordNode TreeN.zero (omegaHaarWitnessTernaryIndex o).root w) +
        -omegaHaarStagePotential (omegaHaarWitnessTernaryIndex o).root TreeN.one r96C_stage
          (omegaSelectedWordNode TreeN.zero (omegaHaarWitnessTernaryIndex o).root w)) *
      (p55C_ternaryInput o
        (omegaSelectedWordNode TreeN.zero (omegaHaarWitnessTernaryIndex o).root w) +
        -omegaHaarStagePotential (omegaHaarWitnessTernaryIndex o).root TreeN.one r96C_stage
          (omegaSelectedWordNode TreeN.zero (omegaHaarWitnessTernaryIndex o).root w)) ≤
      TreeR.ofQ (omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth w)) *
        TreeR.ofQ (omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth w)) := by
  intro w
  have hf : eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) * eps (TreeN.succ (TreeN.succ TreeN.zero)) ≤ 𝟙 := by
    have h1 := eps_le_one (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero))
    have h := TOField.mul_le_mul (eps_nonneg _) h1 (eps_nonneg _) h1
    rw [one_mul] at h
    exact h
  change (p55C_ternaryInput o (omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) w) +
      -omegaHaarStagePotential (omegaStep TreeN.zero o TreeN.zero) TreeN.one (p55H_stage r96C_formTailBound)
        (omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) w)) *
    (p55C_ternaryInput o (omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) w) +
      -omegaHaarStagePotential (omegaStep TreeN.zero o TreeN.zero) TreeN.one (p55H_stage r96C_formTailBound)
        (omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) w)) ≤ _
  rw [r96D_input_eq]
  rcases r96D_word_split w with ⟨u, rfl⟩ | ⟨t, u, rfl⟩
  · rw [r95C_stage_pureBinary, r96D_W_bin, r96D_W_root, r96D_c0_node o, r96D_W_bin]
    apply r96D_sq_bound _ _ _ _ _ _ _ hf
    unfold omegaNoteSectorProfile
    rw [r96D_decay1, r96D_decay1, omegaNoteDecay_zero, ← eps_succ_add (TreeN.succ (Word.depth u)), r96D_eps_one]
    exact polyCheck_sound (ρ := lookup [eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)),
      eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth u))),
      omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (omegaBinaryIntoTernary u))]) r96D_cert_bin
  · rw [r95C_stage_exit r96C_formTailBound _ r96D_two rfl, r96D_W_exit, r96D_W_root, r96D_c0_node o, r96D_W_bin]
    apply r96D_sq_bound _ _ _ _ _ _ _ hf
    unfold omegaNoteSectorProfile
    rw [r96D_decay1, r96D_decay1, ← eps_succ_add (TreeN.succ (Word.depth u)), r96D_eps_one]
    exact polyCheck_sound (ρ := lookup [eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)),
      eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth u))),
      omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (appL t (r96D_two :: omegaBinaryIntoTernary u)))]) r96D_cert_exit

/-- **T7, Abschluss.** Die ternäre Sektorstufe von `U` ist die explizite Stufe `r96C_stage`. -/
theorem r96D_sectorStage (o : OmegaNode TreeN.zero) :
    omegaHaarCompletion_sectorStage o (omegaHaarWitnessTernaryIndex o) (omegaHaarBinarySpectralVector o) =
      r96C_stage :=
  p55C_ternarySectorStage_eq_of_geometricSquareBound o r96C_stage (r96D_ternary_hbound o)


-- Wurzelwort: f + -f + -(f + -f) + -(0 + g) = -g
theorem r96E_cert_root : polyCheck
    (r96C_v TreeN.zero + -r96C_v TreeN.zero + -(r96C_v TreeN.zero + -r96C_v TreeN.zero) +
      -(PE.zero + r96C_v TreeN.one))
    (-r96C_v TreeN.one) = true := by decide +kernel

-- Zweig 0 (f = g+g eingesetzt):  Variablen f(0) g(1) E(2) D(3)
theorem r96E_cert_bin : polyCheck
    ((r96C_v TreeN.one + r96C_v TreeN.one) + ((r96C_v TreeN.one + r96C_v TreeN.one) +
        -r96C_v r95C_i2 + -(PE.one * r96C_v r95C_i2) + (r96C_v TreeN.one + r96C_v TreeN.one) * r96C_v r95C_i3) +
      -(r96C_v TreeN.one + r96C_v TreeN.one) +
      -((r96C_v TreeN.one + r96C_v TreeN.one) + -(r96C_v TreeN.one + r96C_v TreeN.one)) +
      -(r96C_v TreeN.one * (PE.one + -(r96C_v r95C_i2 + r96C_v r95C_i2)) + r96C_v TreeN.one))
    (-(r96C_v r95C_i2 + r96C_v r95C_i2) +
      ((r96C_v TreeN.one + r96C_v TreeN.one) * r96C_v r95C_i2 +
        (r96C_v TreeN.one + r96C_v TreeN.one) * r96C_v r95C_i3)) = true := by decide +kernel

-- (E+E)·8g = 2gE + 2g·4E + 3·2gE
theorem r96E_cert_eight : polyCheck
    ((r96C_v r95C_i2 + r96C_v r95C_i2) *
      (r96C_v TreeN.one + r96C_v TreeN.one + (r96C_v TreeN.one + r96C_v TreeN.one) +
        (r96C_v TreeN.one + r96C_v TreeN.one + (r96C_v TreeN.one + r96C_v TreeN.one))))
    (((r96C_v TreeN.one + r96C_v TreeN.one) * r96C_v r95C_i2 +
        (r96C_v TreeN.one + r96C_v TreeN.one) *
          (r96C_v r95C_i2 + r96C_v r95C_i2 + (r96C_v r95C_i2 + r96C_v r95C_i2))) +
      ((r96C_v TreeN.one + r96C_v TreeN.one) * r96C_v r95C_i2 +
        (r96C_v TreeN.one + r96C_v TreeN.one) * r96C_v r95C_i2 +
        (r96C_v TreeN.one + r96C_v TreeN.one) * r96C_v r95C_i2)) = true := by decide +kernel

-- Zweig 1:  Variablen f(0) g(1) E(2)
theorem r96E_cert_out : polyCheck
    (r96C_v TreeN.zero + -r96C_v TreeN.zero +
      -(r96C_v TreeN.zero + -r96C_v TreeN.zero) +
      -(-r96C_v TreeN.one * (PE.one + -(r96C_v r95C_i2 + r96C_v r95C_i2)) + r96C_v TreeN.one))
    (-((r96C_v TreeN.one + r96C_v TreeN.one) * r96C_v r95C_i2)) = true := by decide +kernel

/-! ## R96E – T8: binäre geometrische Schätzung und P55 (Claude) -/


theorem r96E_binaryInput_eq (o v : OmegaNode TreeN.zero) :
    p55F_binaryInput o v = (omegaHaarStagePotential (omegaStep TreeN.zero o TreeN.zero) TreeN.one (p55H_stage r96C_formTailBound) v + -omegaHaarStagePotential (omegaStep TreeN.zero o TreeN.zero) TreeN.one (p55H_stage r96C_formTailBound) o) + -(omegaHaarStagePotential (omegaStep TreeN.zero o TreeN.zero) TreeN.one (p55H_stage r96C_formTailBound) o + -omegaHaarStagePotential (omegaStep TreeN.zero o TreeN.zero) TreeN.one (p55H_stage r96C_formTailBound) o) := by
  unfold p55F_binaryInput
  rw [omegaHaarCompletion_reminimize_pinned, r96D_sectorStage]
  rfl

theorem r96E_o_exterior (o : OmegaNode TreeN.zero) :
    omegaHaarStagePotential (omegaStep TreeN.zero o TreeN.zero) TreeN.one (p55H_stage r96C_formTailBound) o = TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero))) :=
  r95C_stage_exterior r96C_formTailBound _ o (omega_not_inCone_child_parent TreeN.zero o TreeN.zero)

theorem r96E_word_last {α : Type} : ∀ w : Word α, w = [] ∨ ∃ s c, w = appL s [c] := by
  intro w
  induction w with
  | nil => exact Or.inl rfl
  | cons d w ih =>
    cases ih with
    | inl h => exact Or.inr ⟨[], d, by rw [h]; rfl⟩
    | inr h =>
      obtain ⟨s, c, hs⟩ := h
      exact Or.inr ⟨d :: s, c, by rw [hs]; rfl⟩

theorem r96E_depth_last (s : Word (Child (TreeN.succ TreeN.one))) (c : Child (TreeN.succ TreeN.one)) :
    Word.depth (appL s [c]) = TreeN.succ (Word.depth s) := by
  rw [WordAlg.depth_appL, show Word.depth ([c] : Word (Child (TreeN.succ TreeN.one))) = TreeN.one from rfl,
    TreeN.add_comm (Word.depth s) TreeN.one]
  rfl

theorem r96E_node_bin (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one))) :
    omegaSelectedWordNode TreeN.zero o (appL s [r96D_c0b]) =
      omegaSelectedWordNode TreeN.zero (omegaStep TreeN.zero o TreeN.zero) (omegaBinaryIntoTernary s) := by
  rw [omegaSelectedWordNode_appL]
  unfold omegaSelectedWordNode
  rw [r96D_wordOmega_bin]
  rfl

theorem r96E_node_out (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) :
    ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero o TreeN.zero) (omegaSelectedWordNode TreeN.zero o (appL s [c])) := by
  intro h
  let c0 : Child (TreeN.succ TreeN.one) := r96D_c0b
  change OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero o [c0])
    (omegaSelectedWordNode TreeN.zero o (appL s [c])) at h
  obtain ⟨t,ht⟩ := (omegaSelectedCone_iff_suffix TreeN.zero o [c0] (appL s [c])).mp h
  have he : ([c] : Word (Child (TreeN.succ TreeN.one))) = [c0] := by
    cases omegaHaarAppL_split s t [c] [c0] ht with
    | inl h => exact omegaHaarSuffix_same_depth [c] [c0] rfl h
    | inr h => exact (omegaHaarSuffix_same_depth [c0] [c] rfl h).symm
  exact hc (congrArg Child.idx (List.cons.inj he).1)

theorem r96E_target (o : OmegaNode TreeN.zero) (s : Word (Child (TreeN.succ TreeN.one)))
    (c : Child (TreeN.succ TreeN.one)) :
    omegaHaarStagePotential o TreeN.zero (p55E_binaryTarget o) (omegaSelectedWordNode TreeN.zero o (appL s [c])) =
      TreeR.ofQ (omegaNoteSectorProfile TreeN.one (TreeN.succ (Word.depth s))
        (omegaFiniteSectorAmplitudeExtend TreeN.zero p55E_binaryAmplitude c.idx) + p55E_lambdaQ) := by
  rw [p55E_binaryTarget_potential]
  dsimp only
  rw [omegaShiftedHaarMode_selected, omegaSectorFirst_wordOmega_suffix s [] c, r96E_depth_last]
  rfl

theorem r96E_amp_zero :
    omegaFiniteSectorAmplitudeExtend TreeN.zero p55E_binaryAmplitude TreeN.zero = p55E_lambdaQ := by
  unfold omegaFiniteSectorAmplitudeExtend
  rw [dite_eq_left (TreeN.zero_lt_succ _)]
  exact ite_eq_left rfl

theorem r96E_amp_other (c : Child (TreeN.succ TreeN.one)) (hc : c.idx ≠ TreeN.zero) :
    omegaFiniteSectorAmplitudeExtend TreeN.zero p55E_binaryAmplitude c.idx = -p55E_lambdaQ := by
  unfold omegaFiniteSectorAmplitudeExtend
  exact (dite_eq_left c.lt).trans (ite_eq_right hc)

theorem r96E_sq_le {e B : QStar} (hlo : -B ≤ e) (hhi : e ≤ 𝟘) : e * e ≤ B * B := by
  have h0 : 𝟘 ≤ -e := by
    have h := neg_le_neg hhi
    rw [neg_zero] at h
    exact h
  have h1 : -e ≤ B := by
    have h := neg_le_neg hlo
    rw [neg_neg] at h
    exact h
  have h := TOField.mul_le_mul h0 h1 h0 h1
  rw [neg_mul_neg] at h
  exact h

theorem r96E_bound (a b t B e : QStar) (he : a + -b + -(b + -b) + -t = e) (hlo : -B ≤ e) (hhi : e ≤ 𝟘) :
    (TreeR.ofQ a + -TreeR.ofQ b + -(TreeR.ofQ b + -TreeR.ofQ b) + -TreeR.ofQ t) *
      (TreeR.ofQ a + -TreeR.ofQ b + -(TreeR.ofQ b + -TreeR.ofQ b) + -TreeR.ofQ t) ≤
      TreeR.ofQ B * TreeR.ofQ B := by
  simp only [← TreeR.ofQ_neg, ← TreeR.ofQ_add, ← TreeR.ofQ_mul]
  rw [he]
  exact TreeR.ofQ_le_ofQ (r96E_sq_le hlo hhi)

theorem r96E_nonneg_add {a b : QStar} (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) : 𝟘 ≤ a + b := r96C_add_nonneg ha hb

theorem r96E_le_of_sub {x y : QStar} (h : 𝟘 ≤ y + -x) : x ≤ y := TOField.le_of_sub_nonneg h


/-- `(g+g)E + (g+g)D ≤ E + E` für `g = 1/8`, `D ≤ 4E`. -/
theorem r96E_upper (g E D : QStar) (hg0 : 𝟘 ≤ g) (hE : 𝟘 ≤ E) (hD : D ≤ E + E + (E + E))
    (h8 : g + g + (g + g) + (g + g + (g + g)) = 𝟙 := by
      rw [eps_succ_add, eps_succ_add, eps_succ_add]; exact eps_zero) :
    -(E + E) + ((g + g) * E + (g + g) * D) ≤ 𝟘 := by
  have hDm := TOField.mul_le_mul_of_nonneg_left (r96E_nonneg_add hg0 hg0) hD
  have hid : (E + E) * (g + g + (g + g) + (g + g + (g + g))) =
      ((g + g) * E + (g + g) * (E + E + (E + E))) + ((g + g) * E + (g + g) * E + (g + g) * E) :=
    polyCheck_sound (ρ := lookup [𝟘, g, E, D]) r96E_cert_eight
  rw [h8, mul_one] at hid
  have hsum : (g + g) * E + (g + g) * D ≤ E + E :=
    TOField.le_trans (add_le_add_left _ hDm)
      (TOField.le_trans (TOField.le_add_of_nonneg_right
        (r96E_nonneg_add (r96E_nonneg_add (TOField.mul_nonneg (r96E_nonneg_add hg0 hg0) hE)
          (TOField.mul_nonneg (r96E_nonneg_add hg0 hg0) hE)) (TOField.mul_nonneg (r96E_nonneg_add hg0 hg0) hE)))
        (TOField.le_of_eq hid.symm))
  have h := add_le_add_left (-(E + E)) hsum
  rw [neg_add_cancel] at h
  exact h

/-- **T8** (über `Word (Child 2)` in der Schreibweise `succ one`). -/
theorem r96E_binaryEstimate_aux (o : OmegaNode TreeN.zero) (w : Word (Child (TreeN.succ TreeN.one))) :
    (p55F_binaryInput o (omegaSelectedWordNode TreeN.zero o w) +
      -omegaHaarStagePotential o TreeN.zero (p55E_binaryTarget o)
        (omegaSelectedWordNode TreeN.zero o w)) *
    (p55F_binaryInput o (omegaSelectedWordNode TreeN.zero o w) +
      -omegaHaarStagePotential o TreeN.zero (p55E_binaryTarget o)
        (omegaSelectedWordNode TreeN.zero o w)) ≤
    TreeR.ofQ (omegaNoteDecay TreeN.one (Word.depth w)) *
      TreeR.ofQ (omegaNoteDecay TreeN.one (Word.depth w)) := by
  have hg0 : 𝟘 ≤ eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) := eps_nonneg _
  have hg1 : eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) ≤ 𝟙 := eps_le_one _
  rw [r96E_binaryInput_eq, r96E_o_exterior]
  rcases r96E_word_last w with rfl | ⟨s, c, rfl⟩
  · -- Wurzelwort
    have ht : omegaHaarStagePotential o TreeN.zero (p55E_binaryTarget o)
        (omegaSelectedWordNode TreeN.zero o ([] : Word (Child (TreeN.succ TreeN.one)))) =
        TreeR.ofQ (𝟘 + p55E_lambdaQ) := by
      rw [p55E_binaryTarget_potential]
      dsimp only
      rw [show omegaSelectedWordNode TreeN.zero o ([] : Word (Child (TreeN.succ TreeN.one))) = o from rfl,
        omegaShiftedHaarMode_root]
    rw [ht, show omegaSelectedWordNode TreeN.zero o ([] : Word (Child (TreeN.succ TreeN.one))) = o from rfl,
      r96E_o_exterior]
    apply r96E_bound _ _ _ _ (-eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
    · exact polyCheck_sound (ρ := lookup [eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)),
        eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))]) r96E_cert_root
    · exact TOField.neg_le_neg hg1
    · have h := TOField.neg_le_neg hg0
      rw [neg_zero] at h
      exact h
  · rw [r96E_target, r96E_depth_last, r96D_decay1]
    by_cases hc : c.idx = TreeN.zero
    · -- Zweig 0: im Kegel von c0, rein binär
      have hcc : c = r96D_c0b := by
        cases c with
        | mk i hi =>
          change i = TreeN.zero at hc
          subst hc
          rfl
      subst hcc
      rw [r96E_node_bin, r95C_stage_pureBinary r96C_formTailBound,
        show r96D_c0b.idx = TreeN.zero from rfl, r96E_amp_zero]
      unfold omegaNoteSectorProfile
      rw [r96D_decay1, omegaNoteDecay_zero, ← eps_succ_add (TreeN.succ (Word.depth s))]
      have hE : 𝟘 ≤ eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth s))) := eps_nonneg _
      have hD0 : 𝟘 ≤ omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (omegaBinaryIntoTernary s)) :=
        omegaNoteDecay_nonneg _ _
      have hD : omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (omegaBinaryIntoTernary s)) ≤
          eps (TreeN.succ (TreeN.succ (Word.depth s))) + eps (TreeN.succ (TreeN.succ (Word.depth s))) +
            (eps (TreeN.succ (TreeN.succ (Word.depth s))) + eps (TreeN.succ (TreeN.succ (Word.depth s)))) := by
        rw [r95C_binDepth]
        have h := omegaNoteBranching_decay_le_eps TreeN.one (Word.depth s)
        rw [← eps_succ_add (Word.depth s), ← eps_succ_add (TreeN.succ (Word.depth s))] at h
        exact h
      apply r96E_bound _ _ _ _
        (-(eps (TreeN.succ (TreeN.succ (Word.depth s))) + eps (TreeN.succ (TreeN.succ (Word.depth s)))) +
          ((eps (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + eps (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) *
              eps (TreeN.succ (TreeN.succ (Word.depth s))) +
            (eps (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + eps (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) *
              omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (omegaBinaryIntoTernary s))))
      · rw [← eps_succ_add (TreeN.succ (TreeN.succ TreeN.zero))]
        exact polyCheck_sound (ρ := lookup [𝟘, eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))),
          eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth s))),
          omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (omegaBinaryIntoTernary s))]) r96E_cert_bin
      · exact TOField.le_add_of_nonneg_right
          (r96E_nonneg_add (TOField.mul_nonneg (r96E_nonneg_add hg0 hg0) hE)
            (TOField.mul_nonneg (r96E_nonneg_add hg0 hg0) hD0))
      · exact r96E_upper _ _ _ hg0 hE hD
    · -- Zweig 1: außerhalb des Kegels von c0
      rw [r95C_stage_exterior r96C_formTailBound _ _ (r96E_node_out o s c hc), r96E_amp_other c hc]
      unfold omegaNoteSectorProfile
      rw [r96D_decay1, ← eps_succ_add (TreeN.succ (Word.depth s))]
      have hE : 𝟘 ≤ eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth s))) := eps_nonneg _
      apply r96E_bound _ _ _ _
        (-((eps (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))) + eps (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))) *
          eps (TreeN.succ (TreeN.succ (Word.depth s)))))
      · exact polyCheck_sound (ρ := lookup [eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)),
          eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))),
          eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth s)))]) r96E_cert_out
      · apply TOField.neg_le_neg
        have h := TOField.mul_le_mul (r96E_nonneg_add hg0 hg0) (add_le_add hg1 hg1) hE (TOField.le_refl _)
        refine TOField.le_trans h (TOField.le_of_eq ?_)
        rw [right_distrib, one_mul]
      · have h := TOField.neg_le_neg (TOField.mul_nonneg (r96E_nonneg_add hg0 hg0) hE)
        rw [neg_zero] at h
        exact h

/-- **T8.** `P55BinaryGeometricEstimate` ohne Zusatzannahme. -/
theorem r96E_binaryEstimate (o : OmegaNode TreeN.zero) : P55BinaryGeometricEstimate o :=
  fun w => r96E_binaryEstimate_aux o w

/-- **P55.** Die binäre Spektralmode ist eine Winkelmode zum Eigenwert `1/8` – ohne Zusatzannahme. -/
theorem r96E_P55_angleMode (o : OmegaNode TreeN.zero) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
      omegaHaarBinarySpectralLambda (omegaHaarBinarySpectralVector o) :=
  r93C_mode_of_geometricEstimate o (r96E_binaryEstimate o)


/-- **P55 / H-B19.** Existenz einer nichttrivialen G571-Winkeleigenmode mit dem konkreten
G575-Vektor zum Eigenwert `1/8`: kernelgeprüft, ohne Zusatzannahme. -/
theorem r96E_P55 (o : OmegaNode TreeN.zero) :
    OmegaHaarAngleMode o (omegaHaarWitnessBinaryIndex o) (omegaHaarWitnessTernaryIndex o)
        omegaHaarBinarySpectralLambda (omegaHaarBinarySpectralVector o) ∧
      omegaHaarBinarySpectralVector o ≠ omegaHaarCompletion_zero o :=
  ⟨r96E_P55_angleMode o, omegaHaarBinarySpectralVector_nonzero o⟩

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r96C_weightedPair_blockSum
#print axioms LocalStar.Rootless.r96C_layer_support
#print axioms LocalStar.Rootless.r96C_layer_coeff
#print axioms LocalStar.Rootless.r96C_trunc_vanish
#print axioms LocalStar.Rootless.r96C_layer_cross
#print axioms LocalStar.Rootless.r96C_weight_le_one
#print axioms LocalStar.Rootless.r96C_ampNorm_le
#print axioms LocalStar.Rootless.r96C_layer_sq
#print axioms LocalStar.Rootless.r96C_sq_step
#print axioms LocalStar.Rootless.r96C_nested_pair
#print axioms LocalStar.Rootless.r96C_difference_sq
#print axioms LocalStar.Rootless.r96C_tail
#print axioms LocalStar.Rootless.r96C_formTailBound
#print axioms LocalStar.Rootless.r96C_stage
#print axioms LocalStar.Rootless.r96D_word_split
#print axioms LocalStar.Rootless.r96D_wordOmega_bin
#print axioms LocalStar.Rootless.r96D_bin_appL
#print axioms LocalStar.Rootless.r96D_decay1
#print axioms LocalStar.Rootless.r96D_depth_c0
#print axioms LocalStar.Rootless.r96D_scan_exit
#print axioms LocalStar.Rootless.r96D_W_bin
#print axioms LocalStar.Rootless.r96D_W_exit
#print axioms LocalStar.Rootless.r96D_W_root
#print axioms LocalStar.Rootless.r96D_input_eq
#print axioms LocalStar.Rootless.r96D_sq_bound
#print axioms LocalStar.Rootless.r96D_ternary_hbound
#print axioms LocalStar.Rootless.r96D_sectorStage
#print axioms LocalStar.Rootless.r96E_binaryInput_eq
#print axioms LocalStar.Rootless.r96E_o_exterior
#print axioms LocalStar.Rootless.r96E_node_bin
#print axioms LocalStar.Rootless.r96E_node_out
#print axioms LocalStar.Rootless.r96E_target
#print axioms LocalStar.Rootless.r96E_amp_zero
#print axioms LocalStar.Rootless.r96E_amp_other
#print axioms LocalStar.Rootless.r96E_sq_le
#print axioms LocalStar.Rootless.r96E_bound
#print axioms LocalStar.Rootless.r96E_upper
#print axioms LocalStar.Rootless.r96E_binaryEstimate_aux
#print axioms LocalStar.Rootless.r96E_binaryEstimate
#print axioms LocalStar.Rootless.r96E_P55_angleMode
#print axioms LocalStar.Rootless.r96E_P55
