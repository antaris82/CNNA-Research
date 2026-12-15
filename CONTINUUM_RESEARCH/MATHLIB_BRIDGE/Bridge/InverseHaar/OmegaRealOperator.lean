import Bridge.InverseHaar.OmegaRealEigenbasis
-- CR-dot-1ec095f6936849de88ffe0fa991a4a85 (claim e1bae9600c2f4ca0866ba1129dc4bd3a, blocking child of CL-84): accepted candidate OmegaRealOperator.lean, body verbatim; integrated as comparison module Bridge.InverseHaar.OmegaRealOperator.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open scoped ENNReal InnerProductSpace BigOperators

namespace CNNAComparison.InverseHaar

open LocalStar LocalStar.Rootless LocalStar.Energy

noncomputable section

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

abbrev p96Q (b : TreeN) := TreeN.succ (TreeN.succ b)
abbrev p96Word (b : TreeN) := Word (Child (p96Q b))
abbrev p96Core (b : TreeN) := p96RealMeanFreeCore (p96Q b)

private theorem p96_q_gt (b : TreeN) : 1 < count (p96Q b) := by
  change 1 < count b + 1 + 1
  omega

private theorem p96_inv_le (b : TreeN) (n : ℕ) :
    inverseValue (count (p96Q b)) n ≤ 1 := by
  calc
    _ ≤ inverseValue (count (p96Q b)) 0 := inverseValue_antitone (p96_q_gt b) (Nat.zero_le n)
    _ ≤ 1 := by
      rw [inverseValue,eig,pow_zero,mul_one]
      apply inv_le_one_of_one_le₀
      have h : (2 : ℝ) ≤ (count (p96Q b) : ℝ) := by exact_mod_cast (p96_q_gt b)
      linarith

def p96WordRate (b : TreeN) : p96Word b → ℝ
  | [] => 0
  | _::u => eig (count (p96Q b) : ℝ) (count (Word.depth u))

def p96WordInv (b : TreeN) : p96Word b → ℝ
  | [] => 0
  | _::u => inverseValue (count (p96Q b)) (count (Word.depth u))

def p96AmbientInverse (b : TreeN) : Coeff (p96Word b) →L[ℝ] Coeff (p96Word b) :=
  multiplier (p96WordInv b) 1 zero_le_one (by
    intro w
    cases w with
    | nil => change ‖(0 : ℝ)‖ ≤ 1; rw [norm_zero]; exact zero_le_one
    | cons c u =>
      change ‖inverseValue _ _‖ ≤ 1
      rw [Real.norm_of_nonneg (inverseValue_pos (p96_q_gt b) _).le]
      exact p96_inv_le b _)

def p96CoreInverse (b : TreeN) (p : p96Core b) : p96Core b :=
  ⟨p3coInverseSpectralPot p.val,p3co_inverse_balanced _ p.property.1,by
    change TField.inv (CSR.zero : QStar) * p.val.fn [] = CSR.zero
    rw [p.property.2,CSR.mul_zero]⟩

def p96CoreEnergy (b : TreeN) (p : p96Core b) : p96Core b :=
  ⟨omegaHaarSpectralPot p.val,omegaHaarSpectralPot_balanced _ p.property.1,by
    change (CSR.zero : QStar) * p.val.fn [] = CSR.zero
    exact CSR.zero_mul _⟩

theorem p96_ambient_inverse_native (b : TreeN) (p : p96Core b) :
    p96AmbientInverse b (p96RealMassEmbed _ p.val) = p96RealMassEmbed _ (p96CoreInverse b p).val := by
  ext w
  change p96WordInv b w * p96RealMassEmbed _ p.val w = _
  cases w with
  | nil =>
      simp only [p96WordInv,zero_mul,p96_real_embed_apply,p96MassCoeff]
      change 0 = Real.sqrt (p96RealWeight _ []) * rationalValue ((p96CoreInverse b p).val.fn [])
      rw [(p96CoreInverse b p).property.2,rational_zero,mul_zero]
  | cons c u =>
      exact (p96_real_inverse_word _ (TreeN.zero_lt_succ _) p.val c u).symm

theorem p96_ambient_inverse_invariant (b : TreeN) (x : p96H b) :
    p96AmbientInverse b x.val ∈ p96H b := by
  let S := Submodule.span ℝ (Set.range (fun p : p96Core b => p96RealMassEmbed _ p.val))
  let T := (p96H b).comap (p96AmbientInverse b).toLinearMap
  have hs : S ≤ T := by
    apply Submodule.span_le.2
    rintro _ ⟨p,rfl⟩
    change p96AmbientInverse b (p96RealMassEmbed _ p.val) ∈ p96H b
    rw [p96_ambient_inverse_native]
    exact (p96RealMeanFreeEmbed _ (p96CoreInverse b p)).property
  have ht : IsClosed (T : Set (Coeff (p96Word b))) :=
    isClosed_closure.preimage (p96AmbientInverse b).continuous
  exact S.topologicalClosure_minimal hs ht x.property

def p96Inverse (b : TreeN) : p96H b →L[ℝ] p96H b :=
  ((p96AmbientInverse b).comp (p96H b).subtypeL).codRestrict (p96H b) (p96_ambient_inverse_invariant b)

theorem p96_inverse_native (b : TreeN) (p : p96Core b) :
    p96Inverse b (p96RealMeanFreeEmbed _ p) = p96RealMeanFreeEmbed _ (p96CoreInverse b p) := by
  apply Subtype.ext
  exact p96_ambient_inverse_native b p

theorem p96_root_coord_zero (b : TreeN) (x : p96H b) : x.val [] = 0 := by
  let E := lp.evalCLM ℝ (fun _ : p96Word b => ℝ) 2 []
  let S := Submodule.span ℝ (Set.range (fun p : p96Core b => p96RealMassEmbed _ p.val))
  have hs : S ≤ E.ker := by
    apply Submodule.span_le.2
    rintro _ ⟨p,rfl⟩
    change p96RealMassEmbed _ p.val [] = 0
    rw [p96_real_embed_apply,p96MassCoeff,p.property.2,rational_zero,mul_zero]
  exact S.topologicalClosure_minimal hs E.isClosed_ker x.property

def p96EnergyGraph (b : TreeN) (x y : p96H b) : Prop :=
  ∀ w : p96Word b, y.val w = p96WordRate b w * x.val w

theorem p96_energy_graph_iff_inverse (b : TreeN) (x y : p96H b) :
    p96EnergyGraph b x y ↔ p96Inverse b y = x := by
  constructor
  · intro h
    apply Subtype.ext
    ext w
    change p96WordInv b w * y.val w = x.val w
    cases w with
    | nil => rw [p96WordInv,zero_mul,p96_root_coord_zero b x]
    | cons c u =>
      have hn := ne_of_gt (eig_pos (q := (count (p96Q b) : ℝ)) (by exact_mod_cast p96_q_gt b) (count (Word.depth u)))
      rw [h,p96WordInv,p96WordRate,inverseValue,← mul_assoc,inv_mul_cancel₀ hn,one_mul]
  · intro h w
    have hc := congrArg (fun z : p96H b => z.val w) h
    change p96WordInv b w * y.val w = x.val w at hc
    cases w with
    | nil => rw [p96WordRate,zero_mul,p96_root_coord_zero b y]
    | cons c u =>
      have hn := ne_of_gt (eig_pos (q := (count (p96Q b) : ℝ)) (by exact_mod_cast p96_q_gt b) (count (Word.depth u)))
      rw [← hc,p96WordInv,p96WordRate,inverseValue,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem p96_energy_graph_closed (b : TreeN) : IsClosed {z : p96H b × p96H b | p96EnergyGraph b z.1 z.2} := by
  have he : {z : p96H b × p96H b | p96EnergyGraph b z.1 z.2} =
      {z : p96H b × p96H b | p96Inverse b z.2 = z.1} := by
    ext z
    exact p96_energy_graph_iff_inverse b z.1 z.2
  rw [he]
  exact isClosed_eq ((p96Inverse b).continuous.comp continuous_snd) continuous_fst

theorem p96_energy_graph_native (b : TreeN) (p : p96Core b) :
    p96EnergyGraph b (p96RealMeanFreeEmbed _ p) (p96RealMeanFreeEmbed _ (p96CoreEnergy b p)) := by
  intro w
  change p96RealMassEmbed _ (omegaHaarSpectralPot p.val) w =
    p96WordRate b w * p96RealMassEmbed _ p.val w
  cases w with
  | nil =>
    rw [p96WordRate,zero_mul,p96_real_embed_apply,p96MassCoeff]
    change Real.sqrt (p96RealWeight _ []) * rationalValue ((p96CoreEnergy b p).val.fn []) = 0
    rw [(p96CoreEnergy b p).property.2,rational_zero,mul_zero]
  | cons c u => exact p96_real_spectral_word _ p.val c u

theorem p96_energy_domain_iff (b : TreeN) (x : p96H b) :
    (∃ y, p96EnergyGraph b x y) ↔ x ∈ Set.range (p96Inverse b) := by
  simp only [p96_energy_graph_iff_inverse,Set.mem_range]

theorem p96_inverse_injective (b : TreeN) : Function.Injective (p96Inverse b) := by
  intro x y h
  apply Subtype.ext
  ext w
  have hc := congrArg (fun z : p96H b => z.val w) h
  change p96WordInv b w * x.val w = p96WordInv b w * y.val w at hc
  cases w with
  | nil => rw [p96_root_coord_zero b x,p96_root_coord_zero b y]
  | cons c u => exact mul_left_cancel₀ (ne_of_gt (inverseValue_pos (p96_q_gt b) _)) hc

theorem p96_energy_graph_functional (b : TreeN) (x y z : p96H b) (hy : p96EnergyGraph b x y)
    (hz : p96EnergyGraph b x z) : y = z :=
  p96_inverse_injective b (((p96_energy_graph_iff_inverse b x y).1 hy).trans
    ((p96_energy_graph_iff_inverse b x z).1 hz).symm)

theorem p96_energy_dense_domain (b : TreeN) :
    Dense (Set.range (p96Inverse b)) := by
  let S := (p96Inverse b).range
  let V := Submodule.span ℝ (Set.range (p96RealMeanFreeEmbed (p96Q b)))
  have hS : V ≤ S := by
    apply Submodule.span_le.2
    rintro _ ⟨p,rfl⟩
    exact ⟨p96RealMeanFreeEmbed _ (p96CoreEnergy b p),
      (p96_energy_graph_iff_inverse b _ _).1 (p96_energy_graph_native b p)⟩
  intro x
  apply closure_mono hS
  apply closure_subtype.mpr
  change x.val ∈ closure (Subtype.val '' (V : Set (p96H b)))
  have he : Subtype.val '' (V : Set (p96H b)) = (V.map (p96H b).subtype : Set (Coeff (p96Word b))) := rfl
  rw [he,Submodule.map_span,← Set.range_comp]
  exact x.property


end

end CNNAComparison.InverseHaar
