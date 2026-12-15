import Bridge.RealEvaluation
import Phase3_0117.WordBudget
import Phase3_0006.ChainHilbert
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
-- CL-21b (claim 44dac1bdd2244cda8200375a9dc7ba6f): accepted candidate StableWordBudget.lean, body verbatim; integrated as comparison module Bridge.StableWordBudget.StableWordBudget.
-- No import line was renamed; all other lines are unchanged.

open scoped InnerProductSpace
open LocalStar LocalStar.Rootless Energy

namespace CNNAComparison
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem budget_kernel_zero (E : Submodule ℝ V)
    (W R : V →L[ℝ] V) (J : E →ₗ[ℝ] E)
    (hW : ∀ v, ‖W v‖ = ‖v‖) (hR : ∀ v u, ⟪W v,u⟫_ℝ = ⟪v,R u⟫_ℝ)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (hJ2 : ∀ v, J (J v) = -v)
    (ε : ℝ) (hε : 0 ≤ ε) (hε2 : ε ^ 2 < 2)
    (ha : ∀ v : E, ‖W (v : V) - (J v : V)‖ ≤ ε * ‖v‖)
    (x : E) (hk : W (x : V) = R (x : V)) : x = 0 := by
    have hc : ⟪W (x : V), (J x : V)⟫_ℝ = ⟪W (J x : V), (x : V)⟫_ℝ := by
        rw [hR (J x : V), ← hk, real_inner_comm]
    have hn₁ := ha x
    have hn₂ := ha (J x)
    rw [hJ2, Submodule.coe_neg, sub_neg_eq_add, hJ] at hn₂
    have hb₁ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg x))).2 hn₁
    have hb₂ := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg x))).2 hn₂
    have hnJ : ‖(J x : V)‖ = ‖(x : V)‖ := hJ x
    rw [norm_sub_sq_real, hW, hnJ, hc] at hb₁
    rw [norm_add_sq_real, hW, hnJ] at hb₂
    by_contra hne
    have hp : 0 < ‖x‖ := norm_pos_iff.mpr hne
    have hmul := mul_lt_mul_of_pos_right hε2 (pow_pos hp 2)
    change 0 < ‖(x : V)‖ at hp
    change ε ^ 2 * ‖(x : V)‖ ^ 2 < 2 * ‖(x : V)‖ ^ 2 at hmul
    change _ ≤ (ε * ‖(x : V)‖) ^ 2 at hb₁ hb₂
    rw [mul_pow] at hb₁ hb₂
    linarith

theorem stable_word_skew_rank (E : Submodule ℝ V) (W R : V →L[ℝ] V)
    [Module.Finite ℝ (LinearMap.range (W - R).toLinearMap)]
    (J : E →ₗ[ℝ] E) (hW : ∀ v, ‖W v‖ = ‖v‖)
    (hR : ∀ v u, ⟪W v,u⟫_ℝ = ⟪v,R u⟫_ℝ)
    (hJ : ∀ v, ‖J v‖ = ‖v‖) (hJ2 : ∀ v, J (J v) = -v)
    (ε : ℝ) (hε : 0 ≤ ε) (hε2 : ε ^ 2 < 2)
    (ha : ∀ v : E, ‖W (v : V) - (J v : V)‖ ≤ ε * ‖v‖) :
    Module.finrank ℝ E ≤ Module.finrank ℝ (LinearMap.range (W - R).toLinearMap) := by
    let F := (W - R).toLinearMap.rangeRestrict.comp E.subtype
    apply LinearMap.finrank_le_finrank_of_injective (f := F)
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot] 
    intro x y he
    have h : W ((x - y : E) : V) = R ((x - y : E) : V) := by
        have h0 := congrArg Subtype.val (map_sub F x y)
        rw [he, sub_self, Submodule.coe_zero] at h0
        exact sub_eq_zero.mp h0
    exact sub_eq_zero.mp (budget_kernel_zero E W R J hW hR hJ hJ2 ε hε hε2 ha (x-y) h)

variable {o : OmegaNode TreeN.zero}
local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "B" => omegaHaarCompletion_pair o
local notation "wEval" => fun w => r181ResponseEval o (p3dkPrimitiveWordExpr w)

structure WordBudgetRealization (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) : Prop where
  rangeSubmodule : ∃ D : Submodule ℝ V, (D : Set V) = Set.range ρ
  dense : DenseRange ρ
  pair : ∀ x y, realValue (B x y) = ⟪ρ x, ρ y⟫_ℝ
  word : ∀ x, W (ρ x) = ρ (wEval w x)
  reversal : ∀ x, R (ρ x) = ρ (wEval (p3dnReverseWord w) x)

theorem word_budget_real_support (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R) :
    ∃ S : Submodule ℝ V, Module.Finite ℝ S ∧
      Module.finrank ℝ S ≤ w.length * (w.length - 1) ∧
      LinearMap.range (W-R).toLinearMap ≤ S := by
    classical
    obtain ⟨ds, hd, hx⟩ := p3cont_word_reverse_support o w
    obtain ⟨D, hD⟩ := h.rangeSubmodule
    let F := (ds.map ρ).toFinset
    let S := Submodule.span ℝ (F : Set V)
    have hSD : S ≤ D := by
        apply Submodule.span_le.mpr
        intro z hz
        change z ∈ F at hz
        rcases List.mem_map.mp (List.mem_toFinset.mp hz) with ⟨d, _, rfl⟩
        rw [hD]
        exact Set.mem_range_self _
    have hρ (x : H) : ρ x ∈ D := by
        change ρ x ∈ (D : Set V)
        rw [hD]
        exact Set.mem_range_self _
    have hcore (x : H) : (W - R) (ρ x) ∈ S := by
        let z := (W - R) (ρ x)
        have hz : z ∈ D := by
            change W (ρ x) - R (ρ x) ∈ D
            rw [h.word, h.reversal]
            exact D.sub_mem (hρ _) (hρ _)
        let v := z - S.starProjection z
        have hv : v ∈ Sᗮ := S.sub_starProjection_mem_orthogonal z
        have hvD : v ∈ D := D.sub_mem hz (hSD (S.starProjection_apply_mem z))
        have hvR : v ∈ Set.range ρ := by rw [← hD]; exact hvD
        obtain ⟨y, hy⟩ := hvR
        have hy0 (d : H) (hm : d ∈ ds) : B y d = 𝟘 := by
            have hdS : ρ d ∈ S := Submodule.subset_span
              (List.mem_toFinset.mpr (List.mem_map.mpr ⟨d, hm, rfl⟩))
            have he := (Submodule.mem_orthogonal' S v).mp hv (ρ d) hdS
            apply real_injective
            rw [real_zero, h.pair, hy]
            exact he
        have hpair := congrArg realValue (hx x y hy0)
        rw [h.pair, h.pair, hy, ← h.word, ← h.reversal] at hpair
        have hzv : ⟪v, z⟫_ℝ = 0 := by
            change ⟪v, W (ρ x) - R (ρ x)⟫_ℝ = 0
            rw [inner_sub_right, hpair, sub_self]
        have hvp : ⟪v, S.starProjection z⟫_ℝ = 0 :=
            (Submodule.mem_orthogonal' S v).mp hv _ (S.starProjection_apply_mem z)
        have hvv : ⟪v, v⟫_ℝ = 0 := by
            change ⟪v, z - S.starProjection z⟫_ℝ = 0
            rw [inner_sub_right, hzv, hvp, sub_zero]
        have he : z = S.starProjection z := sub_eq_zero.mp (inner_self_eq_zero.mp hvv)
        rw [show (W-R) (ρ x) = z from rfl, he]
        exact S.starProjection_apply_mem z
    have hlen : ds.length = w.length * (w.length - 1) := by
        have len {α : Type} (l : List α) : count (Word.depth l) = l.length := by
            induction l with
            | nil => rfl
            | cons a l ih => change count (Word.depth l) + 1 = l.length + 1; rw [ih]
        cases w with
        | nil =>
            rw [← len ds, hd]
            rfl
        | cons a w =>
            change Word.depth ds = p3contSwapBudget (UnitChild.only :: Word.depth w) +
              p3contSwapBudget (UnitChild.only :: Word.depth w) at hd
            rw [← len ds, hd, p3cont_swap_budget_twice, count_mul, len]
            change w.length * (count (Word.depth w) + 1) = _
            rw [len]
            change w.length * (w.length + 1) = (w.length + 1) * (w.length + 1 - 1)
            rw [Nat.add_sub_cancel, Nat.mul_comm]
    refine ⟨S, inferInstance, ?_, ?_⟩
    · exact (finrank_span_finset_le_card F).trans ((List.toFinset_card_le _).trans
        (by rw [List.length_map, hlen]))
    · have hcl : IsClosed ((W - R) ⁻¹' (S : Set V)) :=
        (Submodule.closed_of_finiteDimensional S).preimage (W-R).continuous
      have hh := hcl.closure_subset_iff.mpr (show Set.range ρ ⊆ _ from by
          rintro _ ⟨x, rfl⟩
          exact hcore x)
      rw [h.dense.closure_eq] at hh
      rintro _ ⟨x, rfl⟩
      exact hh (Set.mem_univ x)

theorem word_budget_real_adjoint (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R) :
    ∀ x y, ⟪W x,y⟫_ℝ = ⟪x,R y⟫_ℝ := by
    intro x y
    have cp : ∀ a : V, Continuous (fun z : V => ⟪a,z⟫_ℝ) :=
        fun a => continuous_inner.comp (continuous_const.prodMk continuous_id)
    have cq : ∀ a : V, Continuous (fun z : V => ⟪z,a⟫_ℝ) :=
        fun a => continuous_inner.comp (continuous_id.prodMk continuous_const)
    apply congrFun (h.dense.equalizer ((cq y).comp W.continuous) (cq (R y)) ?_) x
    funext a
    apply congrFun (h.dense.equalizer (cp (W (ρ a))) ((cp (ρ a)).comp R.continuous) ?_) y
    funext b
    change ⟪W (ρ a),ρ b⟫_ℝ = ⟪ρ a,R (ρ b)⟫_ℝ
    rw [h.word, h.reversal, ← h.pair, ← h.pair, p3dn_word_pair_inverse]

theorem word_budget_real_isometry (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R) :
    ∀ x, ‖W x‖ = ‖x‖ := by
    intro x
    apply congrFun (h.dense.equalizer (continuous_norm.comp W.continuous) continuous_norm ?_) x
    funext a
    change ‖W (ρ a)‖ = ‖ρ a‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      h.word, ← h.pair, ← h.pair, p3dk_primitive_word_pair]

private def bankIndex {k : ℕ} (i : Fin (2*k) × Bool) : ℕ :=
    2*i.1.val + (if i.2 then 1 else 0)

private theorem bankIndex_injective (k : ℕ) :
    Function.Injective (bankIndex (k := k)) := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    cases a <;> cases b
    · change 2*i.val = 2*j.val at h
      exact Prod.ext (Fin.ext (show i.val = j.val by omega)) rfl
    · change 2*i.val = 2*j.val+1 at h
      omega
    · change 2*i.val+1 = 2*j.val at h
      omega
    · change 2*i.val+1 = 2*j.val+1 at h
      exact Prod.ext (Fin.ext (show i.val = j.val by omega)) rfl

def wordBudgetUnit (ρ : H → V) (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
    (k : ℕ) (i : Fin (2*k) × Bool) : V :=
    ρ (p3fUnitIncrement o b (c::σ) (path (bankIndex i)))

theorem wordBudgetUnits_orthonormal (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R)
    (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b) (k : ℕ) :
    Orthonormal ℝ (wordBudgetUnit ρ b c σ k) := by
    rw [orthonormal_iff_ite]
    intro i j
    unfold wordBudgetUnit
    rw [← h.pair]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl, p3f_unit_increment_self, real_one]
    · have hpath : path (bankIndex i) ≠ path (bankIndex j) := by
          intro he
          have hh := congrArg count he
          rw [count_path, count_path] at hh
          exact hij (bankIndex_injective k hh)
      rw [ite_eq_right hij, p3f_unit_increment_pair_distinct o b _ _ _ hpath, real_zero]

def wordBudgetBank (ρ : H → V) (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
    (k : ℕ) : Submodule ℝ V :=
    Submodule.span ℝ (Set.range (wordBudgetUnit ρ b c σ k))

theorem wordBudgetBank_dimension (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R)
    (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b) (k : ℕ) :
    Module.finrank ℝ (wordBudgetBank ρ b c σ k) = 4*k := by
    unfold wordBudgetBank
    rw [finrank_span_eq_card (wordBudgetUnits_orthonormal ρ w W R h b c σ k).linearIndependent,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    omega

private def coordQuarter (k : ℕ) :
    EuclideanSpace ℝ (Fin (2*k) × Bool) →ₗ[ℝ] EuclideanSpace ℝ (Fin (2*k) × Bool) where
  toFun x := WithLp.toLp 2 (fun i => if i.2 then -x (i.1,false) else x (i.1,true))
  map_add' x y := by
    ext ⟨i,a⟩
    cases a <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      PiLp.add_apply, neg_add]
  map_smul' a x := by
    ext ⟨i,j⟩
    cases j <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      RingHom.id_apply, PiLp.smul_apply, smul_neg]

private theorem coordQuarter_apply (k : ℕ) (x : EuclideanSpace ℝ (Fin (2*k) × Bool))
    (i : Fin (2*k)) (a : Bool) :
    coordQuarter k x (i,a) = if a then -x (i,false) else x (i,true) := rfl

private theorem coordQuarter_sq (k : ℕ) (x : EuclideanSpace ℝ (Fin (2*k) × Bool)) :
    coordQuarter k (coordQuarter k x) = -x := by
    ext ⟨i,a⟩
    cases a <;> simp only [coordQuarter_apply, Bool.false_eq_true, ite_false, ite_true,
      PiLp.neg_apply]

private theorem coordQuarter_norm (k : ℕ) (x : EuclideanSpace ℝ (Fin (2*k) × Bool)) :
    ‖coordQuarter k x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Fintype.sum_bool, coordQuarter_apply, Bool.false_eq_true, ite_false, ite_true]
    ring

private def budgetBasis (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R)
    (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b) (k : ℕ) :
    OrthonormalBasis (Fin (2*k) × Bool) ℝ (wordBudgetBank ρ b c σ k) := by
    classical
    let u := wordBudgetUnit ρ b c σ k
    let e := Module.Basis.span (wordBudgetUnits_orthonormal ρ w W R h b c σ k).linearIndependent
    apply e.toOrthonormalBasis
    rw [orthonormal_iff_ite]
    intro i j
    change ⟪(e i : V), (e j : V)⟫_ℝ = _
    rw [Module.Basis.span_apply, Module.Basis.span_apply]
    exact (orthonormal_iff_ite.mp (wordBudgetUnits_orthonormal ρ w W R h b c σ k)) i j

def wordBudgetQuarter (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R)
    (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b) (k : ℕ) :
    wordBudgetBank ρ b c σ k →ₗ[ℝ] wordBudgetBank ρ b c σ k :=
    let Rb := (budgetBasis ρ w W R h b c σ k).repr
    Rb.symm.toLinearEquiv.toLinearMap.comp ((coordQuarter k).comp Rb.toLinearEquiv.toLinearMap)

theorem wordBudgetQuarter_square (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R)
    (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b) (k : ℕ)
    (x : wordBudgetBank ρ b c σ k) :
    wordBudgetQuarter ρ w W R h b c σ k (wordBudgetQuarter ρ w W R h b c σ k x) = -x := by
    unfold wordBudgetQuarter
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    rw [LinearIsometryEquiv.apply_symm_apply, coordQuarter_sq, map_neg, LinearIsometryEquiv.symm_apply_apply]

theorem wordBudgetQuarter_norm (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R)
    (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b) (k : ℕ)
    (x : wordBudgetBank ρ b c σ k) :
    ‖wordBudgetQuarter ρ w W R h b c σ k x‖ = ‖x‖ := by
    unfold wordBudgetQuarter
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    rw [LinearIsometryEquiv.norm_map, coordQuarter_norm, LinearIsometryEquiv.norm_map]

def wordBudgetCoordinates (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R)
    (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b) (k : ℕ) :=
    (budgetBasis ρ w W R h b c σ k).repr

theorem wordBudgetQuarter_coordinates (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R)
    (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b) (k : ℕ)
    (x : wordBudgetBank ρ b c σ k) (i : Fin (2*k)) (j : Bool) :
    wordBudgetCoordinates ρ w W R h b c σ k (wordBudgetQuarter ρ w W R h b c σ k x) (i,j) =
      if j then -wordBudgetCoordinates ρ w W R h b c σ k x (i,false)
      else wordBudgetCoordinates ρ w W R h b c σ k x (i,true) := by
    unfold wordBudgetCoordinates wordBudgetQuarter
    dsimp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
    rw [LinearIsometryEquiv.apply_symm_apply, coordQuarter_apply]

private theorem quarter_id_error_sq (E : Submodule ℝ V) (J : E →ₗ[ℝ] E)
    (hn : ∀ x, ‖J x‖ = ‖x‖) (h2 : ∀ x, J (J x) = -x) (x : E) :
    ‖(x : V) - (J x : V)‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
    have hi := congrArg (fun r : ℝ => r ^ 2) (hn (x + J x))
    rw [map_add, h2, norm_add_sq_real, norm_add_sq_real, norm_neg, inner_neg_right,
      hn, real_inner_comm (J x) x] at hi
    have hz : ⟪J x,x⟫_ℝ = 0 := by linarith
    have hn' : ‖(J x : V)‖ = ‖(x : V)‖ := hn x
    have hz' : ⟪(x : V),(J x : V)⟫_ℝ = 0 := (real_inner_comm _ _).trans hz
    rw [norm_sub_sq_real, hn', hz']
    change ‖x‖ ^ 2 - 2*0 + ‖x‖ ^ 2 = 2 * ‖x‖ ^ 2
    ring

theorem wordBudget_identity_boundary (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R)
    (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b) (k : ℕ)
    (x : wordBudgetBank ρ b c σ k) :
    ‖(x : V) - (wordBudgetQuarter ρ w W R h b c σ k x : V)‖ ^ 2 = 2 * ‖x‖ ^ 2 :=
    quarter_id_error_sq _ _ (wordBudgetQuarter_norm ρ w W R h b c σ k)
      (wordBudgetQuarter_square ρ w W R h b c σ k) x

theorem actual_word_skew_rank_budget (ρ : H → V) (w : List OmegaHaarAnchorIndex)
    (W R : V →L[ℝ] V) (h : WordBudgetRealization ρ w W R)
    (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b) (k : ℕ)
    (ε : ℝ) (hε : 0 ≤ ε) (hε2 : ε ^ 2 < 2)
    (ha : ∀ x : wordBudgetBank ρ b c σ k,
      ‖W (x : V) - (wordBudgetQuarter ρ w W R h b c σ k x : V)‖ ≤ ε * ‖x‖) :
    4*k ≤ Module.finrank ℝ (LinearMap.range (W - R).toLinearMap) ∧
      Module.finrank ℝ (LinearMap.range (W - R).toLinearMap) ≤ w.length * (w.length-1) := by
    obtain ⟨S, hfin, hs, hr⟩ := word_budget_real_support ρ w W R h
    let : Module.Finite ℝ S := hfin
    let : Module.Finite ℝ (LinearMap.range (W-R).toLinearMap) := Module.Finite.of_injective
      (Submodule.inclusion hr) (Submodule.inclusion_injective hr)
    refine ⟨?_, (Submodule.finrank_mono hr).trans hs⟩
    rw [← wordBudgetBank_dimension ρ w W R h b c σ k]
    exact stable_word_skew_rank _ W R _ (word_budget_real_isometry ρ w W R h)
      (word_budget_real_adjoint ρ w W R h) (wordBudgetQuarter_norm ρ w W R h b c σ k)
      (wordBudgetQuarter_square ρ w W R h b c σ k) ε hε hε2 ha

end
end CNNAComparison
