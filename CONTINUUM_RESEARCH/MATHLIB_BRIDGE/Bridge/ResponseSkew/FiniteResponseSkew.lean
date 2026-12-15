import Bridge.RealEvaluation
import Phase3_0117.FiniteResponseWordSpan
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
-- CL-21a (claim 1640e28ba357487a8029cfb0097d10e7): accepted candidate FiniteResponseSkew.lean, body verbatim; integrated as comparison module Bridge.ResponseSkew.FiniteResponseSkew.
-- No import line was renamed; all other lines are unchanged.

open scoped InnerProductSpace
open LocalStar LocalStar.Rootless Energy

namespace CNNAComparison
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {p : OmegaNode TreeN.zero}
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => V →L[ℝ] V

structure FiniteResponseRealization (ρ : H → V) (P : OmegaHaarAnchorIndex → A) : Prop where
  rangeSubmodule : ∃ D : Submodule ℝ V, (D : Set V) = Set.range ρ
  dense : DenseRange ρ
  pair : ∀ x y, realValue (B x y) = ⟪ρ x,ρ y⟫_ℝ
  project : ∀ a x, P a (ρ x) = ρ (omegaHaarCompletion_reminimize p a x)

def finiteResponseAlgebra (P : OmegaHaarAnchorIndex → A) (L : List OmegaHaarAnchorIndex) :
    Subalgebra ℝ A := Algebra.adjoin ℝ (P '' {a | a ∈ L})

theorem finiteResponse_adjoint_of_native_pair (ρ : H → V) (hd : DenseRange ρ) (T U : A)
    (h : ∀ a b, ⟪T (ρ a),ρ b⟫_ℝ = ⟪ρ a,U (ρ b)⟫_ℝ) : star T = U := by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    have cp : ∀ a : V, Continuous (fun z : V => ⟪a,z⟫_ℝ) :=
        fun a => continuous_inner.comp (continuous_const.prodMk continuous_id)
    have cq : ∀ a : V, Continuous (fun z : V => ⟪z,a⟫_ℝ) :=
        fun a => continuous_inner.comp (continuous_id.prodMk continuous_const)
    apply congrFun (hd.equalizer ((cq y).comp U.continuous) (cq (T y)) ?_) x
    funext a
    apply congrFun (hd.equalizer (cp (U (ρ a))) ((cp (ρ a)).comp T.continuous) ?_) y
    funext b
    change ⟪U (ρ a), ρ b⟫_ℝ = ⟪ρ a,T (ρ b)⟫_ℝ
    exact (real_inner_comm (ρ b) (U (ρ a))).trans ((h b a).symm.trans
      (real_inner_comm (ρ a) (T (ρ b))))

theorem finiteResponse_project_star (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (a : OmegaHaarAnchorIndex) :
    star (P a) = P a := by
    apply finiteResponse_adjoint_of_native_pair ρ h.dense
    intro x y
    rw [h.project, h.project, ← h.pair, ← h.pair,
      omegaHaarCompletion_reminimize_selfAdjoint]

private theorem span_pair_zero (l : List H) (x : H)
    (hx : ∀ y ∈ l, B y x = 𝟘) {z : H} (hz : CL21Span p l z) : B z x = 𝟘 := by
    induction hz with
    | zero => exact omegaHaarCompletion_pair_zero_left p x
    | generator hz => exact hx _ hz
    | add _ _ h₁ h₂ => rw [omegaHaarCompletion_pair_add_left, h₁, h₂, CSR.zero_add]
    | neg _ ih => rw [omegaHaarCompletion_pair_neg_left, ih, CRing.neg_zero]
    | scale r _ ih => rw [omegaHaarCompletion_pair_scale_left, ih, CSR.mul_zero]

private theorem count_word_depth {α : Type} (l : List α) : count (Word.depth l) = l.length := by
    induction l with
    | nil => rfl
    | cons a l ih => change count (Word.depth l) + 1 = l.length + 1; rw [ih]

private theorem count_powTwo (n : TreeN) : count (_root_.twoPow n) = 2 ^ count n := by
    induction n with
    | nil => rfl
    | cons a n ih =>
        cases a
        change count (_root_.twoPow n + _root_.twoPow n) = 2 ^ (count n + 1)
        rw [count_add, ih, pow_succ, Nat.mul_two]

omit [CompleteSpace V] in
theorem finiteResponse_perp_interface (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (L : List OmegaHaarAnchorIndex) :
    ∃ S : Submodule ℝ V, Module.Finite ℝ S ∧
      Module.finrank ℝ S ≤ 2 ^ L.length * (L.length * (L.length-1)) ∧
      (∀ a ∈ L, ∀ x ∈ Sᗮ, P a x ∈ Sᗮ) ∧
      (∀ a ∈ L, ∀ b ∈ L, ∀ x ∈ Sᗮ, P a (P b x) = P b (P a x)) := by
    classical
    obtain ⟨ds, hd, he⟩ : ∃ ds : List H,
        Word.depth ds = _root_.twoPow (Word.depth L) *
          (p3contSwapBudget (Word.depth L) + p3contSwapBudget (Word.depth L)) ∧
          (∀ x, CL21Orbit p L x ↔ CL21Span p ds x) := by
      obtain ⟨seeds, _, hh, he⟩ := cl21_actual_finite_span p L
      exact ⟨cl21Ordered p seeds L, hh, he⟩
    obtain ⟨D, hD⟩ := h.rangeSubmodule
    let F := (ds.map ρ).toFinset
    let S := Submodule.span ℝ (F : Set V)
    let Q : A := 1 - S.starProjection
    have hQ (v : V) : Q v ∈ Sᗮ := S.sub_starProjection_mem_orthogonal v
    have hfix (v : V) (hv : v ∈ Sᗮ) : Q v = v := by
        change v - S.starProjection v = v
        have h0 : S.starProjection v = (0 : V) :=
          S.eq_starProjection_of_mem_orthogonal (S.zero_mem) (by rwa [sub_zero])
        rw [h0, sub_zero]
    have hSD : S ≤ D := by
        apply Submodule.span_le.mpr
        intro z hz
        change z ∈ F at hz
        rcases List.mem_map.mp (List.mem_toFinset.mp hz) with ⟨y, _, rfl⟩
        rw [hD]
        exact Set.mem_range_self _
    have hpre (x : H) : ∃ y : H, ρ y = Q (ρ x) := by
        have hx : ρ x ∈ D := by rw [← SetLike.mem_coe, hD]; exact Set.mem_range_self _
        have hy : Q (ρ x) ∈ D := D.sub_mem hx (hSD (S.starProjection_apply_mem _))
        rw [← SetLike.mem_coe, hD] at hy
        exact hy
    have hiff (x : H) : (ρ x ∈ Sᗮ) ↔ cl21Perp p L x := by
        constructor
        · intro hx y hy
          apply span_pair_zero ds x ?_ ((he y).1 hy)
          intro z hz
          have hm : ρ z ∈ S := Submodule.subset_span
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))
          apply real_injective
          rw [real_zero, h.pair]
          exact (Submodule.mem_orthogonal S _).mp hx _ hm
        · intro hx
          apply (Submodule.mem_orthogonal S _).mpr
          intro y hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
          · intro s hs
            rcases List.mem_map.mp (List.mem_toFinset.mp hs) with ⟨z,hz,rfl⟩
            rw [← h.pair, hx _ ((he z).2 (.generator hz)), real_zero]
          · exact inner_zero_left _
          · intro u v _ _ hu hv
            rw [inner_add_left, hu, hv, add_zero]
          · intro r u _ hu
            rw [real_inner_smul_left, hu, mul_zero]
    have hlen : ds.length = 2 ^ L.length * (L.length * (L.length-1)) := by
        rw [← count_word_depth ds, hd, count_mul, count_powTwo, count_word_depth]
        congr 1
        cases L with
        | nil => rfl
        | cons a l =>
            rw [show Word.depth (a::l) = UnitChild.only :: Word.depth l from rfl,
              p3cont_swap_budget_twice, count_mul, count_word_depth]
            change l.length * (count (Word.depth l) + 1) = _
            rw [count_word_depth]
            change l.length * (l.length+1) = (l.length+1) * (l.length+1-1)
            rw [Nat.add_sub_cancel, Nat.mul_comm]
    refine ⟨S, inferInstance, ?_, ?_, ?_⟩
    · exact (finrank_span_finset_le_card F).trans ((List.toFinset_card_le _).trans
        (by rw [List.length_map, hlen]))
    · intro a ha x hx
      have hh := h.dense.induction_on (p := fun v => P a (Q v) ∈ Sᗮ) x
        ((Submodule.isClosed_orthogonal S).preimage ((P a).continuous.comp Q.continuous)) (fun z => by
          obtain ⟨y, hY⟩ := hpre z
          have hy := (hiff y).1 (hY ▸ hQ (ρ z))
          rw [← hY, h.project]
          exact (hiff _).2 (cl21_perp_invariant p ha hy))
      rwa [hfix x hx] at hh
    · intro a ha b hb x hx
      have hh := h.dense.induction_on (p := fun v => P a (P b (Q v)) = P b (P a (Q v))) x
        (isClosed_eq ((P a).continuous.comp ((P b).continuous.comp Q.continuous))
          ((P b).continuous.comp ((P a).continuous.comp Q.continuous))) (fun z => by
          obtain ⟨y, hY⟩ := hpre z
          have hy := (hiff y).1 (hY ▸ hQ (ρ z))
          rw [← hY, h.project, h.project, h.project, h.project, cl21_perp_commute p ha hb hy])
      rwa [hfix x hx] at hh

omit [CompleteSpace V] in
private theorem adjoin_preserves (s : Set A) (K : Submodule ℝ V)
    (hs : ∀ f ∈ s, ∀ v ∈ K, f v ∈ K) {f : A} (hf : f ∈ Algebra.adjoin ℝ s) :
    ∀ v ∈ K, f v ∈ K := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact hs f hf
    | algebraMap r => exact fun v hv => K.smul_mem r hv
    | add f g _ _ hf hg => exact fun v hv => K.add_mem (hf v hv) (hg v hv)
    | mul f g _ _ hf hg => exact fun v hv => hf _ (hg v hv)

omit [CompleteSpace V] in
private theorem commutes_adjoin_on (s : Set A) (K : Submodule ℝ V)
    (hs : ∀ f ∈ s, ∀ v ∈ K, f v ∈ K) (T : A)
    (hT : ∀ f ∈ s, ∀ v ∈ K, T (f v) = f (T v))
    {f : A} (hf : f ∈ Algebra.adjoin ℝ s) : ∀ v ∈ K, T (f v) = f (T v) := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf => exact hT f hf
    | algebraMap r => intro v _; exact map_smul T r v
    | add f g _ _ hf hg =>
        intro v hv
        change T (f v + g v) = f (T v) + g (T v)
        rw [map_add, hf v hv, hg v hv]
    | mul f g _ hgmem hf hg =>
        intro v hv
        change T (f (g v)) = f (g (T v))
        rw [hf _ (adjoin_preserves s K hs hgmem _ hv), hg v hv]

private theorem adjoin_star_eq_on (s : Set A) (K : Submodule ℝ V)
    (hs : ∀ f ∈ s, ∀ v ∈ K, f v ∈ K)
    (hst : ∀ f ∈ s, star f = f)
    (hc : ∀ f ∈ s, ∀ g ∈ s, ∀ v ∈ K, f (g v) = g (f v))
    {f : A} (hf : f ∈ Algebra.adjoin ℝ s) :
    ∀ v ∈ K, star f v = f v := by
    induction hf using Algebra.adjoin_induction with
    | mem f hf => intro v _; rw [hst f hf]
    | algebraMap r => intro v _; rw [Algebra.algebraMap_eq_smul_one, star_smul, star_trivial, star_one]
    | add f g _ _ hf hg =>
        intro v hv
        rw [star_add]
        change star f v + star g v = f v + g v
        rw [hf v hv, hg v hv]
    | mul f g hfmem hgmem hf hg =>
        intro v hv
        rw [star_mul]
        change star g (star f v) = f (g v)
        rw [hf v hv, hg _ (adjoin_preserves s K hs hfmem _ hv)]
        refine commutes_adjoin_on s K hs g ?_ hfmem v hv
        intro u hu y hy
        exact (commutes_adjoin_on s K hs u (hc u hu) hgmem y hy).symm

theorem finiteResponse_common_skew_range (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (L : List OmegaHaarAnchorIndex) :
    ∃ S : Submodule ℝ V, Module.Finite ℝ S ∧
      Module.finrank ℝ S ≤ 2 ^ L.length * (L.length * (L.length-1)) ∧
      ∀ f ∈ finiteResponseAlgebra P L, LinearMap.range (f-star f).toLinearMap ≤ S := by
    obtain ⟨S, hfin, hdim, hp, hc⟩ := finiteResponse_perp_interface ρ P h L
    let : Module.Finite ℝ S := hfin
    refine ⟨S,hfin,hdim,?_⟩
    intro f hf z hz
    obtain ⟨x, rfl⟩ := hz
    have hstar : ∀ v ∈ Sᗮ, star f v = f v := by
        apply adjoin_star_eq_on _ Sᗮ ?_ ?_ ?_ hf
        · rintro _ ⟨a,ha,rfl⟩; exact hp a ha
        · rintro _ ⟨a,_,rfl⟩; exact finiteResponse_project_star ρ P h a
        · rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩; exact hc a ha b hb
    rw [← Submodule.orthogonal_orthogonal S]
    apply (Submodule.mem_orthogonal Sᗮ _).mpr
    intro y hy
    change ⟪y, f x - star f x⟫_ℝ = 0
    have h1 : ⟪y,f x⟫_ℝ = ⟪star f y,x⟫_ℝ :=
      (ContinuousLinearMap.adjoint_inner_left f x y).symm
    have h2 : ⟪y,star f x⟫_ℝ = ⟪f y,x⟫_ℝ :=
      ContinuousLinearMap.adjoint_inner_right f y x
    rw [inner_sub_right, h1, h2, hstar y hy, sub_self]

theorem finiteResponse_skew_rank (ρ : H → V) (P : OmegaHaarAnchorIndex → A)
    (h : FiniteResponseRealization ρ P) (L : List OmegaHaarAnchorIndex)
    (f : A) (hf : f ∈ finiteResponseAlgebra P L) :
    Module.Finite ℝ (LinearMap.range (f-star f).toLinearMap) ∧
      Module.finrank ℝ (LinearMap.range (f-star f).toLinearMap) ≤
        2 ^ L.length * (L.length * (L.length-1)) := by
    obtain ⟨S, hfin, hs, hr⟩ := finiteResponse_common_skew_range ρ P h L
    let : Module.Finite ℝ S := hfin
    have hle := hr f hf
    exact ⟨Module.Finite.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle), (Submodule.finrank_mono hle).trans hs⟩

omit [CompleteSpace V] in
theorem finiteResponse_mem_global_iff (P : OmegaHaarAnchorIndex → A) (f : A) :
    f ∈ Algebra.adjoin ℝ (Set.range P) ↔ ∃ L, f ∈ finiteResponseAlgebra P L := by
    constructor
    · intro hf
      induction hf using Algebra.adjoin_induction with
      | mem f hf =>
          obtain ⟨a,rfl⟩ := hf
          exact ⟨[a], Algebra.subset_adjoin ⟨a,List.mem_cons_self,rfl⟩⟩
      | algebraMap r => exact ⟨[], (finiteResponseAlgebra P []).algebraMap_mem r⟩
      | add f g _ _ hf hg =>
          obtain ⟨L,hL⟩ := hf
          obtain ⟨M,hM⟩ := hg
          refine ⟨L ++ M, add_mem ?_ ?_⟩
          · exact Algebra.adjoin_mono (Set.image_mono (fun _ hz => List.mem_append_left _ hz)) hL
          · exact Algebra.adjoin_mono (Set.image_mono (fun _ hz => List.mem_append_right _ hz)) hM
      | mul f g _ _ hf hg =>
          obtain ⟨L,hL⟩ := hf
          obtain ⟨M,hM⟩ := hg
          refine ⟨L ++ M, mul_mem ?_ ?_⟩
          · exact Algebra.adjoin_mono (Set.image_mono (fun _ hz => List.mem_append_left _ hz)) hL
          · exact Algebra.adjoin_mono (Set.image_mono (fun _ hz => List.mem_append_right _ hz)) hM
    · rintro ⟨L,hL⟩
      exact Algebra.adjoin_mono (by rintro _ ⟨z,_,rfl⟩; exact ⟨z,rfl⟩) hL

end
end CNNAComparison
