import Bridge.EdgeCStar.OmegaEdgeComplex
-- CL-23 (claim afdbe38691664ecdaa90a8572f61037e): accepted candidate file candidates/CL-23/750b3db12c094864b6c10e8707029dcc/OmegaEdgeCStarCore.lean, body verbatim; integrated as comparison module Bridge.EdgeCStar.OmegaEdgeCStarCore.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open LocalStar LocalStar.Rootless Energy
open scoped InnerProductSpace

namespace CNNAComparison
noncomputable section

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "W" => OmegaComplexHilbert
local notation "D" => W →L[ℂ] W
local notation "L" => omegaComplexSectorAlgebra p
local notation "ρ" => omegaRealEmbed p
local notation "ιR" => omegaComplexInclude
local notation "P" => omegaComplexSector p

def omegaComplexResponseEval : R181ResponseExpr → D
  | .unit => 1
  | .sector a => P a
  | .sum f g => omegaComplexResponseEval f + omegaComplexResponseEval g
  | .scale r f => (realValue r : ℂ) • omegaComplexResponseEval f
  | .product f g => omegaComplexResponseEval f * omegaComplexResponseEval g

theorem omega_complex_response_mem (f : R181ResponseExpr) : omegaComplexResponseEval p f ∈ L := by
    induction f with
    | unit => exact (omegaComplexSectorAlgebra p).one_mem
    | sector a => exact Algebra.subset_adjoin (Set.mem_range_self a)
    | sum f g hf hg => exact (omegaComplexSectorAlgebra p).add_mem hf hg
    | scale r f hf => exact (omegaComplexSectorAlgebra p).smul_mem hf _
    | product f g hf hg => exact (omegaComplexSectorAlgebra p).mul_mem hf hg

theorem include_real_smul (r : ℝ) (x : OmegaRealHilbert) :
    ιR (r • x) = (r : ℂ) • ιR x := by
    apply lp.ext
    funext i
    change ιR (r • x) i = (r : ℂ) * ιR x i
    rw [omega_complex_include_apply, omega_complex_include_apply]
    exact Complex.ofReal_mul _ _

theorem omega_complex_response_on_real (f : R181ResponseExpr) (x : OmegaRealHilbert) :
    omegaComplexResponseEval p f (ιR x) = ιR (omegaRealResponseEval p f x) := by
    induction f generalizing x with
    | unit => rfl
    | sector a => exact omega_complex_lift_on_real (omegaRealSector p a) x
    | sum f g hf hg =>
        change omegaComplexResponseEval p f (ιR x) + omegaComplexResponseEval p g (ιR x) =
          ιR (omegaRealResponseEval p f x + omegaRealResponseEval p g x)
        rw [hf,hg,map_add]
    | scale r f hf =>
        change (realValue r : ℂ) • omegaComplexResponseEval p f (ιR x) =
          ιR (realValue r • omegaRealResponseEval p f x)
        rw [hf, include_real_smul]
    | product f g hf hg =>
        change omegaComplexResponseEval p f (omegaComplexResponseEval p g (ιR x)) = _
        rw [hg,hf]
        rfl

theorem omega_complex_response_intertwine (f : R181ResponseExpr) (x : H) :
    omegaComplexResponseEval p f (ιR (ρ x)) = ιR (ρ (r181ResponseEval p f x)) := by
    rw [omega_complex_response_on_real, omega_real_response_intertwine]

theorem omega_complex_response_faithful (f g : R181ResponseExpr) :
    omegaComplexResponseEval p f = omegaComplexResponseEval p g ↔ r181ResponseEval p f = r181ResponseEval p g := by
    constructor
    · intro h
      funext x
      apply omega_real_embed_injective p
      apply omega_complex_injective
      rw [← omega_complex_response_intertwine, ← omega_complex_response_intertwine, h]
    · intro h
      apply omega_complex_map_eq_of_real
      intro x
      obtain ⟨y,rfl⟩ := omega_real_embed_surjective p x
      rw [omega_complex_response_intertwine,omega_complex_response_intertwine,h]

theorem omega_complex_seed_rankOne (a : OmegaHaarAnchorIndex) (c : Child (r248Arity a.b)) :
    let v := ιR (ρ (p3cxEtaAt p a [c]))
    inner ℂ v v = 1 ∧ InnerProductSpace.rankOne ℂ v v ∈ L := by
    dsimp only
    let u := p3cxEtaAt p a [c]
    let v := ιR (ρ u)
    have hu : omegaHaarCompletion_pair p u u = 𝟙 := p3cx_eta_at_root_unit p a c
    have hv : inner ℂ v v = 1 := by
        change inner ℂ (ιR (ρ u)) (ιR (ρ u)) = 1
        rw [omega_complex_include_pair, ← omega_real_embed_pair, hu, real_one, Complex.ofReal_one]
    refine ⟨hv,?_⟩
    let f := p3kAncestorRankExpr a.root a.b c []
    have hk := p3cx_eta_at_rank_normalized p a c []
    rw [show omegaHaarCompletion_pair p (p3cxEtaAt p a [c]) (p3cxEtaAt p a [c]) = 𝟙 from hu,
      CSR.mul_one] at hk
    have he : omegaComplexResponseEval p f = InnerProductSpace.rankOne ℂ v v := by
        apply omega_complex_map_eq_of_real
        intro z
        obtain ⟨x,rfl⟩ := omega_real_embed_surjective p z
        rw [omega_complex_response_intertwine, InnerProductSpace.rankOne_apply]
        rw [show r181ResponseEval p f x = omegaHaarCompletion_scale p
          (r249CK a.b [c] * omegaHaarCompletion_pair p u x) u from
            p3cx_eta_at_rank_actual p a c [] x]
        change ιR (ρ (omegaHaarCompletion_scale p
          (r249CK a.b [c] * omegaHaarCompletion_pair p u x) u)) = inner ℂ (ιR (ρ u)) (ιR (ρ x)) • v
        rw [omega_real_embed_scale, include_real_smul, omega_complex_include_pair,
          ← omega_real_embed_pair, hk, CSR.one_mul]
    exact he ▸ omega_complex_response_mem p f

private def sectorOrbit (v : W) : Submodule ℂ W where
  carrier := Set.range (fun T : L => (T : D) v)
  zero_mem' := ⟨0,rfl⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨f+g,rfl⟩
  smul_mem' := by
    rintro r _ ⟨f,rfl⟩
    exact ⟨r • f,rfl⟩

private theorem sector_orbit_dense (v : W) (hv : v ≠ 0) :
    DenseRange (fun T : L => (T : D) v) := by
    let S := (sectorOrbit p v).topologicalClosure
    have hS : IsClosed (S : Set W) := isClosed_closure
    have hIn (T : D) (hT : T ∈ L) (x : W) (hx : x ∈ S) : T x ∈ S := by
        have hpre := hS.preimage T.continuous
        have hsub : (sectorOrbit p v : Set W) ⊆ T ⁻¹' (S : Set W) := by
            rintro _ ⟨U,rfl⟩
            apply Submodule.le_topologicalClosure
            exact ⟨⟨T * (U : D), mul_mem hT U.property⟩,rfl⟩
        exact (closure_minimal hsub hpre) hx
    have hperp (a : OmegaHaarAnchorIndex) (x : W) (hx : x ∈ Sᗮ) : P a x ∈ Sᗮ := by
        apply (Submodule.mem_orthogonal S _).mpr
        intro y hy
        have hPa : P a ∈ L := Algebra.subset_adjoin (Set.mem_range_self a)
        have hm : ⟪y,P a x⟫_ℂ = ⟪P a y,x⟫_ℂ := by
            have hh := ContinuousLinearMap.adjoint_inner_left (P a) x y
            change ⟪star (P a) y,x⟫_ℂ = ⟪y,P a x⟫_ℂ at hh
            rw [omega_complex_sector_adjoint] at hh
            exact hh.symm
        rw [hm]
        exact (Submodule.mem_orthogonal S x).mp hx _ (hIn _ hPa _ hy)
    let : CompleteSpace S := hS.completeSpace_coe
    have hcomm (a : OmegaHaarAnchorIndex) : Commute S.starProjection (P a) := by
        apply ContinuousLinearMap.ext
        intro x
        change S.starProjection (P a x) = P a (S.starProjection x)
        apply Submodule.eq_starProjection_of_mem_orthogonal
        · exact hIn _ (Algebra.subset_adjoin (Set.mem_range_self a)) _ (S.starProjection_apply_mem _)
        · rw [← map_sub]
          exact hperp a _ (S.sub_starProjection_mem_orthogonal x)
    obtain ⟨r, hr⟩ := omega_complex_commutant_scalar p S.starProjection hcomm
    have hvS : v ∈ S := by
        apply Submodule.le_topologicalClosure
        exact ⟨1,rfl⟩
    have hrv : r • v = (1:ℂ) • v := by
        have hq := S.starProjection_eq_self_iff.mpr hvS
        rw [hr] at hq
        change r • v = v at hq
        exact hq.trans (one_smul ℂ v).symm
    have hr1 : r = 1 := smul_left_injective ℂ hv hrv
    have hAll : S = ⊤ := by
        apply top_unique
        intro y _
        have hy : S.starProjection y = y := by rw [hr,hr1,one_smul]; rfl
        exact S.starProjection_eq_self_iff.mp hy
    apply dense_iff_closure_eq.mpr
    change (S : Set W) = Set.univ
    rw [hAll]
    rfl

theorem omega_complex_nonzero_cyclic (v : W) (hv : v ≠ 0) :
    DenseRange (fun T : L => (T : D) v) := sector_orbit_dense p v hv

theorem omega_complex_normClosure_commutes_mod_compacts (f g : D)
    (hf : f ∈ closure (L : Set D)) (hg : g ∈ closure (L : Set D)) :
    IsCompactOperator ((f*g-g*f : D) : W → W) ∧ (f*g-g*f : D) ∈ closure (L : Set D) := by
    refine ⟨omega_complex_normClosure_commutator_compact p f g hf hg,?_⟩
    change f*g-g*f ∈ (omegaComplexSectorAlgebra p).topologicalClosure
    exact sub_mem (mul_mem hf hg) (mul_mem hg hf)

end
end CNNAComparison
