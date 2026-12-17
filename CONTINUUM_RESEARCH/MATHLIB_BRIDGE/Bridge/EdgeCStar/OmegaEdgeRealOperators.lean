import Bridge.EdgeCStar.OmegaEdgeRealCarrier
import Phase3_0054.GlobalProjectorMap
import Phase3_0117.WordBudget
import Phase3_0105.Trace
-- CL-23 (claim afdbe38691664ecdaa90a8572f61037e): accepted candidate file candidates/CL-23/750b3db12c094864b6c10e8707029dcc/OmegaEdgeRealOperators.lean, body verbatim; integrated as comparison module Bridge.EdgeCStar.OmegaEdgeRealOperators.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open scoped InnerProductSpace
open LocalStar LocalStar.Rootless Energy

namespace CNNAComparison
noncomputable section

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "V" => OmegaRealHilbert
local notation "I" => omegaRealImage p
local notation "ρ" => omegaRealEmbed p
local notation "E" => omegaHaarCompletion_energy p
local notation "B" => omegaHaarCompletion_pair p
local notation "A" => V →L[ℝ] V

private def omegaRealPreimage (x : I) : H := Classical.choose x.property

private theorem omega_real_preimage_spec (x : I) : ρ (omegaRealPreimage p x) = (x : V) :=
    Classical.choose_spec x.property

private def omegaRealOnImage (F : H → H)
    (ha : ∀ x y, F (omegaHaarCompletion_add p x y) = omegaHaarCompletion_add p (F x) (F y))
    (hs : ∀ r x, F (omegaHaarCompletion_scale p r x) = omegaHaarCompletion_scale p r (F x)) :
    I →ₗ[ℝ] V where
  toFun x := ρ (F (omegaRealPreimage p x))
  map_add' x y := by
    have hh : omegaRealPreimage p (x+y) = omegaHaarCompletion_add p (omegaRealPreimage p x)
      (omegaRealPreimage p y) := by
        apply omega_real_embed_injective p
        rw [omega_real_preimage_spec, omega_real_embed_add, omega_real_preimage_spec,
          omega_real_preimage_spec]
        rfl
    rw [hh, ha, omega_real_embed_add]
  map_smul' r x := by
    have hh : omegaRealPreimage p (r • x) = omegaHaarCompletion_scale p (realInput r)
      (omegaRealPreimage p x) := by
        apply omega_real_embed_injective p
        rw [omega_real_preimage_spec, omega_real_embed_scale, omega_real_preimage_spec,
          realInput_spec]
        rfl
    rw [hh, hs, omega_real_embed_scale, realInput_spec, RingHom.id_apply]

private theorem image_subtype_dense : DenseRange (I).subtype := by
    apply (omega_real_embed_dense p).mono
    rintro _ ⟨x,rfl⟩
    exact ⟨⟨ρ x, ⟨x,rfl⟩⟩,rfl⟩

private theorem image_operator_bound (F : H → H) (ha) (hs)
    (he : ∀ x, E (F x) ≤ E x) (x : I) :
    ‖omegaRealOnImage p F ha hs x‖ ≤ 1 * ‖(I).subtype x‖ := by
    rw [one_mul]
    change ‖ρ (F (omegaRealPreimage p x))‖ ≤ ‖(x : V)‖
    rw [← omega_real_preimage_spec p x]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [omega_real_embed_energy, omega_real_embed_energy]
    exact (real_le _ _).mp (he _)

def omegaRealExtend (F : H → H)
    (ha : ∀ x y, F (omegaHaarCompletion_add p x y) = omegaHaarCompletion_add p (F x) (F y))
    (hs : ∀ r x, F (omegaHaarCompletion_scale p r x) = omegaHaarCompletion_scale p r (F x)) :
    A := (omegaRealOnImage p F ha hs).extendOfNorm (I).subtype

theorem omega_real_extend_apply (F : H → H) (ha) (hs)
    (he : ∀ x, E (F x) ≤ E x) (x : H) :
    omegaRealExtend p F ha hs (ρ x) = ρ (F x) := by
    let y : I := ⟨ρ x,⟨x,rfl⟩⟩
    have hh : omegaRealPreimage p y = x :=
      omega_real_embed_injective p (omega_real_preimage_spec p y)
    change (omegaRealOnImage p F ha hs).extendOfNorm (I).subtype ((I).subtype y) = _
    rw [LinearMap.extendOfNorm_eq (image_subtype_dense p) ⟨1,image_operator_bound p F ha hs he⟩]
    change ρ (F (omegaRealPreimage p y)) = ρ (F x)
    rw [hh]

theorem omega_real_extend_contract (F : H → H) (ha) (hs)
    (he : ∀ x, E (F x) ≤ E x) (x : V) :
    ‖omegaRealExtend p F ha hs x‖ ≤ ‖x‖ := by
    have hh := LinearMap.norm_extendOfNorm_apply_le (image_subtype_dense p) 1
      (image_operator_bound p F ha hs he) x
    rwa [one_mul] at hh

theorem omega_real_extend_unique (f g : A) (h : ∀ x, f (ρ x) = g (ρ x)) : f = g := by
    apply ContinuousLinearMap.ext
    intro x
    exact congrFun ((omega_real_embed_dense p).equalizer f.continuous g.continuous (funext h)) x

def omegaRealSector (a : OmegaHaarAnchorIndex) : A :=
    omegaRealExtend p (omegaHaarCompletion_reminimize p a)
      (omegaHaarCompletion_reminimize_add p a) (fun r x => omegaHaarCompletion_reminimize_scale p a x r)

theorem omega_real_sector_apply (a : OmegaHaarAnchorIndex) (x : H) :
    omegaRealSector p a (ρ x) = ρ (omegaHaarCompletion_reminimize p a x) :=
    omega_real_extend_apply p _ _ _ (omegaHaarCompletion_reminimize_energy_le p a) x

theorem omega_real_sector_contract (a : OmegaHaarAnchorIndex) (x : V) :
    ‖omegaRealSector p a x‖ ≤ ‖x‖ :=
    omega_real_extend_contract p _ _ _ (omegaHaarCompletion_reminimize_energy_le p a) x

theorem omega_real_sector_idem (a : OmegaHaarAnchorIndex) :
    omegaRealSector p a * omegaRealSector p a = omegaRealSector p a := by
    apply omega_real_extend_unique
    intro x
    change omegaRealSector p a (omegaRealSector p a (ρ x)) = _
    rw [omega_real_sector_apply, omega_real_sector_apply,
      omegaHaarCompletion_reminimize_idem]

private theorem adjoint_from_dense (T U : A) (h : ∀ x y, ⟪T (ρ x),ρ y⟫_ℝ = ⟪ρ x,U (ρ y)⟫_ℝ) :
    star T = U := by
    have hd := omega_real_embed_dense p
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

theorem omega_real_sector_adjoint (a : OmegaHaarAnchorIndex) :
    star (omegaRealSector p a) = omegaRealSector p a := by
    apply adjoint_from_dense p
    intro x y
    rw [omega_real_sector_apply, omega_real_sector_apply, ← omega_real_embed_pair,
      ← omega_real_embed_pair, omegaHaarCompletion_reminimize_selfAdjoint]

def omegaRealResponseEval : R181ResponseExpr → A
  | .unit => 1
  | .sector a => omegaRealSector p a
  | .sum f g => omegaRealResponseEval f + omegaRealResponseEval g
  | .scale r f => realValue r • omegaRealResponseEval f
  | .product f g => omegaRealResponseEval f * omegaRealResponseEval g

theorem omega_real_response_intertwine (f : R181ResponseExpr) (x : H) :
    omegaRealResponseEval p f (ρ x) = ρ (r181ResponseEval p f x) := by
    induction f generalizing x with
    | unit => rfl
    | sector a => exact omega_real_sector_apply p a x
    | sum f g hf hg =>
        change omegaRealResponseEval p f (ρ x) + omegaRealResponseEval p g (ρ x) = _
        rw [hf,hg, r181ResponseEval, omega_real_embed_add]
    | scale r f hf =>
        change realValue r • omegaRealResponseEval p f (ρ x) = _
        rw [hf,r181ResponseEval,omega_real_embed_scale]
    | product f g hf hg =>
        change omegaRealResponseEval p f (omegaRealResponseEval p g (ρ x)) = _
        rw [hg,hf]
        rfl

theorem omega_real_response_star (f : R181ResponseExpr) :
    star (omegaRealResponseEval p f) = omegaRealResponseEval p (r181ResponseStar f) := by
    apply adjoint_from_dense p
    intro x y
    rw [omega_real_response_intertwine, omega_real_response_intertwine,
      ← omega_real_embed_pair, ← omega_real_embed_pair, r181ResponseStar_pair]

theorem omega_real_response_faithful (f g : R181ResponseExpr) :
    omegaRealResponseEval p f = omegaRealResponseEval p g ↔ r181ResponseEval p f = r181ResponseEval p g := by
    constructor
    · intro h
      funext x
      apply omega_real_embed_injective p
      rw [← omega_real_response_intertwine, ← omega_real_response_intertwine,h]
    · intro h
      apply omega_real_extend_unique
      intro x
      rw [omega_real_response_intertwine,omega_real_response_intertwine,h]

section GlobalJ
variable (b : TreeN) (c : Child (r248Arity b)) (σ : R248Word b)
local notation "J" => p3bdGlobalJ p b c σ

private theorem native_globalJ_add (x y : H) :
    J (omegaHaarCompletion_add p x y) = omegaHaarCompletion_add p (J x) (J y) :=
    p3l_JExt_unique p b c σ _ _ _ (p3bd_global_J_relation p b c σ _)
      (p3l_JExt_add p b c σ _ _ _ _ (p3bd_global_J_relation p b c σ x)
        (p3bd_global_J_relation p b c σ y))

private theorem native_globalJ_scale (r : TreeRStar) (x : H) :
    J (omegaHaarCompletion_scale p r x) = omegaHaarCompletion_scale p r (J x) :=
    p3l_JExt_unique p b c σ _ _ _ (p3bd_global_J_relation p b c σ _)
      (p3l_JExt_scale p b c σ r _ _ (p3bd_global_J_relation p b c σ x))

private theorem native_globalJ_bound (x : H) : E (J x) ≤ E x := by
    rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self p x]
    exact p3l_JExt_contraction p b c σ x (J x) (p3bd_global_J_relation p b c σ x)

def omegaRealGlobalJ : A :=
    omegaRealExtend p J (native_globalJ_add p b c σ) (native_globalJ_scale p b c σ)

theorem omega_real_globalJ_apply (x : H) : omegaRealGlobalJ p b c σ (ρ x) = ρ (J x) :=
    omega_real_extend_apply p _ _ _ (native_globalJ_bound p b c σ) x

theorem omega_real_globalJ_skew : star (omegaRealGlobalJ p b c σ) = -omegaRealGlobalJ p b c σ := by
    apply adjoint_from_dense p
    intro x y
    change ⟪omegaRealGlobalJ p b c σ (ρ x),ρ y⟫_ℝ = ⟪ρ x,-omegaRealGlobalJ p b c σ (ρ y)⟫_ℝ
    rw [omega_real_globalJ_apply, omega_real_globalJ_apply, inner_neg_right,
      ← omega_real_embed_pair, ← omega_real_embed_pair, p3bd_global_J_skew, real_neg]

end GlobalJ

end
end CNNAComparison
