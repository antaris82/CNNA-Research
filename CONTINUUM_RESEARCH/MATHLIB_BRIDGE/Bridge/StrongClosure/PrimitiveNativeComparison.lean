import Bridge.StrongClosure.PrimitivePlaneClosure
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Bridge.StrongClosure.PrimitiveInvolutionWords
import Bridge.ExactScalarPorts
import Phase3_0152.PrimitiveSeedTotality
-- CL-55 (claim 75eef7c10e3d49e7b5eccc09f5775389): accepted candidate PrimitiveNativeComparison.lean, body verbatim; integrated as comparison module Bridge.StrongClosure.PrimitiveNativeComparison.
-- Only the intra-candidate import lines were renamed to the Bridge module path; all other lines are unchanged.

open CSR CRing TreeR
open LocalStar LocalStar.Rootless

namespace CNNAComparison.PrimitiveClosure

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "pair" => omegaHaarCompletion_pair
local notation "e" => fun o => p3daBinaryMode o []

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure CompatibleWords (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (o : N) where
    embed : H o → E
    embed_pair : ∀ x y, inner ℝ (embed x) (embed y) = realValue (pair o x y)
    generator : OmegaHaarAnchorIndex → (E ≃ₗᵢ[ℝ] E)
    embed_generator : ∀ a x, generator a (embed x) = embed (R o a x)

namespace CompatibleWords

variable {o : N} (ρ : CompatibleWords E o)

noncomputable def wordEquiv (ρ : CompatibleWords E o) : List OmegaHaarAnchorIndex → (E ≃ₗᵢ[ℝ] E)
    | [] => LinearIsometryEquiv.refl ℝ E
    | a :: w => (ρ.generator a).trans (wordEquiv ρ w)

theorem word_apply_native (w : List OmegaHaarAnchorIndex) (x : H o) :
    ρ.wordEquiv w (ρ.embed x) = ρ.embed (p3psWord o w x) := by
    induction w generalizing x with
    | nil => rfl
    | cons a w ih =>
        change ρ.wordEquiv w (ρ.generator a (ρ.embed x)) = ρ.embed (p3psWord o w (R o a x))
        rw [ρ.embed_generator, ih]

theorem embed_zero : ρ.embed (omegaHaarCompletion_zero o) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [ρ.embed_pair, omegaHaarCompletion_pair_zero_left, real_zero]

theorem embed_difference (hd : DenseRange ρ.embed) (x y : H o) :
    ρ.embed (D o x y) = ρ.embed x - ρ.embed y := by
    apply ext_inner_right (𝕜 := ℝ)
    intro z
    refine hd.induction_on (p := fun z : E =>
        inner ℝ (ρ.embed (D o x y)) z = inner ℝ (ρ.embed x - ρ.embed y) z) z
        (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro w
    rw [inner_sub_left, ρ.embed_pair, ρ.embed_pair, ρ.embed_pair,
        omegaHaarCompletion_pair_difference_left, real_add, real_neg, sub_eq_add_neg]

theorem embed_scale (hd : DenseRange ρ.embed) (r : TreeR QStar) (x : H o) :
    ρ.embed (S o r x) = realValue r • ρ.embed x := by
    apply ext_inner_right (𝕜 := ℝ)
    intro z
    refine hd.induction_on (p := fun z : E =>
        inner ℝ (ρ.embed (S o r x)) z = inner ℝ (realValue r • ρ.embed x) z) z
        (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro w
    rw [real_inner_smul_left, ρ.embed_pair, ρ.embed_pair, omegaHaarCompletion_pair_scale_left,
        real_mul]

noncomputable def primitivePerms : Subgroup (Equiv.Perm E) :=
    Subgroup.closure (Set.range fun a => (ρ.generator a).toEquiv)

theorem word_perm_mem (w : List OmegaHaarAnchorIndex) :
    (ρ.wordEquiv w).toEquiv ∈ ρ.primitivePerms := by
    induction w with
    | nil => exact ρ.primitivePerms.one_mem
    | cons a w h =>
        change (ρ.wordEquiv w).toEquiv * (ρ.generator a).toEquiv ∈ ρ.primitivePerms
        exact ρ.primitivePerms.mul_mem h (Subgroup.subset_closure ⟨a, rfl⟩)

theorem represented_generator_square (hd : DenseRange ρ.embed) (a : OmegaHaarAnchorIndex) :
    (ρ.generator a).toEquiv * (ρ.generator a).toEquiv = 1 := by
    ext x
    change ρ.generator a (ρ.generator a x) = x
    refine hd.induction_on (p := fun z : E => ρ.generator a (ρ.generator a z) = z) x
        (isClosed_eq ((ρ.generator a).continuous.comp (ρ.generator a).continuous) continuous_id) ?_
    intro y
    rw [ρ.embed_generator, ρ.embed_generator, omegaHaarCompletion_reflection_involution]

theorem wordEquiv_involutionWord (w : List OmegaHaarAnchorIndex) :
    (ρ.wordEquiv w).toEquiv = involutionWord (fun a => (ρ.generator a).toEquiv) w := by
    induction w with
    | nil => rfl
    | cons a w ih =>
        change (ρ.wordEquiv w).toEquiv * (ρ.generator a).toEquiv =
            involutionWord (fun a => (ρ.generator a).toEquiv) w * (ρ.generator a).toEquiv
        rw [ih]

theorem primitivePerms_iff_finite_word (hd : DenseRange ρ.embed) (g : Equiv.Perm E) :
    g ∈ ρ.primitivePerms ↔ ∃ w, (ρ.wordEquiv w).toEquiv = g := by
    change g ∈ Subgroup.closure (Set.range fun a => (ρ.generator a).toEquiv) ↔ _
    rw [generated_by_involutions_eq_finite_words _ (ρ.represented_generator_square hd)]
    change (∃ w, involutionWord (fun a => (ρ.generator a).toEquiv) w = g) ↔ _
    simp only [ρ.wordEquiv_involutionWord]

def rootMirrorWord (o : N) : List OmegaHaarAnchorIndex :=
    [r249Deep o TreeN.zero TreeN.zero [cnnaBinaryOne],
        r249Deep o TreeN.zero TreeN.zero [p3daBinaryChild], r249Base o TreeN.zero]

theorem rootMirrorWord_native (x : H o) : p3psWord o (rootMirrorWord o) x = p3ssMirror o x :=
    rfl

theorem rootMirrorWord_apply (hd : DenseRange ρ.embed) (x : E) :
    ρ.wordEquiv (rootMirrorWord o) x = unitLineMirror (ρ.embed (e o)) x := by
    have hc : Continuous (unitLineMirror (ρ.embed (e o))) := by
        unfold unitLineMirror
        exact (((continuous_const.inner continuous_id).const_mul 2).smul continuous_const).sub
            continuous_id
    refine hd.induction_on (p := fun z : E =>
        ρ.wordEquiv (rootMirrorWord o) z = unitLineMirror (ρ.embed (e o)) z) x
        (isClosed_eq (ρ.wordEquiv (rootMirrorWord o)).continuous hc) ?_
    intro y
    rw [ρ.word_apply_native, rootMirrorWord_native, p3ss_root_mirror,
        ρ.embed_difference hd, ρ.embed_scale hd, real_mul]
    unfold unitLineMirror
    rw [real_inner_comm (ρ.embed y) (ρ.embed (e o)), ρ.embed_pair]
    have htwo : realValue omegaRealTwo = (2 : ℝ) := by
        unfold omegaRealTwo
        rw [real_add, real_one]
        norm_num
    rw [htwo]

theorem seed_unit : inner ℝ (ρ.embed (e o)) (ρ.embed (e o)) = 1 := by
    rw [ρ.embed_pair, p3da_binary_mode_unit, real_one]

theorem native_seed_overlap_cases (a : OmegaHaarAnchorIndex) :
    let b := inner ℝ (ρ.embed (e o)) (ρ.generator a (ρ.embed (e o)))
    b = 1 ∨ b = -1 ∨ ∃ q : ℚ, b = (q : ℝ) ∧ -1 < b ∧ b < -(1/2 : ℝ) := by
    dsimp only
    rw [ρ.embed_generator, ρ.embed_pair]
    rcases p3ss_seed_overlap_cases o a with h | h | ⟨r, hr, hl, hh⟩
    · exact Or.inl (h ▸ real_one)
    · exact Or.inr (Or.inl (by rw [h, real_neg, real_one]))
    · right
      right
      rw [hr, real_ofQ]
      refine ⟨rationalOut r, (rationalOut_coe r).symm, ?_, ?_⟩
      · have hb := (rational_lt _ _).mp hl
        rw [rational_neg, rational_one] at hb
        exact hb
      · have hb := (rational_lt _ _).mp hh
        rw [rational_neg] at hb
        have hhalf := congrArg rationalValue r242_half_twice
        rw [rational_add, rational_one] at hhalf
        linarith

theorem native_cut_circle (hd : DenseRange ρ.embed) (a : OmegaHaarAnchorIndex)
    (hl : -1 < inner ℝ (ρ.embed (e o)) (ρ.generator a (ρ.embed (e o))))
    (hh : inner ℝ (ρ.embed (e o)) (ρ.generator a (ρ.embed (e o))) < -(1/2 : ℝ)) :
    ∃ v, inner ℝ v v = 1 ∧ inner ℝ (ρ.embed (e o)) v = 0 ∧
        (∃ t : ℝ, ρ.generator a (ρ.embed (e o)) =
            Real.cos t • ρ.embed (e o) + Real.sin t • v) ∧
        ∀ t : Real.Angle, planeAction (ρ.embed (e o)) v t ∈
            closure (Set.range (fun g : ρ.primitivePerms => (g.1 : E → E))) := by
    let u := ρ.embed (e o)
    let f := ρ.generator a
    let A := (ρ.wordEquiv (rootMirrorWord o)).toEquiv
    let B := f.toEquiv * A * f.toEquiv⁻¹
    have hu : inner ℝ u u = 1 := ρ.seed_unit
    have hw : inner ℝ (f u) (f u) = 1 := (f.inner_map_map u u).trans hu
    have ha : A ∈ ρ.primitivePerms := ρ.word_perm_mem _
    have hf : f.toEquiv ∈ ρ.primitivePerms := Subgroup.subset_closure ⟨a, rfl⟩
    have hb : B ∈ ρ.primitivePerms :=
        ρ.primitivePerms.mul_mem (ρ.primitivePerms.mul_mem hf ha) (ρ.primitivePerms.inv_mem hf)
    have hAu : ∀ x, A x = unitLineMirror u x := ρ.rootMirrorWord_apply hd
    have hBu (x : E) : B x = unitLineMirror (f u) x := by
        change f (A (f.symm x)) = unitLineMirror (f u) x
        rw [hAu, unitLineMirror, unitLineMirror, map_sub, map_smul, f.apply_symm_apply]
        have h := f.inner_map_map u (f.symm x)
        rw [f.apply_symm_apply] at h
        rw [h]
    have hq : ∃ q : ℚ, inner ℝ u (f u) = (q : ℝ) := by
        rcases ρ.native_seed_overlap_cases a with h | h | ⟨q, hq, _, _⟩
        · exact ⟨1, by rw [h]; norm_num⟩
        · exact ⟨-1, by rw [h]; norm_num⟩
        · exact ⟨q, hq⟩
    obtain ⟨q, hq⟩ := hq
    exact supported_circle_of_two_word_mirrors hu hw q hq hl hh ρ.primitivePerms
        ha hb hAu hBu

theorem native_tests_zero (x : H o)
    (hx : ∀ w, inner ℝ (ρ.wordEquiv w (ρ.embed x)) (ρ.embed (e o)) = 0) :
    x = omegaHaarCompletion_zero o := by
    apply p3st_primitive_seed_total
    intro w
    have h := hx w
    rw [ρ.word_apply_native, ρ.embed_pair, ← real_zero] at h
    exact real_injective h

end CompatibleWords

end CNNAComparison.PrimitiveClosure
