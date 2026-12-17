import Bridge.RealEvaluation
import Rootless_Global.G593HaarFiniteEdgeProjection
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.InnerProductSpace.Adjoint
-- CL-23 (claim afdbe38691664ecdaa90a8572f61037e): accepted candidate file candidates/CL-23/750b3db12c094864b6c10e8707029dcc/OmegaEdgeRealCarrier.lean, body verbatim; integrated as comparison module Bridge.EdgeCStar.OmegaEdgeRealCarrier.
-- No import line was renamed; all other lines are unchanged.

open scoped InnerProductSpace BigOperators
open LocalStar LocalStar.Rootless Energy ListOps

namespace CNNAComparison
noncomputable section

abbrev OmegaRealEdge := OmegaOrientedEdge TreeN.zero
abbrev OmegaRealHilbert := lp (fun _ : OmegaRealEdge => ℝ) 2

variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "B" => omegaHaarCompletion_pair p
local notation "E" => omegaHaarCompletion_energy p
local notation "C" => r164EdgeCoord p

def omegaRealCoeff (x : H) (e : OmegaRealEdge) : ℝ := realValue (C x e)

private theorem local_mem_iff {α : Type} (l : List α) (a : α) : InL a l ↔ a ∈ l := by
    induction l with
    | nil => exact ⟨False.elim, List.not_mem_nil⟩
    | cons b l ih =>
        change a = b ∨ InL a l ↔ a ∈ b::l
        rw [List.mem_cons, ih]

private theorem local_nodup_iff {α : Type} (l : List α) : NodupL l ↔ l.Nodup := by
    induction l with
    | nil => exact ⟨fun _ => List.nodup_nil, fun _ => trivial⟩
    | cons a l ih =>
        change (¬ InL a l ∧ NodupL l) ↔ (a::l).Nodup
        rw [List.nodup_cons, local_mem_iff, ih]

private theorem sample_energy_to_finset (x : H) (l : List OmegaRealEdge) (h : NodupL l) :
    realValue (omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p x).potential l)
      = ∑ e ∈ l.toFinset, omegaRealCoeff p x e ^ 2 := by
    classical
    induction l with
    | nil =>
        change realValue 𝟘 = _
        rw [real_zero, List.toFinset_nil, Finset.sum_empty]
    | cons e l ih =>
        have hn : e ∉ l.toFinset := fun hm => h.1 ((local_mem_iff l e).mpr (List.mem_toFinset.mp hm))
        change realValue (omegaRealEdgeCost (omegaHaarNamedEnergyCompletion_pinned p x).potential e +
          omegaRealEnergyOn (omegaHaarNamedEnergyCompletion_pinned p x).potential l) = _
        rw [real_add, ih h.2, List.toFinset_cons, Finset.sum_insert hn]
        unfold omegaRealEdgeCost omegaRealCoeff
        rw [← r164EdgeCoord_drop, real_mul, pow_two]

theorem omega_real_coeff_summable (x : H) : Summable (fun e => omegaRealCoeff p x e ^ 2) := by
    apply summable_of_sum_le (c := realValue (E x)) (fun e => sq_nonneg _)
    intro s
    have hn := (local_nodup_iff _).mpr s.nodup_toList
    have hb := (omegaHaarCompletion_energy_exact p x).1 _ ⟨s.toList,hn,rfl⟩
    have hh := (real_le _ _).mp hb
    rw [sample_energy_to_finset p x _ hn, Finset.toList_toFinset] at hh
    exact hh

theorem omega_real_energy_tsum (x : H) : (∑' e, omegaRealCoeff p x e ^ 2) = realValue (E x) := by
    apply le_antisymm
    · apply Real.tsum_le_of_sum_le (fun e => sq_nonneg _)
      intro s
      have hn := (local_nodup_iff _).mpr s.nodup_toList
      have hb := (real_le _ _).mp ((omegaHaarCompletion_energy_exact p x).1 _ ⟨s.toList,hn,rfl⟩)
      rwa [sample_energy_to_finset p x _ hn, Finset.toList_toFinset] at hb
    · let r := realInput (∑' e, omegaRealCoeff p x e ^ 2)
      have hr : E x ≤ r := (omegaHaarCompletion_energy_exact p x).2 _ (by
        rintro _ ⟨l,hl,rfl⟩
        apply (real_le _ _).mpr
        rw [sample_energy_to_finset p x _ hl, realInput_spec]
        exact (omega_real_coeff_summable p x).sum_le_tsum _ (fun e _ => sq_nonneg _))
      have hh := (real_le _ _).mp hr
      rwa [realInput_spec] at hh

def omegaRealEmbed (x : H) : OmegaRealHilbert := by
    refine ⟨omegaRealCoeff p x, (memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)).mpr ?_⟩
    have hs := omega_real_coeff_summable p x
    convert hs using 1
    funext e
    rw [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [Real.norm_eq_abs, sq_abs]

theorem omega_real_embed_energy (x : H) : ‖omegaRealEmbed p x‖ ^ 2 = realValue (E x) := by
    rw [← omega_real_energy_tsum p x, ← real_inner_self_eq_norm_sq, lp.inner_eq_tsum]
    apply tsum_congr
    intro e
    change ⟪omegaRealCoeff p x e,omegaRealCoeff p x e⟫_ℝ = _
    rw [Real.inner_apply, pow_two]

theorem omega_real_embed_injective : Function.Injective (omegaRealEmbed p) := by
    intro x y he
    apply r164EdgeCoord_ext p
    intro e
    exact real_injective (congrArg (fun z : OmegaRealHilbert => z e) he)

theorem omega_real_embed_zero : omegaRealEmbed p (omegaHaarCompletion_zero p) = 0 := by
    ext e
    change realValue (B (omegaHaarCompletion_zero p) (r163EdgeUnit p e)) = 0
    rw [omegaHaarCompletion_pair_zero_left, real_zero]

theorem omega_real_embed_add (x y : H) :
    omegaRealEmbed p (omegaHaarCompletion_add p x y) = omegaRealEmbed p x + omegaRealEmbed p y := by
    ext e
    change realValue (B (omegaHaarCompletion_add p x y) (r163EdgeUnit p e)) =
      realValue (B x (r163EdgeUnit p e)) + realValue (B y (r163EdgeUnit p e))
    rw [omegaHaarCompletion_pair_add_left, real_add]

theorem omega_real_embed_scale (r : TreeRStar) (x : H) :
    omegaRealEmbed p (omegaHaarCompletion_scale p r x) = realValue r • omegaRealEmbed p x := by
    ext e
    change realValue (B (omegaHaarCompletion_scale p r x) (r163EdgeUnit p e)) =
      realValue r * realValue (B x (r163EdgeUnit p e))
    rw [omegaHaarCompletion_pair_scale_left, real_mul]

theorem omega_real_embed_pair (x y : H) :
    realValue (B x y) = ⟪omegaRealEmbed p x,omegaRealEmbed p y⟫_ℝ := by
    have hh := omega_real_embed_energy p (omegaHaarCompletion_add p x y)
    rw [omega_real_embed_add, norm_add_sq_real, omega_real_embed_energy, omega_real_embed_energy,
      ← omegaHaarCompletion_pair_self p (omegaHaarCompletion_add p x y), ← omegaHaarCompletion_pair_self p x,
      ← omegaHaarCompletion_pair_self p y, omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_comm p y x, real_add, real_add, real_add] at hh
    linarith

def omegaRealImage : Submodule ℝ OmegaRealHilbert where
  carrier := Set.range (omegaRealEmbed p)
  zero_mem' := ⟨omegaHaarCompletion_zero p, omega_real_embed_zero p⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨omegaHaarCompletion_add p x y, omega_real_embed_add p x y⟩
  smul_mem' := by
    rintro r _ ⟨x,rfl⟩
    exact ⟨omegaHaarCompletion_scale p (realInput r) x, by
      rw [omega_real_embed_scale,realInput_spec]⟩

theorem omega_real_embed_unit (e : OmegaRealEdge) :
    omegaRealEmbed p (r163EdgeUnit p e) = lp.single 2 e (1 : ℝ) := by
    classical
    ext i
    change realValue (B (r163EdgeUnit p e) (r163EdgeUnit p i)) = _
    rw [lp.single_apply, Pi.single_apply]
    by_cases h : i = e
    · subst i
      rw [r163EdgeUnit_pair_self, real_one, ite_eq_left rfl]
    · rw [r163EdgeUnit_pair_distinct p e i h, real_zero, ite_eq_right h]

theorem omega_real_embed_dense : DenseRange (omegaRealEmbed p) := by
    classical
    let hb : HilbertBasis OmegaRealEdge ℝ OmegaRealHilbert :=
      HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ OmegaRealHilbert)
    have hm : Submodule.span ℝ (Set.range hb) ≤ omegaRealImage p := by
        apply Submodule.span_le.mpr
        rintro _ ⟨e,rfl⟩
        refine ⟨r163EdgeUnit p e, (omega_real_embed_unit p e).trans ?_⟩
        exact hb.repr_symm_single e
    apply dense_iff_closure_eq.mpr
    change ((omegaRealImage p).topologicalClosure : Set OmegaRealHilbert) = Set.univ
    have he := Submodule.topologicalClosure_mono hm
    rw [hb.dense_span] at he
    rw [top_unique he]
    rfl

end
end CNNAComparison
