import Phase3_0151.SideChildHidden
import Phase3_0100.GlobalCommutant
import Bridge.RealEvaluation
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
-- CL-20 (claim 6a4d62cade094fc1b31892a421066dd5): accepted candidate SectorIndependence.lean, body verbatim; integrated as comparison module Bridge.SectorIndependence.SectorIndependence.
-- No import line was renamed; all other lines are unchanged.

open scoped InnerProductSpace

namespace CNNAComparison.CL20

open LocalStar LocalStar.Rootless

local notation "Node" => OmegaNode TreeN.zero
local notation "Cut" => OmegaHaarAnchorIndex
local notation "Native" => OmegaHaarNamedEnergyCompletion
local notation "readCut" => omegaHaarCompletion_reminimize

theorem unit_in_cut (p : Node) (a : Cut) :
    ∃ x : Native p, readCut p a x = x ∧ omegaHaarCompletion_pair p x x = CSR.one := by
    let c : Child (r248Arity a.b) := Child.first (TreeN.zero_lt_succ _)
    exact ⟨p3cxEtaAt p a [c],p3cx_eta_at_fixed p a [c],p3cx_eta_at_root_unit p a c⟩

theorem binary_outside_child_disjoint (u : Node) :
    R251EdgeDisjoint ⟨u, TreeN.zero⟩
        ⟨omegaStep TreeN.zero u (TreeN.succ (TreeN.succ TreeN.zero)), TreeN.zero⟩ := by
    apply p3sh_unadmitted_disjoint
    exact TreeN.lt_irrefl _

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

local notation "Op" => (H →L[ℂ] H)

def IsFactor (N : VonNeumannAlgebra H) : Prop :=
    ∀ z : Op, z ∈ N → z ∈ N.commutant → ∃ t : ℂ, z = t • (1 : Op)

private def orbitVectors (N : VonNeumannAlgebra H) (P : Op) : Set H :=
    {v | ∃ a : Op, a ∈ N ∧ ∃ x : H, v = a (P x)}

private def orbit (N : VonNeumannAlgebra H) (P : Op) : Submodule ℂ H :=
    (Submodule.span ℂ (orbitVectors N P)).topologicalClosure

private theorem seed_in_orbit (N : VonNeumannAlgebra H) (P : Op) (x : H) :
    P x ∈ orbit N P := by
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    exact ⟨1,one_mem N,x,(one_apply_eq_self (P x)).symm⟩

private theorem preserve_orbit (N : VonNeumannAlgebra H) (P T : Op)
    (h : ∀ v ∈ orbitVectors N P, T v ∈ orbitVectors N P) :
    ∀ y ∈ orbit N P, T y ∈ orbit N P := by
    let S := Submodule.span ℂ (orbitVectors N P)
    let K := orbit N P
    have hc : IsClosed (K : Set H) := S.isClosed_topologicalClosure
    have hle : S ≤ K.comap T.toLinearMap := by
        apply Submodule.span_le.mpr
        intro v hv
        exact Submodule.le_topologicalClosure _ (Submodule.subset_span (h v hv))
    exact fun y hy => S.topologicalClosure_minimal hle (hc.preimage T.continuous) hy

theorem factor_orthogonal_pair_impossible (N : VonNeumannAlgebra H)
    (hf : IsFactor N) (P Q : Op) (hP : P ∈ N) (hQ : Q ∈ N.commutant)
    (hp : P ≠ 0) (hq : Q ≠ 0) (hz : P * Q = 0) : False := by
    let K := orbit N P
    have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).isComplete.completeSpace_coe
    let E : Op := K.starProjection
    have he : IsStarProjection E := isStarProjection_starProjection
    have hr : E.range = K := Submodule.range_starProjection K
    have hE : E ∈ N := by
        apply (VonNeumannAlgebra.IsStarProjection.mem_iff he N).mpr
        intro T hT
        rw [hr]
        apply (Module.End.mem_invtSubmodule T.toLinearMap).mpr
        apply preserve_orbit
        rintro v ⟨a,ha,x,rfl⟩
        have hTa := (VonNeumannAlgebra.mem_commutant_iff.mp hT) a ha
        have hTP := (VonNeumannAlgebra.mem_commutant_iff.mp hT) P hP
        refine ⟨a,ha,T x,?_⟩
        calc
            T (a (P x)) = a (T (P x)) :=
                congrArg (fun A : Op => A (P x)) hTa.symm
            _ = a (P (T x)) := congrArg a (congrArg (fun A : Op => A x) hTP.symm)
    have hEc : E ∈ N.commutant := by
        apply (VonNeumannAlgebra.IsStarProjection.mem_iff he N.commutant).mpr
        rw [VonNeumannAlgebra.commutant_commutant]
        intro T hT
        rw [hr]
        apply (Module.End.mem_invtSubmodule T.toLinearMap).mpr
        apply preserve_orbit
        rintro v ⟨a,ha,x,rfl⟩
        exact ⟨T*a,mul_mem hT ha,x,rfl⟩
    have hEP : E * P = P := by
        ext x
        exact (Submodule.starProjection_eq_self_iff (K := K)).mpr (seed_in_orbit N P x)
    have hQK : K ≤ Q.ker := by
        have hQP : Q * P = 0 := ((VonNeumannAlgebra.mem_commutant_iff.mp hQ) P hP).symm.trans hz
        apply Submodule.topologicalClosure_minimal _ _ Q.isClosed_ker
        apply Submodule.span_le.mpr
        rintro v ⟨a,ha,x,rfl⟩
        have hQa := (VonNeumannAlgebra.mem_commutant_iff.mp hQ) a ha
        have hQPx : Q (P x) = 0 := congrArg (fun A : Op => A x) hQP
        change Q (a (P x)) = 0
        calc
            Q (a (P x)) = a (Q (P x)) := congrArg (fun A : Op => A (P x)) hQa.symm
            _ = 0 := by rw [hQPx,map_zero]
    have hQE : Q * E = 0 := by
        ext x
        exact hQK (Submodule.starProjection_apply_mem K x)
    obtain ⟨t,ht⟩ := hf E hE hEc
    by_cases h0 : t = 0
    · apply hp
      rw [ht,h0,zero_smul,zero_mul] at hEP
      exact hEP.symm
    · apply hq
      rw [ht,mul_smul_comm,mul_one] at hQE
      exact (smul_eq_zero.mp hQE).resolve_left h0

theorem no_intermediate_factor (R S : VonNeumannAlgebra H) (P Q : Op)
    (hP : P ∈ R) (hQ : Q ∈ S) (hp : P ≠ 0) (hq : Q ≠ 0) (hz : P * Q = 0) :
    ¬ ∃ N : VonNeumannAlgebra H, R ≤ N ∧ N ≤ S.commutant ∧ IsFactor N := by
    rintro ⟨N,hRN,hNS,hN⟩
    apply factor_orthogonal_pair_impossible N hN P Q (hRN hP) _ hp hq hz
    exact VonNeumannAlgebra.mem_commutant_iff.mpr fun T hT =>
        ((VonNeumannAlgebra.mem_commutant_iff.mp (hNS hT)) Q hQ).symm

def vectorValue (u : H) (A : Op) : ℂ := ⟪u,A u⟫_ℂ

omit [CompleteSpace H] in
theorem no_product_value (P Q : Op) (u v : H) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hp : P u = u) (hq : Q v = v) (hz : P * Q = 0) :
    ¬ ∃ ω : Op → ℂ, ω 0 = 0 ∧ ω (P * Q) = vectorValue u P * vectorValue v Q := by
    rintro ⟨ω,h0,hω⟩
    rw [hz,h0,vectorValue,vectorValue,hp,hq,inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K,hu,hv] at hω
    norm_num at hω

theorem no_positive_sharp_pair {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A]
    (P Q : A) (hp : IsStarProjection P) (hq : IsStarProjection Q) (hz : P * Q = 0)
    (ω : A →ₗ[ℂ] ℂ) (h1 : ω 1 = 1) (hpos : ∀ z : A, 0 ≤ (ω (star z * z)).re)
    (hP : ω P = 1) (hQ : ω Q = 1) : False := by
    let r := 1 - (P+Q)
    have hr := (hp.add hq hz).one_sub
    have ho := hpos r
    rw [show star r = r from hr.isSelfAdjoint.star_eq,
        show r * r = r from hr.isIdempotentElem] at ho
    dsimp only [r] at ho
    rw [map_sub,map_add,h1,hP,hQ] at ho
    norm_num at ho

structure CompatiblePair (p : Node) (a d : Cut) (P Q : Op) where
    embed : Native p → H
    dense_span : Dense ((Submodule.span ℂ (Set.range embed) : Submodule ℂ H) : Set H)
    zero : embed (omegaHaarCompletion_zero p) = 0
    pairing : ∀ x y, ⟪embed x,embed y⟫_ℂ = (realValue (omegaHaarCompletion_pair p x y) : ℂ)
    left : ∀ x, P (embed x) = embed (readCut p a x)
    right : ∀ x, Q (embed x) = embed (readCut p d x)

omit [CompleteSpace H] in
private theorem zero_on_dense_generators {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {X : Type*} (e : X → H) (hd : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (T : H →L[ℂ] F) (h : ∀ x, T (e x) = 0) : T = 0 := by
    have hs : Submodule.span ℂ (Set.range e) ≤ T.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨x,rfl⟩
        exact h x
    have hh := closure_minimal hs T.isClosed_ker
    rw [hd.closure_eq] at hh
    ext x
    have hx : x ∈ T.ker := hh (Set.mem_univ x)
    exact hx

omit [CompleteSpace H] in
theorem compatible_unit_norm (p : Node) (a d : Cut) (P Q : Op) (C : CompatiblePair p a d P Q)
    (x : Native p) (h : omegaHaarCompletion_pair p x x = CSR.one) : ‖C.embed x‖ = 1 := by
    have he := C.pairing x x
    rw [h,real_one,inner_self_eq_norm_sq_to_K] at he
    change (Complex.ofReal ‖C.embed x‖) ^ 2 = Complex.ofReal 1 at he
    rw [← Complex.ofReal_pow] at he
    have hr : ‖C.embed x‖ ^ 2 = (1:ℝ) := Complex.ofReal_injective he
    nlinarith only [hr,norm_nonneg (C.embed x)]

private theorem compatible_cut_projection (p : Node) (a : Cut) (T : Op) (e : Native p → H)
    (hd : Dense (Submodule.span ℂ (Set.range e) : Set H))
    (hp : ∀ x y, ⟪e x,e y⟫_ℂ = (realValue (omegaHaarCompletion_pair p x y) : ℂ))
    (hT : ∀ x, T (e x) = e (readCut p a x)) :
    IsStarProjection T := by
    constructor
    · apply sub_eq_zero.mp
      apply zero_on_dense_generators e hd
      intro x
      change T (T (e x)) - T (e x) = 0
      rw [hT,hT,omegaHaarCompletion_reminimize_idem,sub_self]
    · change star T = T
      apply sub_eq_zero.mp
      apply zero_on_dense_generators e hd
      intro x
      let z := (star T - T) (e x)
      have hz : ∀ y, ⟪e y,z⟫_ℂ = 0 := by
          intro y
          change ⟪e y,(star T) (e x) - T (e x)⟫_ℂ = 0
          rw [inner_sub_right,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_right,
              hT,hT,hp,hp,omegaHaarCompletion_reminimize_selfAdjoint,sub_self]
      have hinner : innerSL ℂ z = 0 := by
          apply zero_on_dense_generators e hd
          intro y
          rw [innerSL_apply_apply,← inner_conj_symm,hz]
          exact map_zero (starRingEnd ℂ)
      have hzz := congrArg (fun A : H →L[ℂ] ℂ => A z) hinner
      rw [innerSL_apply_apply,zero_apply] at hzz
      exact inner_self_eq_zero.mp hzz

theorem represented_projections (p : Node) (a d : Cut) (P Q : Op)
    (C : CompatiblePair p a d P Q) : IsStarProjection P ∧ IsStarProjection Q :=
    ⟨compatible_cut_projection p a P C.embed C.dense_span C.pairing C.left,
        compatible_cut_projection p d Q C.embed C.dense_span C.pairing C.right⟩

omit [CompleteSpace H] in
theorem represented_pair (p : Node) (a d : Cut) (P Q : Op)
    (C : CompatiblePair p a d P Q) (hd : R251EdgeDisjoint a d) :
    P * Q = 0 ∧ (∃ u : H, ‖u‖ = 1 ∧ P u = u) ∧ (∃ v : H, ‖v‖ = 1 ∧ Q v = v) := by
    constructor
    · apply zero_on_dense_generators C.embed C.dense_span
      intro x
      change P (Q (C.embed x)) = 0
      rw [C.right,C.left,omegaHaarCompletion_reminimize_disjoint_zero p a d x hd,C.zero]
    · obtain ⟨u,hu,hen⟩ := unit_in_cut p a
      obtain ⟨v,hv,hem⟩ := unit_in_cut p d
      exact ⟨⟨C.embed u,compatible_unit_norm p a d P Q C u hen,by rw [C.left,hu]⟩,
          ⟨C.embed v,compatible_unit_norm p a d P Q C v hem,by rw [C.right,hv]⟩⟩

theorem sector_obstruction (p : Node) (a d : Cut) (R S : VonNeumannAlgebra H) (P Q : Op)
    (C : CompatiblePair p a d P Q) (hd : R251EdgeDisjoint a d) (hP : P ∈ R) (hQ : Q ∈ S) :
    (¬ ∃ N : VonNeumannAlgebra H, R ≤ N ∧ N ≤ S.commutant ∧ IsFactor N) ∧
        ∃ u v : H, ‖u‖ = 1 ∧ ‖v‖ = 1 ∧
            ¬ ∃ ω : Op → ℂ, ω 0 = 0 ∧ ω (P*Q) = vectorValue u P * vectorValue v Q := by
    obtain ⟨hz,⟨u,hu,hpu⟩,⟨v,hv,hqv⟩⟩ := represented_pair p a d P Q C hd
    have hp : P ≠ 0 := by
        intro h
        rw [h,zero_apply] at hpu
        rw [← hpu,norm_zero] at hu
        norm_num at hu
    have hq : Q ≠ 0 := by
        intro h
        rw [h,zero_apply] at hqv
        rw [← hqv,norm_zero] at hv
        norm_num at hv
    exact ⟨no_intermediate_factor R S P Q hP hQ hp hq hz,
        u,v,hu,hv,no_product_value P Q u v hu hv hpu hqv hz⟩

theorem sector_no_common_positive (p : Node) (a d : Cut) (P Q : Op)
    (C : CompatiblePair p a d P Q) (hd : R251EdgeDisjoint a d) (J : StarSubalgebra ℂ Op)
    (hP : P ∈ J) (hQ : Q ∈ J) (ω : J →ₗ[ℂ] ℂ) (h1 : ω 1 = 1)
    (hpos : ∀ A : J, 0 ≤ (ω (star A * A)).re) (hvP : ω ⟨P,hP⟩ = 1) (hvQ : ω ⟨Q,hQ⟩ = 1) :
    False := by
    obtain ⟨hp,hq⟩ := represented_projections p a d P Q C
    have hz := (represented_pair p a d P Q C hd).1
    let P' : J := ⟨P,hP⟩
    let Q' : J := ⟨Q,hQ⟩
    have hp' : IsStarProjection P' :=
        isStarProjection_iff'.mpr ⟨Subtype.ext hp.isIdempotentElem,Subtype.ext hp.isSelfAdjoint.star_eq⟩
    have hq' : IsStarProjection Q' :=
        isStarProjection_iff'.mpr ⟨Subtype.ext hq.isIdempotentElem,Subtype.ext hq.isSelfAdjoint.star_eq⟩
    exact no_positive_sharp_pair P' Q' hp' hq' (Subtype.ext hz) ω h1 hpos hvP hvQ

end

end CNNAComparison.CL20
#print axioms CNNAComparison.CL20.unit_in_cut
#print axioms CNNAComparison.CL20.binary_outside_child_disjoint
#print axioms CNNAComparison.CL20.factor_orthogonal_pair_impossible
#print axioms CNNAComparison.CL20.no_intermediate_factor
#print axioms CNNAComparison.CL20.no_product_value
#print axioms CNNAComparison.CL20.no_positive_sharp_pair
#print axioms CNNAComparison.CL20.compatible_unit_norm
#print axioms CNNAComparison.CL20.represented_projections
#print axioms CNNAComparison.CL20.represented_pair
#print axioms CNNAComparison.CL20.sector_obstruction
#print axioms CNNAComparison.CL20.sector_no_common_positive
