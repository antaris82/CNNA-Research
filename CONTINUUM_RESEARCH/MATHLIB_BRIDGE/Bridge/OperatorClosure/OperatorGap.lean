import Bridge.OperatorClosure.ResponseRepresentation
import Mathlib.Analysis.InnerProductSpace.WeakOperatorTopology
import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
import Mathlib.Topology.Algebra.StarSubalgebra
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic
-- CL-19 (claim 9725807db8e846a5911af0ba1c602a6e): accepted candidate OperatorGap.lean, body verbatim; integrated as comparison module Bridge.OperatorClosure.OperatorGap.
-- Only import lines were renamed: intra-candidate imports to the Bridge module path; all other lines are unchanged.

open scoped InnerProductSpace CNNAComparison.OmegaPair

namespace CNNAComparison.CL19

open LocalStar LocalStar.Rootless LocalStar.Rootless.CL19 CNNAComparison.OmegaPair
open Set Topology

noncomputable section

abbrev WOp (p : Node) := Hilbert p →WOT[ℝ] Hilbert p
abbrev SOp (p : Node) := Hilbert p →Lₚₜ[ℝ] Hilbert p

def wot {p : Node} (A : Op p) : WOp p := ContinuousLinearMapWOT.ofCLM A

def sot {p : Node} (A : Op p) : SOp p :=
    ContinuousLinearMap.toPointwiseConvergenceCLM ℝ (RingHom.id ℝ) (Hilbert p) (Hilbert p) A

def sToW {p : Node} (A : SOp p) : WOp p := ContinuousLinearMapWOT.ofCLM A

theorem sToW_continuous (p : Node) : Continuous (sToW (p := p)) := by
    refine ContinuousLinearMapWOT.continuous_iff.2 (fun x y => ?_)
    exact continuous_const.inner ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℝ) (Hilbert p) x).continuous)

def regional (p : Node) (R : R185Region) : StarSubalgebra ℝ (WOp p) where
    carrier := {T | ∃ A, r185RegionAlgebra p R A ∧ wot (represent p A) = T}
    add_mem' := by
        rintro _ _ ⟨A,hA,rfl⟩ ⟨C,hC,rfl⟩
        exact ⟨r181AlgebraAdd p A C,r185RegionAlgebra_add p R A C hA hC,by rw [represent_add]; rfl⟩
    mul_mem' := by
        rintro _ _ ⟨A,hA,rfl⟩ ⟨C,hC,rfl⟩
        exact ⟨r181AlgebraMul p A C,r185RegionAlgebra_mul p R A C hA hC,by rw [represent_mul]; rfl⟩
    algebraMap_mem' := by
        intro r
        refine ⟨r181AlgebraScale p (realInput r) (r181AlgebraOne p),
          r185RegionAlgebra_scale p R _ _ (r185RegionAlgebra_one p R),?_⟩
        rw [represent_scale,represent_one,Algebra.algebraMap_eq_smul_one]
        rfl
    star_mem' := by
        rintro _ ⟨A,hA,rfl⟩
        exact ⟨r181AlgebraStar p A,r185RegionAlgebra_star p R A hA,by
          rw [represent_adjoint]
          rfl⟩

def global (p : Node) : StarSubalgebra ℝ (WOp p) := regional p (fun _ => True)

def wClosed (p : Node) (R : R185Region) : StarSubalgebra ℝ (WOp p) :=
    (regional p R).topologicalClosure

def sClosed (p : Node) (R : R185Region) : Set (SOp p) :=
    closure ((fun T : WOp p => sot T.toCLM) '' (regional p R : Set (WOp p)))

def relative (p : Node) (R : R185Region) : StarSubalgebra ℝ (WOp p) :=
    (global p).topologicalClosure ⊓ StarSubalgebra.centralizer ℝ (wClosed p R : Set (WOp p))

theorem global_exact (p : Node) :
    (global p : Set (WOp p)) = range (fun A => wot (represent p A)) := by
    ext T
    change (∃ A, r185RegionAlgebra p (fun _ => True) A ∧ wot (represent p A) = T) ↔ _
    refine ⟨fun ⟨A,_,hA⟩ => ⟨A,hA⟩,fun ⟨A,hA⟩ => ⟨A,?_,hA⟩⟩
    clear hA
    induction A using Quot.inductionOn with
    | _ X =>
        refine ⟨X,?_,rfl⟩
        induction X with
        | unit | sector => trivial
        | sum _ _ h₁ h₂ | product _ _ h₁ h₂ => exact ⟨h₁,h₂⟩
        | scale _ _ h => exact h

theorem sot_in_wot (p : Node) (R : R185Region) {T : SOp p} (h : T ∈ sClosed p R) :
    sToW T ∈ wClosed p R := by
    change sToW T ∈ closure (regional p R : Set (WOp p))
    apply (show MapsTo (sToW (p := p)) ((fun U : WOp p => sot U.toCLM) '' (regional p R : Set (WOp p)))
        (regional p R : Set (WOp p)) from ?_).closure (sToW_continuous p) h
    rintro _ ⟨U,hU,rfl⟩
    change wot (ContinuousLinearMapWOT.toCLM U) ∈ (regional p R : Set (WOp p))
    rw [wot,ContinuousLinearMapWOT.ofCLM_toCLM]
    exact hU

def witness (p o : Node) : WOp p := wot (sector p (ternary o))

private theorem witness_commutes (p o : Node) (T : WOp p) (h : T ∈ wClosed p (region o)) :
    T * witness p o = witness p o * T := by
    have hc : IsClosed {X : WOp p | X * witness p o = witness p o * X} :=
        isClosed_eq (continuous_mul_const _) (continuous_const_mul _)
    apply (closure_minimal (s := (regional p (region o) : Set (WOp p))) ?_ hc) h
    rintro _ ⟨A,hA,rfl⟩
    let C := r181AlgebraClass p (R181ResponseExpr.sector (ternary o))
    have hn := native_relative_member p o A hA
    have hh := congrArg (represent p) hn
    rw [represent_mul,represent_mul] at hh
    change sector p (ternary o) * represent p A = represent p A * sector p (ternary o) at hh
    exact congrArg wot hh.symm

theorem witness_relative (p o : Node) : witness p o ∈ relative p (region o) := by
    refine ⟨(global p).le_topologicalClosure ?_,?_⟩
    · exact ⟨r181AlgebraClass p (.sector (ternary o)),r185RegionAlgebra_sector p _ _ trivial,rfl⟩
    · exact (StarSubalgebra.mem_centralizer_iff ℝ).2
        (fun T h => ⟨witness_commutes p o T h,witness_commutes p o (star T) (star_mem h)⟩)

theorem wClosed_mono (p : Node) (R S : R185Region) (h : ∀ a, R a → S a) :
    wClosed p R ≤ wClosed p S := by
    apply closure_mono
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨A,r185RegionAlgebra_mono p R S h A hA,rfl⟩

private theorem complementary_commutation (p o : Node) (U V : WOp p)
    (hu : U ∈ wClosed p (region o)) (hv : V ∈ wClosed p (complement o)) :
    U * V = V * U := by
    have hc : IsClosed {X : WOp p | U * X = X * U} :=
        isClosed_eq (continuous_const_mul _) (continuous_mul_const _)
    apply (closure_minimal (s := (regional p (complement o) : Set (WOp p))) ?_ hc) hv
    rintro _ ⟨C,hC,rfl⟩
    have hr : IsClosed {X : WOp p | X * wot (represent p C) = wot (represent p C) * X} :=
        isClosed_eq (continuous_mul_const _) (continuous_const_mul _)
    exact (closure_minimal (s := (regional p (region o) : Set (WOp p))) (by
        rintro _ ⟨A,hA,rfl⟩
        have hn := congrArg (represent p) (r186Complement_commutant p (region o) C hC A hA)
        rw [represent_mul,represent_mul] at hn
        exact congrArg wot hn.symm) hr) hu

theorem complementary_le_relative (p o : Node) : wClosed p (complement o) ≤ relative p (region o) := by
    intro V hV
    refine ⟨wClosed_mono p (complement o) (fun _ => True) (fun _ _ => trivial) hV,?_⟩
    exact (StarSubalgebra.mem_centralizer_iff ℝ).2 (fun U hU =>
        ⟨complementary_commutation p o U V hU hV,complementary_commutation p o (star U) V (star_mem hU) hV⟩)

private def vector (p : Node) (a : Edge) : Hilbert p := embed p (r163EdgeUnit p a)

private theorem third_value : rationalValue thirdCount = 3 := by
    change rationalValue (CSR.one + (CSR.one + (CSR.one + CSR.zero)) : QStar) = 3
    rw [rational_add,rational_add,rational_add,rational_one,rational_zero]
    norm_num

theorem offdiag_value : realValue (TreeR.ofQ offdiag) = -(2:ℝ)/9 := by
    have ht : thirdCount ≠ (CSR.zero : QStar) :=
        TField.natCast_succ_ne_zero (TreeN.succ TreeN.one)
    have h := congrArg rationalValue (TField.mul_inv_cancel' ht)
    rw [rational_mul,third_value,rational_one] at h
    have hi : rationalValue (TField.inv thirdCount) = 1/3 := by linarith only [h]
    rw [real_ofQ,offdiag,rational_mul,rational_add,rational_add,rational_neg,hi,rational_one,rational_zero]
    norm_num

theorem gap_value : realValue (TreeR.ofQ gap) = (8:ℝ)/81 := by
    rw [gap,TreeR.ofQ_add,TreeR.ofQ_mul,real_add,real_mul,offdiag_value]
    norm_num

private theorem wot_pair_zero (p o : Node) (a : Edge)
    (ha : a = leftEdge o ∨ a = middleEdge o) (T : WOp p) (hT : T ∈ wClosed p (regionUnion o)) :
    ⟪vector p a,T (vector p (rightEdge o))⟫_ℝ = 0 := by
    let m (X : WOp p) := ⟪vector p a,X (vector p (rightEdge o))⟫_ℝ
    have hc : Continuous m :=
        ContinuousLinearMapWOT.continuous_inner_apply (f := id) continuous_id _ _
    apply (closure_minimal (s := (regional p (regionUnion o) : Set (WOp p))) ?_
        (isClosed_eq hc continuous_const)) hT
    rintro _ ⟨A,hA,rfl⟩
    change ⟪vector p a,represent p A (vector p (rightEdge o))⟫_ℝ = 0
    rw [vector,vector,represent_embed,embed_pair]
    obtain ⟨hl,hm⟩ := union_pair_zero p o A hA
    rcases ha with h | h
    · rw [h,hl,real_zero]
    · rw [h,hm,real_zero]

private theorem witness_pair (p o : Node) (a : Edge)
    (ha : a = leftEdge o ∨ a = middleEdge o) :
    ⟪vector p a,witness p o (vector p (rightEdge o))⟫_ℝ = -(2:ℝ)/9 := by
    change ⟪embed p (r163EdgeUnit p a),sector p (ternary o) (embed p (r163EdgeUnit p (rightEdge o)))⟫_ℝ = _
    rw [sector_embed,embed_pair]
    obtain ⟨hl,hm⟩ := ternary_pair p o
    rcases ha with h | h
    · rw [h,hl,offdiag_value]
    · rw [h,hm,offdiag_value]

theorem hilbert_two_bound (p : Node) (a b : Edge) (hab : a ≠ b) (z : Hilbert p) :
    (⟪vector p a,z⟫_ℝ)^2 + (⟪vector p b,z⟫_ℝ)^2 ≤ ‖z‖^2 := by
    refine UniformSpace.Completion.induction_on z (isClosed_le (by fun_prop) (by fun_prop)) ?_
    intro u
    change (⟪vector p a,embed p u⟫_ℝ)^2 + (⟪vector p b,embed p u⟫_ℝ)^2 ≤ ‖embed p u‖^2
    rw [vector,vector,embed_pair,embed_pair,← real_inner_self_eq_norm_sq,embed_pair,omegaHaarCompletion_pair_self,
        omegaHaarCompletion_pair_comm p (r163EdgeUnit p a) u,
        omegaHaarCompletion_pair_comm p (r163EdgeUnit p b) u]
    have h := (real_le _ _).1 (finite_two_bound p a b hab u)
    unfold r164EdgeCoord at h
    rw [real_add,real_mul,real_mul,← pow_two,← pow_two] at h
    exact h

theorem wot_vector_gap (p o : Node) (T : WOp p) (hT : T ∈ wClosed p (regionUnion o)) :
    (8:ℝ)/81 ≤ ‖(witness p o).toCLM (vector p (rightEdge o)) - T.toCLM (vector p (rightEdge o))‖^2 := by
    have hne : leftEdge o ≠ middleEdge o := fun h =>
        TreeN.succ_ne_zero TreeN.zero (congrArg Prod.snd h).symm
    let z := (witness p o).toCLM (vector p (rightEdge o)) - T.toCLM (vector p (rightEdge o))
    have h := hilbert_two_bound p (leftEdge o) (middleEdge o) hne z
    unfold z at h
    rw [inner_sub_right,inner_sub_right] at h
    change (⟪vector p (leftEdge o),witness p o (vector p (rightEdge o))⟫_ℝ -
        ⟪vector p (leftEdge o),T (vector p (rightEdge o))⟫_ℝ)^2 +
      (⟪vector p (middleEdge o),witness p o (vector p (rightEdge o))⟫_ℝ -
        ⟪vector p (middleEdge o),T (vector p (rightEdge o))⟫_ℝ)^2 ≤ _ at h
    rw [witness_pair p o _ (Or.inl rfl),witness_pair p o _ (Or.inr rfl),
        wot_pair_zero p o _ (Or.inl rfl) T hT,wot_pair_zero p o _ (Or.inr rfl) T hT] at h
    norm_num at h
    exact h

private theorem vector_norm (p : Node) (a : Edge) : ‖vector p a‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)).1
    rw [← real_inner_self_eq_norm_sq,vector,embed_pair,r163EdgeUnit_pair_self,real_one]
    norm_num

theorem wot_operator_gap (p o : Node) (T : WOp p) (hT : T ∈ wClosed p (regionUnion o)) :
    2 * Real.sqrt 2 / 9 ≤ ‖(witness p o).toCLM - T.toCLM‖ := by
    let C := (witness p o).toCLM - T.toCLM
    have h₀ := C.le_opNorm (vector p (rightEdge o))
    rw [vector_norm,mul_one] at h₀
    have h₁ : (8:ℝ)/81 ≤ ‖C (vector p (rightEdge o))‖^2 := wot_vector_gap p o T hT
    have h₂ : (8:ℝ)/81 ≤ ‖C‖^2 :=
        h₁.trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 h₀)
    change 2 * Real.sqrt 2 / 9 ≤ ‖C‖
    apply (sq_le_sq₀ (by positivity : 0 ≤ 2 * Real.sqrt 2 / 9) (norm_nonneg C)).1
    have hr : (2 * Real.sqrt 2 / 9)^2 = (8:ℝ)/81 := by
        rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
        norm_num
    rwa [hr]

theorem sot_operator_gap (p o : Node) (T : Op p) (hT : sot T ∈ sClosed p (regionUnion o)) :
    2 * Real.sqrt 2 / 9 ≤ ‖(witness p o).toCLM - T‖ :=
    wot_operator_gap p o (wot T) (sot_in_wot p _ hT)

theorem witness_outside_union (p o : Node) :
    witness p o ∉ wClosed p (regionUnion o) ∧ sot (witness p o).toCLM ∉ sClosed p (regionUnion o) := by
    have hpos : (0:ℝ) < 2 * Real.sqrt 2 / 9 := by positivity
    constructor
    · intro h
      have hh := wot_operator_gap p o (witness p o) h
      rw [sub_self,show ‖(0 : Op p)‖ = 0 from ContinuousLinearMap.opNorm_zero] at hh
      exact (not_le_of_gt hpos) hh
    · intro h
      have hh := sot_operator_gap p o (witness p o).toCLM h
      rw [sub_self,show ‖(0 : Op p)‖ = 0 from ContinuousLinearMap.opNorm_zero] at hh
      exact (not_le_of_gt hpos) hh

theorem complementary_lt_relative (p o : Node) : wClosed p (complement o) < relative p (region o) := by
    refine lt_of_le_not_ge (complementary_le_relative p o) (fun h => ?_)
    exact (witness_outside_union p o).1
        (wClosed_mono p (complement o) (regionUnion o) (fun _ ha => Or.inr ha) (h (witness_relative p o)))

end
end CNNAComparison.CL19

#print axioms CNNAComparison.CL19.sToW_continuous
#print axioms CNNAComparison.CL19.global_exact
#print axioms CNNAComparison.CL19.sot_in_wot
#print axioms CNNAComparison.CL19.witness_relative
#print axioms CNNAComparison.CL19.offdiag_value
#print axioms CNNAComparison.CL19.gap_value
#print axioms CNNAComparison.CL19.hilbert_two_bound
#print axioms CNNAComparison.CL19.wot_vector_gap
#print axioms CNNAComparison.CL19.wot_operator_gap
#print axioms CNNAComparison.CL19.sot_operator_gap
#print axioms CNNAComparison.CL19.witness_outside_union

#print axioms CNNAComparison.CL19.wClosed_mono
#print axioms CNNAComparison.CL19.complementary_le_relative
#print axioms CNNAComparison.CL19.complementary_lt_relative
