import Rootless_Global.G717HaarRegionalDynamics

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r186ZeroCommutator (p : OmegaNode TreeN.zero) (D : R165Endo p) (A : R181ResponseAlgebra p) : Prop :=
  ∀ U, D (r181AlgebraRep p A U) = r181AlgebraRep p A (D U)

theorem r186ZeroCommutator_scale (p : OmegaNode TreeN.zero) (D : R165Endo p)
    (hs : ∀ r U, D (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (D U))
    (A : R181ResponseAlgebra p) (ha : r186ZeroCommutator p D A) (r : TreeR QStar) :
    r186ZeroCommutator p D (r181AlgebraScale p r A) := by
  intro U
  rw [r181AlgebraScale_rep,r181AlgebraScale_rep,hs,ha U]

theorem r186StateDistance_no_bound (p : OmegaNode TreeN.zero) (D : R165Endo p)
    (hs : ∀ r U, D (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (D U))
    (U V : OmegaHaarNamedEnergyCompletion p) (A : R181ResponseAlgebra p) (ha : r186ZeroCommutator p D A)
    (hU : r185VectorState p U A = 𝟙) (hV : r185VectorState p V A = 𝟘) (B : TreeR QStar) :
    ∃ C : R181ResponseAlgebra p, r186ZeroCommutator p D C ∧ B < r185VectorState p U C + -r185VectorState p V C := by
  refine ⟨r181AlgebraScale p (B+𝟙) A,r186ZeroCommutator_scale p D hs A ha _,?_⟩
  rw [r185VectorState_scale,r185VectorState_scale,hU,hV,mul_one,mul_zero,neg_zero,add_zero]
  have h := TreeR.add_lt_add_right B (TreeR.zero_lt_one (K := QStar))
  rw [zero_add,add_comm (𝟙 : TreeR QStar) B] at h
  exact h

def r186BinaryAnchor : OmegaHaarAnchorIndex := ⟨r182CompressionRoot,TreeN.zero⟩

def r186FourQ : QStar := natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))

def r186BinarySeparation (p : OmegaNode TreeN.zero) : R181ResponseAlgebra p :=
  r181AlgebraScale p (TreeR.ofQ r186FourQ) (r181AlgebraClass p (.sector r186BinaryAnchor))

theorem r186BinarySeparation_values (p : OmegaNode TreeN.zero) :
    r185VectorState p (r163EdgeUnit p r182CompressionEdge0) (r186BinarySeparation p) = 𝟙 ∧
    r185VectorState p (r163EdgeUnit p r182CompressionEdge2) (r186BinarySeparation p) = 𝟘 := by
  have h0 : InL r182CompressionEdge0 r182CompressionEdges := Or.inl rfl
  have h2 : InL r182CompressionEdge2 r182CompressionEdges := Or.inr (Or.inl rfl)
  constructor
  · unfold r186BinarySeparation
    rw [r185VectorState_scale]
    change TreeR.ofQ r186FourQ * omegaHaarCompletion_pair p (r163EdgeUnit p r182CompressionEdge0)
      (omegaHaarCompletion_reminimize p r186BinaryAnchor (r163EdgeUnit p r182CompressionEdge0)) = 𝟙
    unfold r186BinaryAnchor
    rw [r182CompressionEntry_correct p TreeN.zero _ _ h0 h0,r182Compression_binary_entries.1,← TreeR.ofQ_mul]
    change TreeR.ofQ (r186FourQ * inv r186FourQ) = 𝟙
    have hq : r186FourQ ≠ 𝟘 := natCast_succ_ne_zero _
    rw [TField.mul_inv_cancel' hq,TreeR.ofQ_one]
  · unfold r186BinarySeparation
    rw [r185VectorState_scale]
    change TreeR.ofQ r186FourQ * omegaHaarCompletion_pair p (r163EdgeUnit p r182CompressionEdge2)
      (omegaHaarCompletion_reminimize p r186BinaryAnchor (r163EdgeUnit p r182CompressionEdge2)) = 𝟘
    unfold r186BinaryAnchor
    rw [r182CompressionEntry_correct p TreeN.zero _ _ h2 h2,r182Compression_binary_entries.2.2.2,TreeR.ofQ_zero,mul_zero]

theorem r186BinaryProjector_metric_unbounded (p : OmegaNode TreeN.zero) (B : TreeR QStar) :
    ∃ A : R181ResponseAlgebra p,
    r186ZeroCommutator p (omegaHaarCompletion_reminimize p r186BinaryAnchor) A ∧
    B < r185VectorState p (r163EdgeUnit p r182CompressionEdge0) A + -r185VectorState p (r163EdgeUnit p r182CompressionEdge2) A := by
  let D := omegaHaarCompletion_reminimize p r186BinaryAnchor
  have hs (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
      D (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (D U) := omegaHaarCompletion_reminimize_scale p _ U r
  have hc : r186ZeroCommutator p D (r186BinarySeparation p) := by
    unfold r186BinarySeparation
    exact r186ZeroCommutator_scale p D hs _ (fun _ => rfl) _
  exact r186StateDistance_no_bound p D hs _ _ _ hc (r186BinarySeparation_values p).1 (r186BinarySeparation_values p).2 B

end Rootless
end LocalStar
