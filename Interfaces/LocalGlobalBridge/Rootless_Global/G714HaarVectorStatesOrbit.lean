import Rootless_Global.G705HaarRegionalAlgebraNet
import Rootless_Global.G592HaarEdgeCoordinatePair

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r185VectorState (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p)
    (A : R181ResponseAlgebra p) : TreeR QStar := omegaHaarCompletion_pair p U (r181AlgebraRep p A U)

theorem r185VectorState_one (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_pair p U U = 𝟙) : r185VectorState p U (r181AlgebraOne p) = 𝟙 := h

theorem r185EdgeState_one (p : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    r185VectorState p (r163EdgeUnit p e) (r181AlgebraOne p) = 𝟙 :=
  r185VectorState_one p _ (r163EdgeUnit_pair_self p e)

theorem r185VectorState_add (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A B : R181ResponseAlgebra p) :
    r185VectorState p U (r181AlgebraAdd p A B) = r185VectorState p U A + r185VectorState p U B := by
  unfold r185VectorState
  rw [r181AlgebraAdd_rep,omegaHaarCompletion_pair_add_right]

theorem r185VectorState_scale (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A : R181ResponseAlgebra p) (r : TreeR QStar) :
    r185VectorState p U (r181AlgebraScale p r A) = r * r185VectorState p U A := by
  unfold r185VectorState
  rw [r181AlgebraScale_rep,omegaHaarCompletion_pair_scale_right]

theorem r185VectorState_star (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A : R181ResponseAlgebra p) :
    r185VectorState p U (r181AlgebraStar p A) = r185VectorState p U A := by
  unfold r185VectorState
  rw [← r181AlgebraStar_adjoint p A U U,omegaHaarCompletion_pair_comm p (r181AlgebraRep p A U) U]

theorem r185VectorState_pair (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A B : R181ResponseAlgebra p) :
    r185VectorState p U (r181AlgebraMul p (r181AlgebraStar p A) B) = omegaHaarCompletion_pair p (r181AlgebraRep p A U) (r181AlgebraRep p B U) := by
  unfold r185VectorState
  rw [r181AlgebraMul_rep,← r181AlgebraStar_adjoint p A U (r181AlgebraRep p B U)]

theorem r185VectorState_positive (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A : R181ResponseAlgebra p) :
    𝟘 ≤ r185VectorState p U (r181AlgebraMul p (r181AlgebraStar p A) A) := by
  rw [r185VectorState_pair]
  exact omegaHaarCompletion_pair_nonneg p _

theorem r185VectorState_null (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A : R181ResponseAlgebra p) :
    r185VectorState p U (r181AlgebraMul p (r181AlgebraStar p A) A) = 𝟘 ↔
      r181AlgebraRep p A U = omegaHaarCompletion_zero p := by
  rw [r185VectorState_pair]
  exact omegaHaarCompletion_pair_definite p _

def r185OrbitRel (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A B : R181ResponseAlgebra p) : Prop :=
  r181AlgebraRep p A U = r181AlgebraRep p B U

def R185StateOrbit (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) := Quot (r185OrbitRel p U)

def r185OrbitClass (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A : R181ResponseAlgebra p) : R185StateOrbit p U := Quot.mk _ A

def r185OrbitRep (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) : R185StateOrbit p U → OmegaHaarNamedEnergyCompletion p :=
  Quot.lift (fun A => r181AlgebraRep p A U) (fun _ _ h => h)

theorem r185OrbitRep_injective (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) : Function.Injective (r185OrbitRep p U) := by
  intro A B h
  induction A using Quot.inductionOn with
  | _ X =>
    induction B using Quot.inductionOn with
    | _ Y => exact Quot.sound h

def r185OrbitAct (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A : R181ResponseAlgebra p) : R185StateOrbit p U → R185StateOrbit p U :=
  Quot.lift (fun B => r185OrbitClass p U (r181AlgebraMul p A B)) (fun B C h => by
    apply Quot.sound
    change r181AlgebraRep p (r181AlgebraMul p A B) U = r181AlgebraRep p (r181AlgebraMul p A C) U
    rw [r181AlgebraMul_rep,r181AlgebraMul_rep,show r181AlgebraRep p B U = r181AlgebraRep p C U from h])

theorem r185OrbitAct_rep (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A : R181ResponseAlgebra p) (B : R185StateOrbit p U) :
    r185OrbitRep p U (r185OrbitAct p U A B) = r181AlgebraRep p A (r185OrbitRep p U B) := by
  induction B using Quot.inductionOn with
  | _ X => exact r181AlgebraMul_rep p A X U

theorem r185OrbitAct_mul (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (A B : R181ResponseAlgebra p) (C : R185StateOrbit p U) :
    r185OrbitAct p U (r181AlgebraMul p A B) C = r185OrbitAct p U A (r185OrbitAct p U B C) := by
  apply r185OrbitRep_injective p U
  rw [r185OrbitAct_rep,r185OrbitAct_rep,r185OrbitAct_rep,r181AlgebraMul_rep]

theorem r185Orbit_cyclic (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (C : R185StateOrbit p U) :
    ∃ A, r185OrbitAct p U A (r185OrbitClass p U (r181AlgebraOne p)) = C := by
  induction C using Quot.inductionOn with
  | _ X =>
    refine ⟨X,?_⟩
    apply r185OrbitRep_injective p U
    rw [r185OrbitAct_rep]
    change r181AlgebraRep p X (r181AlgebraRep p (r181AlgebraOne p) U) = r181AlgebraRep p X U
    rw [r181AlgebraOne_rep]

theorem r185OrbitAct_one (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) (C : R185StateOrbit p U) :
    r185OrbitAct p U (r181AlgebraOne p) C = C := by
  apply r185OrbitRep_injective p U
  rw [r185OrbitAct_rep,r181AlgebraOne_rep]

end Rootless
end LocalStar
