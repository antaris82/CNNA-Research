import Rootless_Global.G686HaarResponseCommutant

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r181ResponseRel (p : OmegaNode TreeN.zero) (X Y : R181ResponseExpr) : Prop :=
  r181ResponseEval p X = r181ResponseEval p Y

def R181ResponseAlgebra (p : OmegaNode TreeN.zero) := Quot (r181ResponseRel p)

def r181AlgebraClass (p : OmegaNode TreeN.zero) (X : R181ResponseExpr) : R181ResponseAlgebra p := Quot.mk _ X

def r181AlgebraRep (p : OmegaNode TreeN.zero) : R181ResponseAlgebra p → R165Endo p :=
  Quot.lift (r181ResponseEval p) (fun _ _ h => h)

theorem r181AlgebraRep_injective (p : OmegaNode TreeN.zero) (A B : R181ResponseAlgebra p)
    (h : r181AlgebraRep p A = r181AlgebraRep p B) : A=B := by
  induction A using Quot.inductionOn with
  | _ X =>
    induction B using Quot.inductionOn with
    | _ Y => exact Quot.sound h

def r181AlgebraStar (p : OmegaNode TreeN.zero) : R181ResponseAlgebra p → R181ResponseAlgebra p :=
  Quot.lift (fun X => r181AlgebraClass p (r181ResponseStar X))
    (fun X Y h => Quot.sound (r181ResponseEval_star_congr p X Y h))

theorem r181AlgebraStar_involutive (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) :
    r181AlgebraStar p (r181AlgebraStar p A)=A := by
  induction A using Quot.inductionOn with
  | _ X =>
    change r181AlgebraClass p (r181ResponseStar (r181ResponseStar X)) = r181AlgebraClass p X
    rw [r181ResponseStar_involutive]

theorem r181AlgebraStar_adjoint (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p)
    (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r181AlgebraRep p A U) V = omegaHaarCompletion_pair p U (r181AlgebraRep p (r181AlgebraStar p A) V) := by
  induction A using Quot.inductionOn with
  | _ X => exact r181ResponseStar_pair p X U V

def r181AlgebraMul (p : OmegaNode TreeN.zero) : R181ResponseAlgebra p → R181ResponseAlgebra p → R181ResponseAlgebra p :=
  Quot.lift (fun X => Quot.lift (fun Y => r181AlgebraClass p (.product X Y)) (fun Y Z h => by
    apply Quot.sound
    change (fun U => r181ResponseEval p X (r181ResponseEval p Y U)) = (fun U => r181ResponseEval p X (r181ResponseEval p Z U))
    have he : r181ResponseEval p Y = r181ResponseEval p Z := h
    rw [he])) (fun X Y h => by
    funext B
    induction B using Quot.inductionOn with
    | _ Z =>
      apply Quot.sound
      change (fun U => r181ResponseEval p X (r181ResponseEval p Z U)) = (fun U => r181ResponseEval p Y (r181ResponseEval p Z U))
      have he : r181ResponseEval p X = r181ResponseEval p Y := h
      rw [he])

theorem r181AlgebraMul_rep (p : OmegaNode TreeN.zero) (A B : R181ResponseAlgebra p)
    (U : OmegaHaarNamedEnergyCompletion p) :
    r181AlgebraRep p (r181AlgebraMul p A B) U = r181AlgebraRep p A (r181AlgebraRep p B U) := by
  induction A using Quot.inductionOn with
  | _ X =>
    induction B using Quot.inductionOn with
    | _ Y => rfl

theorem r181AlgebraMul_assoc (p : OmegaNode TreeN.zero) (A B C : R181ResponseAlgebra p) :
    r181AlgebraMul p (r181AlgebraMul p A B) C = r181AlgebraMul p A (r181AlgebraMul p B C) := by
  apply r181AlgebraRep_injective p
  funext U
  simp only [r181AlgebraMul_rep]

theorem r181AlgebraStar_mul (p : OmegaNode TreeN.zero) (A B : R181ResponseAlgebra p) :
    r181AlgebraStar p (r181AlgebraMul p A B) = r181AlgebraMul p (r181AlgebraStar p B) (r181AlgebraStar p A) := by
  induction A using Quot.inductionOn with
  | _ X =>
    induction B using Quot.inductionOn with
    | _ Y => rfl

theorem r181Algebra_noncommutative (p : OmegaNode TreeN.zero) :
    ∃ A B : R181ResponseAlgebra p, r181AlgebraMul p A B ≠ r181AlgebraMul p B A := by
  obtain ⟨X,Y,h⟩ := r181ResponseEval_noncommuting p
  refine ⟨r181AlgebraClass p X,r181AlgebraClass p Y,?_⟩
  intro he
  exact h (congrArg (r181AlgebraRep p) he)

end Rootless
end LocalStar
