import Rootless_Global.G691HaarResponseAlgebraQuotient

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r181AlgebraOne (p : OmegaNode TreeN.zero) : R181ResponseAlgebra p := r181AlgebraClass p .unit

def r181AlgebraAdd (p : OmegaNode TreeN.zero) : R181ResponseAlgebra p → R181ResponseAlgebra p → R181ResponseAlgebra p :=
  Quot.lift (fun X => Quot.lift (fun Y => r181AlgebraClass p (.sum X Y)) (fun Y Z h => by
    apply Quot.sound
    change (fun U => omegaHaarCompletion_add p (r181ResponseEval p X U) (r181ResponseEval p Y U)) =
      (fun U => omegaHaarCompletion_add p (r181ResponseEval p X U) (r181ResponseEval p Z U))
    have he : r181ResponseEval p Y = r181ResponseEval p Z := h
    rw [he])) (fun X Y h => by
    funext B
    induction B using Quot.inductionOn with
    | _ Z =>
      apply Quot.sound
      change (fun U => omegaHaarCompletion_add p (r181ResponseEval p X U) (r181ResponseEval p Z U)) =
        (fun U => omegaHaarCompletion_add p (r181ResponseEval p Y U) (r181ResponseEval p Z U))
      have he : r181ResponseEval p X = r181ResponseEval p Y := h
      rw [he])

def r181AlgebraScale (p : OmegaNode TreeN.zero) (r : TreeR QStar) : R181ResponseAlgebra p → R181ResponseAlgebra p :=
  Quot.lift (fun X => r181AlgebraClass p (.scale r X)) (fun X Y h => by
    apply Quot.sound
    change (fun U => omegaHaarCompletion_scale p r (r181ResponseEval p X U)) =
      (fun U => omegaHaarCompletion_scale p r (r181ResponseEval p Y U))
    have he : r181ResponseEval p X = r181ResponseEval p Y := h
    rw [he])

def r181AlgebraZero (p : OmegaNode TreeN.zero) : R181ResponseAlgebra p := r181AlgebraScale p 𝟘 (r181AlgebraOne p)

theorem r181AlgebraAdd_rep (p : OmegaNode TreeN.zero) (A B : R181ResponseAlgebra p) (U : OmegaHaarNamedEnergyCompletion p) :
    r181AlgebraRep p (r181AlgebraAdd p A B) U = omegaHaarCompletion_add p (r181AlgebraRep p A U) (r181AlgebraRep p B U) := by
  induction A using Quot.inductionOn with
  | _ X =>
    induction B using Quot.inductionOn with
    | _ Y => rfl

theorem r181AlgebraScale_rep (p : OmegaNode TreeN.zero) (r : TreeR QStar) (A : R181ResponseAlgebra p) (U : OmegaHaarNamedEnergyCompletion p) :
    r181AlgebraRep p (r181AlgebraScale p r A) U = omegaHaarCompletion_scale p r (r181AlgebraRep p A U) := by
  induction A using Quot.inductionOn with
  | _ X => rfl

theorem r181AlgebraRep_add (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) (U V : OmegaHaarNamedEnergyCompletion p) :
    r181AlgebraRep p A (omegaHaarCompletion_add p U V) = omegaHaarCompletion_add p (r181AlgebraRep p A U) (r181AlgebraRep p A V) := by
  induction A using Quot.inductionOn with
  | _ X => exact r181ResponseEval_add p X U V

theorem r181AlgebraRep_scale (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) (r : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :
    r181AlgebraRep p A (omegaHaarCompletion_scale p r U) = omegaHaarCompletion_scale p r (r181AlgebraRep p A U) := by
  induction A using Quot.inductionOn with
  | _ X => exact r181ResponseEval_scale p X r U

theorem r181AlgebraOne_rep (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) :
    r181AlgebraRep p (r181AlgebraOne p) U=U := rfl

theorem r181AlgebraZero_rep (p : OmegaNode TreeN.zero) (U : OmegaHaarNamedEnergyCompletion p) :
    r181AlgebraRep p (r181AlgebraZero p) U=omegaHaarCompletion_zero p := by
  unfold r181AlgebraZero
  rw [r181AlgebraScale_rep,r181AlgebraOne_rep,omegaHaarCompletion_scale_zero]

theorem r181AlgebraAdd_assoc (p : OmegaNode TreeN.zero) (A B C : R181ResponseAlgebra p) :
    r181AlgebraAdd p (r181AlgebraAdd p A B) C = r181AlgebraAdd p A (r181AlgebraAdd p B C) := by
  apply r181AlgebraRep_injective p
  funext U
  simp only [r181AlgebraAdd_rep,omegaHaarCompletion_add_assoc]

theorem r181AlgebraAdd_comm (p : OmegaNode TreeN.zero) (A B : R181ResponseAlgebra p) :
    r181AlgebraAdd p A B = r181AlgebraAdd p B A := by
  apply r181AlgebraRep_injective p
  funext U
  rw [r181AlgebraAdd_rep,r181AlgebraAdd_rep,omegaHaarCompletion_add_comm]

theorem r181AlgebraAdd_zero (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) :
    r181AlgebraAdd p A (r181AlgebraZero p)=A := by
  apply r181AlgebraRep_injective p
  funext U
  rw [r181AlgebraAdd_rep,r181AlgebraZero_rep,omegaHaarCompletion_add_zero]

theorem r181AlgebraMul_one (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) :
    r181AlgebraMul p A (r181AlgebraOne p)=A := by
  apply r181AlgebraRep_injective p
  funext U
  rw [r181AlgebraMul_rep,r181AlgebraOne_rep]

theorem r181AlgebraOne_mul (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) :
    r181AlgebraMul p (r181AlgebraOne p) A=A := by
  apply r181AlgebraRep_injective p
  funext U
  rw [r181AlgebraMul_rep,r181AlgebraOne_rep]

theorem r181AlgebraMul_add (p : OmegaNode TreeN.zero) (A B C : R181ResponseAlgebra p) :
    r181AlgebraMul p A (r181AlgebraAdd p B C) = r181AlgebraAdd p (r181AlgebraMul p A B) (r181AlgebraMul p A C) := by
  apply r181AlgebraRep_injective p
  funext U
  simp only [r181AlgebraMul_rep,r181AlgebraAdd_rep,r181AlgebraRep_add]

theorem r181AlgebraAdd_mul (p : OmegaNode TreeN.zero) (A B C : R181ResponseAlgebra p) :
    r181AlgebraMul p (r181AlgebraAdd p A B) C = r181AlgebraAdd p (r181AlgebraMul p A C) (r181AlgebraMul p B C) := by
  apply r181AlgebraRep_injective p
  funext U
  simp only [r181AlgebraMul_rep,r181AlgebraAdd_rep]

theorem r181AlgebraStar_add (p : OmegaNode TreeN.zero) (A B : R181ResponseAlgebra p) :
    r181AlgebraStar p (r181AlgebraAdd p A B) = r181AlgebraAdd p (r181AlgebraStar p A) (r181AlgebraStar p B) := by
  induction A using Quot.inductionOn with
  | _ X =>
    induction B using Quot.inductionOn with
    | _ Y => rfl

theorem r181AlgebraStar_scale (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) (r : TreeR QStar) :
    r181AlgebraStar p (r181AlgebraScale p r A) = r181AlgebraScale p r (r181AlgebraStar p A) := by
  induction A using Quot.inductionOn with
  | _ X => rfl

theorem r181AlgebraStar_square_positive (p : OmegaNode TreeN.zero) (A : R181ResponseAlgebra p) (U : OmegaHaarNamedEnergyCompletion p) :
    𝟘 ≤ omegaHaarCompletion_pair p U (r181AlgebraRep p (r181AlgebraMul p (r181AlgebraStar p A) A) U) := by
  rw [r181AlgebraMul_rep,← r181AlgebraStar_adjoint p A U (r181AlgebraRep p A U)]
  exact omegaHaarCompletion_pair_nonneg p _

end Rootless
end LocalStar
