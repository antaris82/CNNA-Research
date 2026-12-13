import Phase3_0002.ArityChain
import Rootless_Global.G548HaarCompletionDiagonal

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

def p3cNamedProjection (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCauchy p) : OmegaHaarNamedEnergyCauchy p :=
  omegaHaarNamedStage_constant p (omegaHaarNamedReminimize p a A)

theorem p3c_named_projection_class (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCauchy p) :
    omegaHaarNamedEnergy_class p (p3cNamedProjection p a A) =
      omegaHaarCompletion_reminimize p a (omegaHaarNamedEnergy_class p A) := by
  change omegaHaarCompletion_includeNamed p (omegaHaarNamedReminimize p a A) =
    omegaHaarCompletion_includeUnion p (omegaHaarGlobalUnion_include a (omegaHaarNamedReminimize p a A).stage)
  exact r228_includeNamed_eq_union p _

theorem p3c_named_projection_pinned (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A : OmegaHaarNamedEnergyCauchy p) :
    omegaHaarNamedEnergyLimit p (p3cNamedProjection p a A) =
      omegaHaarNamedEnergyCompletion_pinned p (omegaHaarCompletion_reminimize p a (omegaHaarNamedEnergy_class p A)) :=
  congrArg (omegaHaarNamedEnergyCompletion_pinned p) (p3c_named_projection_class p a A)

theorem p3c_projection_sequence_complete (p : OmegaNode TreeN.zero) (a : TreeN → OmegaHaarAnchorIndex)
    (U : OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN)
    (h : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p
      (omegaHaarCompletion_reminimize p (a n) U)) μ) :
    ∃ L : OmegaHaarNamedEnergyCompletion p,
      OmegaHaarCompletionConverges p (fun n => omegaHaarCompletion_reminimize p (a n) U) L := by
  induction U using Quotient.ind with
  | _ A =>
    exact omegaHaarCompletion_complete_of_named p _ μ h
      (fun n => p3cNamedProjection p (a n) A) (fun n => p3c_named_projection_class p (a n) A)

def p3cEtaName (o : OmegaNode TreeN.zero) (b : TreeN) : R248Word b → OmegaHaarNamedEnergyCauchy o
  | [] => omegaHaarNamedStage_constant o (omegaHaarFiniteNamedStage ⟨o,TreeN.zero⟩ FinPot.zero
      (omegaHaarFiniteBalanced_zero (TreeN.succ (TreeN.succ TreeN.zero))))
  | c::π => omegaHaarNamedSum o (omegaHaarNamedScale o (constSeq (inv (r249P b))) (p3cEtaName o b π))
      (omegaHaarNamedStage_constant o (omegaHaarFiniteNamedStage (r249Base o b)
        (r228BlockPot b π (r249Amplitude b c)) (omegaHaarWordPot_balanced _)))

theorem p3c_eta_name_class (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    omegaHaarNamedEnergy_class o (p3cEtaName o b π) = r249Eta o b π := by
  induction π with
  | nil => rfl
  | cons c π ih =>
    rw [r249_eta_cons, ← ih] <;> rfl

def p3cArityNames (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) : OmegaHaarNamedEnergyCauchy o :=
  p3cNamedProjection o (r249Deep o b (b+n) π) (p3cEtaName o b π)

theorem p3c_arity_names_class (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) (n : TreeN) :
    omegaHaarNamedEnergy_class o (p3cArityNames o b π n) = p3bPathProjection o b (b+n) π := by
  unfold p3cArityNames p3bPathProjection
  rw [p3c_named_projection_class,p3c_eta_name_class]

theorem p3c_arity_names_cauchy (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyLimit o (p3cArityNames o b π n))
      (p3bArityModulus b (Word.depth π)) := by
  have he : (fun n => omegaHaarNamedEnergyLimit o (p3cArityNames o b π n)) =
      fun n => omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b (b+n) π) := by
    funext n
    exact congrArg (omegaHaarNamedEnergyCompletion_pinned o) (p3c_arity_names_class o b π n)
  rw [he]
  exact p3b_path_arity_cauchy o b π

def p3cArityLimitName (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) : OmegaHaarNamedEnergyCauchy o :=
  omegaHaarNamedDiagonal o (p3cArityNames o b π) (p3bArityModulus b (Word.depth π)) (p3c_arity_names_cauchy o b π)

def p3cArityLimit (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) : OmegaHaarNamedEnergyCompletion o :=
  omegaHaarNamedEnergy_class o (p3cArityLimitName o b π)

theorem p3c_arity_limit_converges (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    OmegaHaarCompletionConverges o (fun n => p3bPathProjection o b (b+n) π) (p3cArityLimit o b π) := by
  have he : (fun n => omegaHaarNamedEnergyLimit o (p3cArityNames o b π n)) =
      fun n => omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b (b+n) π) := by
    funext n
    exact congrArg (omegaHaarNamedEnergyCompletion_pinned o) (p3c_arity_names_class o b π n)
  unfold OmegaHaarCompletionConverges
  rw [← he]
  exact omegaHaarNamedDiagonal_strong o (p3cArityNames o b π) _ (p3c_arity_names_cauchy o b π)

theorem p3c_arity_limit_unique (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b)
    (L : OmegaHaarNamedEnergyCompletion o)
    (h : OmegaHaarCompletionConverges o (fun n => p3bPathProjection o b (b+n) π) L) :
    L = p3cArityLimit o b π :=
  omegaHaarCompletion_limit_unique o _ L _ h (p3c_arity_limit_converges o b π)

theorem p3c_arity_pinned_limit_exists (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    ∃ L : OmegaPinnedRealEnergyCarrier o, OmegaPinnedRealStrongConverges
      (fun n => omegaHaarNamedEnergyCompletion_pinned o (p3bPathProjection o b (b+n) π)) L :=
  ⟨omegaHaarNamedEnergyCompletion_pinned o (p3cArityLimit o b π),p3c_arity_limit_converges o b π⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cNamedProjection
#print axioms LocalStar.Rootless.p3c_named_projection_class
#print axioms LocalStar.Rootless.p3c_named_projection_pinned
#print axioms LocalStar.Rootless.p3c_projection_sequence_complete
#print axioms LocalStar.Rootless.p3cEtaName
#print axioms LocalStar.Rootless.p3c_eta_name_class
#print axioms LocalStar.Rootless.p3cArityNames
#print axioms LocalStar.Rootless.p3c_arity_names_class
#print axioms LocalStar.Rootless.p3c_arity_names_cauchy
#print axioms LocalStar.Rootless.p3cArityLimitName
#print axioms LocalStar.Rootless.p3cArityLimit
#print axioms LocalStar.Rootless.p3c_arity_limit_converges
#print axioms LocalStar.Rootless.p3c_arity_limit_unique
#print axioms LocalStar.Rootless.p3c_arity_pinned_limit_exists
