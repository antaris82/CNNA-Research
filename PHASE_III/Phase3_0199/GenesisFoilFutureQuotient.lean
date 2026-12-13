import LocalStar.InformationFibers
import TreeNumbers.PathNaturals

namespace LocalStar.Rootless

section Future
variable {X Y Z : Type}

def ffFoilHistory (read : X → Y) (step : X → X) (x : X) (n : TreeN) : Y :=
  read (UnaryPath.iterate step n x)

private theorem ff_foil_future_iterate_step (step : X → X) (n : TreeN) (x : X) :
    UnaryPath.iterate step n (step x) = UnaryPath.iterate step (TreeN.succ n) x := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    exact congrArg step ih

theorem ff_foil_future_shift (read : X → Y) (step : X → X) (x : X) (n : TreeN) :
    ffFoilHistory read step (step x) n = ffFoilHistory read step x (TreeN.succ n) :=
  congrArg read (ff_foil_future_iterate_step step n x)

theorem ff_foil_future_fibre_invariant (read : X → Y) (step : X → X) (x y : X)
    (h : ffFoilHistory read step x = ffFoilHistory read step y) :
    ffFoilHistory read step (step x) = ffFoilHistory read step (step y) := by
  funext n
  rw [ff_foil_future_shift,ff_foil_future_shift]
  exact congrArg (fun f => f (TreeN.succ n)) h

abbrev FFFoilFuture (read : X → Y) (step : X → X) :=
  LocalStar.Info.FiberQ (ffFoilHistory read step)

def ffFoilFutureStep (read : X → Y) (step : X → X) :
    FFFoilFuture read step → FFFoilFuture read step :=
  Quot.lift (fun x => LocalStar.Info.FiberQ.mk (ffFoilHistory read step) (step x))
    (fun x y h => LocalStar.Info.FiberQ.sound (ff_foil_future_fibre_invariant read step x y h))

def ffFoilFutureRead (read : X → Y) (step : X → X) : FFFoilFuture read step → Y :=
  fun q => LocalStar.Info.FiberQ.toY (ffFoilHistory read step) q TreeN.zero

theorem ff_foil_future_step_mk (read : X → Y) (step : X → X) (x : X) :
    ffFoilFutureStep read step (LocalStar.Info.FiberQ.mk (ffFoilHistory read step) x) =
      LocalStar.Info.FiberQ.mk (ffFoilHistory read step) (step x) := rfl

theorem ff_foil_future_read_mk (read : X → Y) (step : X → X) (x : X) :
    ffFoilFutureRead read step (LocalStar.Info.FiberQ.mk (ffFoilHistory read step) x) = read x := rfl

theorem ff_foil_future_refinement (read : X → Y) (step : X → X)
    (encode : X → Z) (top : Z → Z) (observe : Z → Y)
    (hstep : ∀ x, encode (step x) = top (encode x))
    (hread : ∀ x, read x = observe (encode x)) (x y : X) (h : encode x = encode y) :
    ffFoilHistory read step x = ffFoilHistory read step y := by
  have hi (n : TreeN) : encode (UnaryPath.iterate step n x) = encode (UnaryPath.iterate step n y) := by
    induction n with
    | nil => exact h
    | cons u n ih =>
      change encode (step (UnaryPath.iterate step n x)) = encode (step (UnaryPath.iterate step n y))
      rw [hstep (UnaryPath.iterate step n x),hstep (UnaryPath.iterate step n y),ih]
  funext n
  change read (UnaryPath.iterate step n x) = read (UnaryPath.iterate step n y)
  rw [hread (UnaryPath.iterate step n x),hread (UnaryPath.iterate step n y),hi]

theorem ff_foil_future_refinement_class (read : X → Y) (step : X → X)
    (encode : X → Z) (top : Z → Z) (observe : Z → Y)
    (hstep : ∀ x, encode (step x) = top (encode x))
    (hread : ∀ x, read x = observe (encode x)) (x y : X) (h : encode x = encode y) :
    LocalStar.Info.FiberQ.mk (ffFoilHistory read step) x =
      LocalStar.Info.FiberQ.mk (ffFoilHistory read step) y :=
  LocalStar.Info.FiberQ.sound (ff_foil_future_refinement read step encode top observe hstep hread x y h)

end Future
end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_future_shift
#print axioms LocalStar.Rootless.ff_foil_future_fibre_invariant
#print axioms LocalStar.Rootless.ff_foil_future_step_mk
#print axioms LocalStar.Rootless.ff_foil_future_read_mk
#print axioms LocalStar.Rootless.ff_foil_future_refinement
#print axioms LocalStar.Rootless.ff_foil_future_refinement_class
