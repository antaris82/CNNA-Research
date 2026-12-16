import LocalStar.PathInformation

open ListOps
namespace LocalStar.ResidualTraceDraft

variable {O K : Type}

def residual (L : K → Word O → Prop) (w : Word O) : K → Word O → Prop :=
  fun k v => L k (appL w v)

def extend (w : Word O) (o : O) : Word O := appL w [o]

theorem residual_extend (L : K → Word O → Prop) (o : O) {u w : Word O}
    (h : residual L u = residual L w) : residual L (extend u o) = residual L (extend w o) := by
  funext k v
  change L k (appL (appL u [o]) v) = L k (appL (appL w [o]) v)
  rw [appL_assoc, appL_assoc]
  exact congrArg (fun r : K → Word O → Prop => r k (o :: v)) h

abbrev TraceQ (L : K → Word O → Prop) := Info.FiberQ (residual L)

def advance (L : K → Word O → Prop) (o : O) : TraceQ L → TraceQ L :=
  Quot.lift (fun w => Info.FiberQ.mk (residual L) (extend w o))
    (fun _ _ h => Info.FiberQ.sound (residual_extend L o h))

def read (L : K → Word O → Prop) (q : TraceQ L) (k : K) : Prop :=
  Info.FiberQ.toY (residual L) q k []

theorem read_mk (L : K → Word O → Prop) (w : Word O) (k : K) :
    read L (Info.FiberQ.mk (residual L) w) k = L k w := by
  change L k (appL w []) = L k w
  rw [appL_nil]

theorem advance_mk (L : K → Word O → Prop) (w : Word O) (o : O) :
    advance L o (Info.FiberQ.mk (residual L) w) = Info.FiberQ.mk (residual L) (extend w o) := rfl

theorem residual_coarsest (L : K → Word O → Prop) (R : Word O → Word O → Prop)
    (obs : ∀ {u w}, R u w → ∀ k, L k u ↔ L k w)
    (step : ∀ {u w}, R u w → ∀ o, R (extend u o) (extend w o))
    {u w : Word O} (h : R u w) : residual L u = residual L w := by
  have aux (v : Word O) : ∀ {a b : Word O}, R a b → ∀ k, L k (appL a v) ↔ L k (appL b v) := by
    induction v with
    | nil =>
      intro a b hab k
      rw [appL_nil, appL_nil]
      exact obs hab k
    | cons o v ih =>
      intro a b hab k
      have he := ih (step hab o) k
      change L k (appL (appL a [o]) v) ↔ L k (appL (appL b [o]) v) at he
      rw [appL_assoc, appL_assoc] at he
      exact he
  funext k v
  exact propext (aux v h k)

inductive Entry : Type where
  | electron | positron | muon | antimuon

def completePair (k : Bool) (w : Word Entry) : Prop :=
  w = (if k then [.muon, .antimuon] else [.electron, .positron]) ∨
  w = (if k then [.antimuon, .muon] else [.positron, .electron])

theorem same_current_different_future :
    (∀ k, completePair k [] ↔ completePair k [.electron]) ∧
      residual completePair [] ≠ residual completePair [.electron] := by
  constructor
  · intro k
    cases k <;> constructor <;> intro h <;> rcases h with h | h <;> cases h
  · intro h
    have he := congrArg (fun r : Bool → Word Entry → Prop => r false [.positron]) h
    have hp : residual completePair [.electron] false [.positron] := Or.inl rfl
    have hn : residual completePair [] false [.positron] := Eq.mp he.symm hp
    rcases hn with hn | hn <;> cases hn

end LocalStar.ResidualTraceDraft
