import ConsolidatedR78.BishopProjectiveClosure
import Phase3_0130.ArityCofinality
-- CL-215 (claim 61646e75621f4c9b8c34a3fcbd353523): accepted candidate file candidates/CL-215/61646e75621f4c9b8c34a3fcbd353523/ProjectiveDynamicsDraft.lean, body verbatim; integrated as native module Phase3_0217.CL215ProjectiveDynamics.

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar.Rootless.ProjectiveDynamics

open Energy

abbrev Node := OmegaNode TreeN.zero
abbrev H := OmegaHaarNamedEnergyCompletion
abbrev Name := OmegaHaarNamedEnergyCauchy
abbrev A := OmegaHaarAnchorIndex
abbrev P := omegaHaarCompletion_reminimize
abbrev cls := omegaHaarNamedEnergy_class

def schedule : R77CofinalSchedule where
  stage := p3dotOut
  mono := p3dot_out_monotone
  cofinal a := by
    obtain ⟨n,h⟩ := p3dot_out_cofinal a
    exact ⟨n,h n (TreeN.le_refl n)⟩

variable (p : Node) (S : A → H p → H p)

def Realizes (U : H p → H p) : Prop :=
  ∀ x a, P p a (U x) = S a (P p a x)

def Coherent : Prop :=
  ∀ x a d, OmegaHaarAnchorLE a d → P p a (S d (P p d x)) = S a (P p a x)

theorem necessary (U : H p → H p) (h : Realizes p S U) : Coherent p S := by
  intro x a d had
  rw [← h x d, ← h x a]
  exact omegaHaarCompletion_reminimize_nested_down p a d had (U x)

theorem unique (U V : H p → H p) (hu : Realizes p S U) (hv : Realizes p S V) :
    U = V := by
  funext x
  exact r75C_eq_of_all_projections_eq p _ _ fun a => (hu x a).trans (hv x a).symm

def bundle (h : Coherent p S) (x : H p) : R75ProjectionLimit p where
  components a := ⟨S a (P p a x), h x a a (omegaHaarAnchorLE_refl a)⟩
  compatible a d had := Subtype.ext (h x a d had)

structure Track (c : R77CofinalSchedule) where
  rep : Name p → TreeN → Name p
  represents : ∀ X n, cls p (rep X n) = S (c.stage n) (P p (c.stage n) (cls p X))
  modulus : Name p → TreeN → TreeN
  tail : ∀ X k n m, TreeN.PathLE (modulus X k) n → TreeN.PathLE (modulus X k) m →
    r73HaarSqDist p (cls p (rep X n)) (cls p (rep X m)) ≤ TreeR.ofQ (eps (K := QStar) k)

variable (c : R77CofinalSchedule) (D : Track p S c)

theorem tracked (X : Name p) :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyLimit p (D.rep X n))
      (D.modulus X) :=
  (r73_haarCauchy_iff_sqDist p (fun n => cls p (D.rep X n)) (D.modulus X)).mpr (D.tail X)

def diagonal (X : Name p) : Name p :=
  omegaHaarNamedDiagonal p (D.rep X) (D.modulus X) (tracked p S c D X)

theorem matches_bundle (h : Coherent p S) (X : Name p) :
    r75D_globalToProjective p (cls p (diagonal p S c D X)) = bundle p S h (cls p X) := by
  apply r77C_limit_has_projections p c
  have he : (fun n => cls p (D.rep X n)) =
      (fun n => ((bundle p S h (cls p X)).components (c.stage n)).val) :=
    funext (D.represents X)
  rw [← he]
  exact omegaHaarNamedDiagonal_strong p (D.rep X) (D.modulus X) (tracked p S c D X)

def step (h : Coherent p S) : H p → H p :=
  Quotient.lift (fun X => cls p (diagonal p S c D X)) (by
    intro X Y e
    have eq : cls p X = cls p Y := Quotient.sound e
    apply r75D_globalToProjective_injective p
    rw [matches_bundle p S c D h X, matches_bundle p S c D h Y, eq])

theorem restricts (h : Coherent p S) : Realizes p S (step p S c D h) := by
  intro x a
  induction x using Quotient.ind with
  | _ X =>
    exact congrArg (fun y : R75ProjectionLimit p => (y.components a).val)
      (matches_bundle p S c D h X)

include D in
theorem existence_iff : (∃ U, Realizes p S U) ↔ Coherent p S := by
  constructor
  · intro ⟨U,hu⟩
    exact necessary p S U hu
  · intro h
    exact ⟨step p S c D h,restricts p S c D h⟩

theorem independent (d : R77CofinalSchedule) (E : Track p S d) (h : Coherent p S) :
    step p S c D h = step p S d E h :=
  unique p S _ _ (restricts p S c D h) (restricts p S d E h)

def run (U : H p → H p) (x : H p) : TreeN → H p
  | [] => x
  | _ :: n => U (run U x n)

theorem iterates (U : H p → H p) (hu : Realizes p S U) (x : H p) (a : A) (n : TreeN) :
    P p a (run p U x n) = run p (S a) (P p a x) n := by
  induction n with
  | nil => rfl
  | cons _ n ih => rw [run,run,hu,ih]

theorem factors (U : H p → H p) (a : A) :
    (∃ L : H p → H p, ∀ x, P p a (U x) = L (P p a x)) ↔
      ∀ x y, P p a x = P p a y → P p a (U x) = P p a (U y) := by
  constructor
  · intro ⟨L,h⟩ x y e
    rw [h x,h y,e]
  · intro h
    exact ⟨fun z => P p a (U z), fun x =>
      h x (P p a x) (omegaHaarCompletion_reminimize_idem p a x).symm⟩

theorem aligned (U : H p → H p) (a d : A) (had : OmegaHaarAnchorLE a d)
    (L M : H p → H p) (i j : TreeN)
    (ha : ∀ x, P p a (run p U x i) = L (P p a x))
    (hd : ∀ x, P p d (run p U x j) = M (P p d x))
    (m n : TreeN) (sync : ∀ x, run p (fun y => run p U y i) x m =
      run p (fun y => run p U y j) x n) (x : H p) :
    P p a (run p M (P p d x) n) = run p L (P p a x) m := by
  have it (V F : H p → H p) (b : A) (hv : ∀ y, P p b (V y) = F (P p b y)) (k : TreeN) :
      P p b (run p V x k) = run p F (P p b x) k := by
    induction k with
    | nil => rfl
    | cons _ k ih => rw [run,run,hv,ih]
  rw [← it (fun y => run p U y j) M d hd n,← it (fun y => run p U y i) L a ha m,
    sync x]
  exact omegaHaarCompletion_reminimize_nested_down p a d had _

variable {Time : Type} (F : Time → A → H p → H p)
  (data : ∀ t, Track p (F t) c) (compat : ∀ t, Coherent p (F t))

def flow (t : Time) : H p → H p := step p (F t) c (data t) (compat t)

theorem identity_iff (z : Time) :
    (∀ x, flow p c F data compat z x = x) ↔
      ∀ x a, F z a (P p a x) = P p a x := by
  have hz := restricts p (F z) c (data z) (compat z)
  constructor
  · intro h x a
    exact (hz x a).symm.trans (congrArg (P p a) (h x))
  · intro h x
    exact r75C_eq_of_all_projections_eq p _ _ fun a => (hz x a).trans (h x a)

theorem composition_iff (s t u : Time) :
    (∀ x, flow p c F data compat u x =
      flow p c F data compat t (flow p c F data compat s x)) ↔
    ∀ x a, F u a (P p a x) = F t a (F s a (P p a x)) := by
  have h (r : Time) : Realizes p (F r) (flow p c F data compat r) :=
    restricts p (F r) c (data r) (compat r)
  constructor
  · intro e x a
    rw [← h u x a,e x,h t,h s]
  · intro e x
    apply r75C_eq_of_all_projections_eq p
    intro a
    change P p a (flow p c F data compat u x) = P p a (flow p c F data compat t (flow p c F data compat s x))
    rw [h u,h t,h s,e]

theorem run_add (U : H p → H p) (x : H p) (m n : TreeN) :
    run p U x (m + n) = run p U (run p U x n) m := by
  induction m with
  | nil => rfl
  | cons c m ih => rw [TreeN.cons_add,run,run,ih]

theorem run_mul (U : H p → H p) (x : H p) (i m : TreeN) :
    run p (fun y => run p U y i) x m = run p U x (m * i) := by
  induction m with
  | nil => rfl
  | cons c m ih => rw [run,ih,TreeN.cons_mul,run_add]

theorem common_tick (U : H p → H p) (a d : A) (had : OmegaHaarAnchorLE a d)
    (L M : H p → H p) (i j : TreeN)
    (ha : ∀ x, P p a (run p U x i) = L (P p a x))
    (hd : ∀ x, P p d (run p U x j) = M (P p d x))
    (m n : TreeN) (counts : m * i = n * j) (x : H p) :
    P p a (run p M (P p d x) n) = run p L (P p a x) m := by
  apply aligned p U a d had L M i j ha hd m n _ x
  intro y
  rw [run_mul, run_mul, counts]

end LocalStar.Rootless.ProjectiveDynamics
