module

public import BoundaryTopology.ManifoldConditions

@[expose] public section

/-!
# Task 30 — the metric topology of an ordered-field-valued pseudo-distance

A small generic interface used by the barycentric edge-coordinate distance (and reusable for any
other `TOField`-valued distance of the project).  No new number system and no library topology:
the topology is a value of the Foundation structure `Topology X` (`BoundaryTopology.PrefixTopology`),
continuity is the Foundation `Topology.ContinuousOn`.

* `PseudoDist X K` — a `K`-valued pseudo-distance (zero on the diagonal, symmetric, nonnegative,
  triangle inequality); `absDist K` — the distance `|p − q|` of the ordered field itself;
* `Ball D x k` — the open ball of the dyadic radius `eps k`; `MOpen D U` — every point of `U` has a
  dyadic ball inside `U`; `topology D : Topology X` (the three topology axioms are proved);
* `ball_open` — metric balls are open (T1); `mopen_iff_radius` — dyadic radii can be replaced by
  arbitrary strictly positive radii in `K`;
* `open_saturated` — open sets cannot distinguish points at distance `𝟘` (T6: the topology lives on
  the extensional quotient of zero-distance points);
* `separate_of_pos` — two points with an explicit positive distance have disjoint open
  neighbourhoods (T2, witness form);
* `continuous_of_lipschitz` — `1`-Lipschitz maps are continuous (T3).
-/

open CSR CRing TOField
open TreeN (PathLE maxN)

namespace MetricTop

variable {X Y : Type} {K : Type} [TOField K]

/-- A `K`-valued pseudo-distance. -/
structure PseudoDist (X : Type) (K : Type) [TOField K] where
  d : X → X → K
  self : ∀ x, d x x = 𝟘
  symm : ∀ x y, d x y = d y x
  nonneg : ∀ x y, 𝟘 ≤ d x y
  tri : ∀ x y z, d x z ≤ d x y + d y z

/-- The distance `|p − q|` of the ordered field `K`. -/
def absDist (K : Type) [TOField K] : PseudoDist K K where
  d := dist
  self := dist_self
  symm := dist_comm
  nonneg := dist_nonneg
  tri := dist_triangle

/-- The open ball of dyadic radius `eps k`. -/
def Ball (D : PseudoDist X K) (x : X) (k : TreeN) (y : X) : Prop := D.d x y < eps k

/-- Metric openness: every point has a dyadic ball inside the set. -/
def MOpen (D : PseudoDist X K) (U : X → Prop) : Prop := ∀ x, U x → ∃ k : TreeN, ∀ y, Ball D x k y → U y

theorem ball_mono (D : PseudoDist X K) {x y : X} {k k' : TreeN} (h : PathLE k k')
    (hy : Ball D x k' y) : Ball D x k y :=
  lt_of_lt_of_le hy (eps_le_eps h)

theorem mem_ball_self (D : PseudoDist X K) (x : X) (k : TreeN) : Ball D x k x := by
  show D.d x x < eps k
  rw [D.self x]
  exact eps_pos k

/-- **The metric topology** of a pseudo-distance. -/
def topology (D : PseudoDist X K) : Topology X where
  IsOpen := MOpen D
  isOpen_univ := fun _ _ => ⟨TreeN.zero, fun _ _ => True.intro⟩
  isOpen_inter := fun U V hU hV x h => by
    obtain ⟨k1, h1⟩ := hU x h.1
    obtain ⟨k2, h2⟩ := hV x h.2
    exact ⟨maxN k1 k2, fun y hy => ⟨h1 y (ball_mono D (TreeN.le_maxN_left _ _) hy),
      h2 y (ball_mono D (TreeN.le_maxN_right _ _) hy)⟩⟩
  isOpen_union := fun _ F hF x h => by
    obtain ⟨i, hi⟩ := h
    obtain ⟨k, hk⟩ := hF i x hi
    exact ⟨k, fun y hy => ⟨i, hk y hy⟩⟩

theorem pos_sub_of_lt {a c : K} (h : a < c) : 𝟘 < c + -a := fun h' =>
  h (by
    have e := add_le_add_right a h'
    rw [zero_add, add_assoc, neg_add_cancel, add_zero] at e
    exact e)

theorem lt_of_add_lt_sub {a e c : K} (h : e < c + -a) : a + e < c := fun h' =>
  h (by
    have e2 := add_le_add_right (-a) h'
    rw [add_comm a e, add_assoc, add_neg_cancel, add_zero] at e2
    exact e2)

/-- **T1. Metric balls are open.** -/
theorem ball_open (D : PseudoDist X K) (x : X) (k : TreeN) : MOpen D (Ball D x k) := by
  intro y hy
  obtain ⟨j, hj⟩ := exists_eps_lt (pos_sub_of_lt hy)
  refine ⟨j, fun z hz => ?_⟩
  show D.d x z < eps k
  exact lt_of_le_of_lt (D.tri x y z) (lt_of_le_of_lt (add_le_add_left (D.d x y) (le_of_lt hz))
    (lt_of_add_lt_sub hj))

/-- Dyadic radii versus arbitrary strictly positive radii. -/
theorem mopen_iff_radius (D : PseudoDist X K) (U : X → Prop) :
    MOpen D U ↔ ∀ x, U x → ∃ r : K, 𝟘 < r ∧ ∀ y, D.d x y < r → U y := by
  constructor
  · intro h x hx
    obtain ⟨k, hk⟩ := h x hx
    exact ⟨eps k, eps_pos k, hk⟩
  · intro h x hx
    obtain ⟨r, hr, hU⟩ := h x hx
    obtain ⟨k, hk⟩ := exists_eps_lt hr
    exact ⟨k, fun y hy => hU y (lt_trans hy hk)⟩

/-- **T6. Open sets are saturated for zero distance.** -/
theorem open_saturated (D : PseudoDist X K) {U : X → Prop} (hU : MOpen D U) {x y : X} (hx : U x)
    (h0 : D.d x y = 𝟘) : U y := by
  obtain ⟨k, hk⟩ := hU x hx
  apply hk y
  show D.d x y < eps k
  rw [h0]
  exact eps_pos k

/-- **T2. Separation under an explicit positive distance.** -/
theorem separate_of_pos (D : PseudoDist X K) {x y : X} (h : 𝟘 < D.d x y) :
    ∃ U V : X → Prop, MOpen D U ∧ MOpen D V ∧ U x ∧ V y ∧ ∀ z, U z → V z → False := by
  obtain ⟨j, hj⟩ := exists_eps_lt h
  refine ⟨Ball D x (TreeN.succ j), Ball D y (TreeN.succ j), ball_open D x _, ball_open D y _,
    mem_ball_self D x _, mem_ball_self D y _, fun z hz1 hz2 => ?_⟩
  have hz2' : D.d z y < eps (TreeN.succ j) := by rw [D.symm z y]; exact hz2
  have h1 : D.d x y < eps j := by
    rw [← eps_succ_add j]
    exact lt_of_le_of_lt (D.tri x z y) (lt_of_lt_of_le
      (add_lt_add_of_le_of_lt (le_refl _) hz2') (add_le_add_right _ (le_of_lt hz1)))
  exact lt_irrefl _ (lt_trans h1 hj)

/-- Distinct points in the sense of a positive distance are distinct. -/
theorem ne_of_pos (D : PseudoDist X K) {x y : X} (h : 𝟘 < D.d x y) : x ≠ y := fun e => by
  rw [e, D.self y] at h
  exact lt_irrefl _ h

/-- `1`-Lipschitz maps. -/
def Lipschitz1 (D : PseudoDist X K) (E : PseudoDist Y K) (f : X → Y) : Prop :=
  ∀ x y, E.d (f x) (f y) ≤ D.d x y

/-- **T3. `1`-Lipschitz maps are continuous** (on the whole space). -/
theorem continuous_of_lipschitz {D : PseudoDist X K} {E : PseudoDist Y K} {f : X → Y}
    (hf : Lipschitz1 D E f) : Topology.ContinuousOn (topology D) (topology E) f (fun _ => True) := by
  intro W hW x hx
  obtain ⟨k, hk⟩ := hW (f x) hx.2
  exact ⟨k, fun y hy => ⟨True.intro, hk (f y) (lt_of_le_of_lt (hf x y) hy)⟩⟩

/-- Distance-preserving maps. -/
def Isometry (D : PseudoDist X K) (E : PseudoDist Y K) (f : X → Y) : Prop :=
  ∀ x y, E.d (f x) (f y) = D.d x y

/-- Under an isometry, the preimage of a metric-open set is metric-open and the image of a ball is
the ball of the image intersected with the image (the subspace topology is the metric topology). -/
theorem isometry_preimage_open {D : PseudoDist X K} {E : PseudoDist Y K} {f : X → Y}
    (hf : Isometry D E f) {W : Y → Prop} (hW : MOpen E W) : MOpen D (fun x => W (f x)) := by
  intro x hx
  obtain ⟨k, hk⟩ := hW (f x) hx
  exact ⟨k, fun y hy => hk (f y) (by show E.d (f x) (f y) < eps k; rw [hf x y]; exact hy)⟩

theorem isometry_ball {D : PseudoDist X K} {E : PseudoDist Y K} {f : X → Y} (hf : Isometry D E f)
    (x y : X) (k : TreeN) : Ball E (f x) k (f y) ↔ Ball D x k y := by
  show E.d (f x) (f y) < eps k ↔ D.d x y < eps k
  rw [hf x y]

end MetricTop

end
