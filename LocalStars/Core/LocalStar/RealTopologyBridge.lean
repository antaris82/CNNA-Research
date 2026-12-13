module

public import BoundaryTopology.RealLineManifold
public import TreeAnalysis.CompletenessStrength

@[expose] public section

/-!
# Task 30 — nontrivial continuity theorems for the interval topology of `TreeR K`

Everything is about the existing interval topology `TreeR.realTopology K` (Foundation,
`BoundaryTopology.ManifoldConditions`); no new topology on the line is introduced.  The only new
topological construction is the product topology `prodTopology` of two Foundation topologies,
needed to state continuity of addition.

* **R4** `ball_open` — the dyadic balls are open; `isOpen_iff_intervals` — the open intervals
  `(a, b)` form a basis of the topology;
* **R1** `translate_open`, `translateChart` — translations are homeomorphisms (a chart with both
  maps continuous);
* **R2** `neg_open`, `negChart` — negation is a homeomorphism;
* **R3** `prodTopology`, `add_continuous` — addition is continuous `TreeR K × TreeR K → TreeR K`;
* **R5** `separate_of_apart` — points with an apartness witness have disjoint open
  neighbourhoods;
* **R6** `ball_rclose`, `rclose_ball` — the balls are compatible with the dyadic closeness
  predicate `RClose`;
* **interval connectedness** `intervalsConnected_iff_origin` — `IntervalsConnected K` reduces to
  the connectedness of the balls around `0` (translation invariance).  The connectedness itself
  remains **OPEN**: it is not derived here, and no independence claim is made.
-/

open ListOps Word CSR CRing TOField TreeR Topology
open TreeN (succ)

namespace TreeR

variable {K : Type} [TOField K]

theorem neg_lt_neg' {a b : TreeR K} (h : a < b) : -b < -a := by
  rw [lt_def] at h ⊢
  rw [neg_neg, CSR.add_comm]
  exact h

theorem add_lt_add_left' {a b : TreeR K} (c : TreeR K) (h : a < b) : c + a < c + b := by
  rw [CSR.add_comm c a, CSR.add_comm c b]
  exact add_lt_add_right c h

theorem add_lt_add' {a b c d : TreeR K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right c h1) (add_lt_add_left' b h2)

/-! ## R4: balls and intervals -/

/-- **R4.** Dyadic balls are open. -/
theorem ball_open (x : TreeR K) (k : TreeN) : (realTopology K).IsOpen (Ball x k) :=
  (realTopology K).isOpen_inter _ _ (lt_open_right (x + -ofQ (eps k))) (lt_open_left (x + ofQ (eps k)))

/-- Open intervals are open. -/
theorem interval_open (a b : TreeR K) : (realTopology K).IsOpen (fun y => a < y ∧ y < b) :=
  (realTopology K).isOpen_inter _ _ (lt_open_right a) (lt_open_left b)

/-- **R4. The open intervals form a basis** of the interval topology. -/
theorem isOpen_iff_intervals (U : TreeR K → Prop) :
    (realTopology K).IsOpen U ↔
      ∀ x, U x → ∃ a b : TreeR K, a < x ∧ x < b ∧ ∀ y, a < y → y < b → U y := by
  constructor
  · intro hU x hx
    obtain ⟨k, hk⟩ := hU x hx
    exact ⟨x + -ofQ (eps k), x + ofQ (eps k), sub_eps_lt x k, lt_add_eps x k,
      fun y h1 h2 => hk y ⟨h1, h2⟩⟩
  · intro h x hx
    obtain ⟨a, b, ha, hb, hab⟩ := h x hx
    obtain ⟨k, hk⟩ := interval_open a b x ⟨ha, hb⟩
    exact ⟨k, fun y hy => hab y (hk y hy).1 (hk y hy).2⟩

/-! ## R1: translations -/

theorem ball_translate {x y : TreeR K} {k : TreeN} (a : TreeR K) (h : Ball x k y) :
    Ball (x + a) k (y + a) := by
  constructor
  · have := add_lt_add_right a h.1
    rw [CSR.add_right_comm] at this
    exact this
  · have := add_lt_add_right a h.2
    rw [CSR.add_right_comm] at this
    exact this

theorem add_neg_cancel_right' (y a : TreeR K) : y + a + -a = y := by
  rw [CSR.add_assoc, add_neg_cancel, add_zero]

/-- **R1.** Preimages of open sets under a translation are open. -/
theorem translate_open {U : TreeR K → Prop} (hU : (realTopology K).IsOpen U) (a : TreeR K) :
    (realTopology K).IsOpen (fun y => U (y + a)) := by
  intro x hx
  obtain ⟨k, hk⟩ := hU (x + a) hx
  exact ⟨k, fun y hy => hk (y + a) (ball_translate a hy)⟩

/-- **R1. Translations are homeomorphisms** of the line (a global chart, inverse `· + -a`). -/
def translateChart (a : TreeR K) : Chart (realTopology K) (realTopology K) where
  U := fun _ => True
  V := fun _ => True
  U_open := (realTopology K).isOpen_univ
  V_open := (realTopology K).isOpen_univ
  f := fun x => x + a
  g := fun y => y + -a
  maps_f := fun _ _ => True.intro
  maps_g := fun _ _ => True.intro
  gf := fun x _ => add_neg_cancel_right' x a
  fg := fun y _ => by
    show y + -a + a = y
    rw [CSR.add_assoc, neg_add_cancel, add_zero]
  f_cont := fun W hW x hx => by
    obtain ⟨k, hk⟩ := translate_open hW a x hx.2
    exact ⟨k, fun y hy => ⟨True.intro, hk y hy⟩⟩
  g_cont := fun W hW x hx => by
    obtain ⟨k, hk⟩ := translate_open hW (-a) x hx.2
    exact ⟨k, fun y hy => ⟨True.intro, hk y hy⟩⟩

/-! ## R2: negation -/

theorem ball_neg {x y : TreeR K} {k : TreeN} (h : Ball x k y) : Ball (-x) k (-y) := by
  constructor
  · have := neg_lt_neg' h.2
    rw [neg_add] at this
    exact this
  · have := neg_lt_neg' h.1
    rw [neg_add, neg_neg] at this
    exact this

/-- **R2.** Preimages of open sets under negation are open. -/
theorem neg_open {U : TreeR K → Prop} (hU : (realTopology K).IsOpen U) :
    (realTopology K).IsOpen (fun y => U (-y)) := by
  intro x hx
  obtain ⟨k, hk⟩ := hU (-x) hx
  exact ⟨k, fun y hy => hk (-y) (ball_neg hy)⟩

/-- **R2. Negation is a homeomorphism** of the line (an involutive global chart). -/
def negChart (K : Type) [TOField K] : Chart (realTopology K) (realTopology K) where
  U := fun _ => True
  V := fun _ => True
  U_open := (realTopology K).isOpen_univ
  V_open := (realTopology K).isOpen_univ
  f := fun x => -x
  g := fun y => -y
  maps_f := fun _ _ => True.intro
  maps_g := fun _ _ => True.intro
  gf := fun x _ => neg_neg x
  fg := fun y _ => neg_neg y
  f_cont := fun W hW x hx => by
    obtain ⟨k, hk⟩ := neg_open hW x hx.2
    exact ⟨k, fun y hy => ⟨True.intro, hk y hy⟩⟩
  g_cont := fun W hW x hx => by
    obtain ⟨k, hk⟩ := neg_open hW x hx.2
    exact ⟨k, fun y hy => ⟨True.intro, hk y hy⟩⟩

/-! ## R3: continuity of addition -/

/-- The product topology of two Foundation topologies (open boxes as basis). -/
def prodTopology {X Y : Type} (TX : Topology X) (TY : Topology Y) : Topology (X × Y) where
  IsOpen := fun W => ∀ p, W p → ∃ U V, TX.IsOpen U ∧ TY.IsOpen V ∧ U p.1 ∧ V p.2 ∧
    ∀ x y, U x → V y → W (x, y)
  isOpen_univ := fun _ _ => ⟨fun _ => True, fun _ => True, TX.isOpen_univ, TY.isOpen_univ,
    True.intro, True.intro, fun _ _ _ _ => True.intro⟩
  isOpen_inter := fun W1 W2 h1 h2 p hp => by
    obtain ⟨U1, V1, hU1, hV1, hpU1, hpV1, hb1⟩ := h1 p hp.1
    obtain ⟨U2, V2, hU2, hV2, hpU2, hpV2, hb2⟩ := h2 p hp.2
    exact ⟨fun x => U1 x ∧ U2 x, fun y => V1 y ∧ V2 y, TX.isOpen_inter _ _ hU1 hU2,
      TY.isOpen_inter _ _ hV1 hV2, ⟨hpU1, hpU2⟩, ⟨hpV1, hpV2⟩,
      fun x y hx hy => ⟨hb1 x y hx.1 hy.1, hb2 x y hx.2 hy.2⟩⟩
  isOpen_union := fun _ F hF p hp => by
    obtain ⟨i, hi⟩ := hp
    obtain ⟨U, V, hU, hV, hpU, hpV, hb⟩ := hF i p hi
    exact ⟨U, V, hU, hV, hpU, hpV, fun x y hx hy => ⟨i, hb x y hx hy⟩⟩

theorem ofQ_eps_half (k : TreeN) :
    ofQ (eps (K := K) (succ k)) + ofQ (eps (succ k)) = ofQ (eps k) := by
  rw [← ofQ_add, eps_succ_add]

theorem ball_add {x y x' y' : TreeR K} {k : TreeN} (hx : Ball x (succ k) x')
    (hy : Ball y (succ k) y') : Ball (x + y) k (x' + y') := by
  constructor
  · have := add_lt_add' hx.1 hy.1
    rw [CSR.add_add_add_comm, ← neg_add, ofQ_eps_half] at this
    exact this
  · have := add_lt_add' hx.2 hy.2
    rw [CSR.add_add_add_comm, ofQ_eps_half] at this
    exact this

/-- **R3. Addition is continuous** for the product of the interval topologies. -/
theorem add_continuous :
    ContinuousOn (prodTopology (realTopology K) (realTopology K)) (realTopology K)
      (fun p => p.1 + p.2) (fun _ => True) := by
  intro W hW p hp
  obtain ⟨k, hk⟩ := hW (p.1 + p.2) hp.2
  exact ⟨Ball p.1 (succ k), Ball p.2 (succ k), ball_open _ _, ball_open _ _, mem_ball_self _ _,
    mem_ball_self _ _, fun x y hx hy => ⟨True.intro, hk (x + y) (ball_add hx hy)⟩⟩

/-! ## R5, R6 -/

/-- **R5. Separation under an apartness witness.** -/
theorem separate_of_apart {x y : TreeR K} (h : RApart x y) :
    ∃ U V : TreeR K → Prop, (realTopology K).IsOpen U ∧ (realTopology K).IsOpen V ∧
      U x ∧ V y ∧ ∀ w, U w → V w → False := by
  cases h with
  | inl hlt => exact separate_of_lt hlt
  | inr hgt =>
    obtain ⟨U, V, hU, hV, hy, hx, hd⟩ := separate_of_lt hgt
    exact ⟨V, U, hV, hU, hx, hy, fun w h1 h2 => hd w h2 h1⟩

/-- **R6.** Points of the ball `Ball x k` are `eps k`-close to `x`. -/
theorem ball_rclose {x y : TreeR K} {k : TreeN} (h : Ball x k y) : RClose x y (eps k) := by
  refine ⟨?_, le_of_lt h.2⟩
  have := add_lt_add_right (ofQ (eps k)) h.1
  rw [CSR.add_assoc, neg_add_cancel, add_zero] at this
  exact le_of_lt this

/-- **R6.** Points `eps (k+1)`-close to `x` lie in the ball `Ball x k`. -/
theorem rclose_ball {x y : TreeR K} {k : TreeN} (h : RClose x y (eps (succ k))) : Ball x k y := by
  have hlt : ofQ (eps (K := K) (succ k)) < ofQ (eps k) := ofQ_lt_ofQ (eps_succ_lt k)
  constructor
  · have h1 : x ≤ y + ofQ (eps (succ k)) := h.1
    have h2 := lt_of_le_of_lt h1 (add_lt_add_left' y hlt)
    have h3 := add_lt_add_right (-ofQ (eps k)) h2
    rw [CSR.add_assoc, add_neg_cancel, add_zero] at h3
    exact h3
  · exact lt_of_le_of_lt h.2 (add_lt_add_left' x hlt)

/-! ## Interval connectedness: reduction to the origin -/

theorem ball_zero_iff (x : TreeR K) (k : TreeN) (y : TreeR K) :
    Ball 𝟘 k y → Ball x k (y + x) := fun h => by
  have := ball_translate x h
  rw [CSR.zero_add] at this
  exact this

theorem ball_to_zero {x y : TreeR K} {k : TreeN} (h : Ball x k y) : Ball 𝟘 k (y + -x) := by
  have := ball_translate (-x) h
  rw [add_neg_cancel] at this
  exact this

/-- **Translation reduction**: the open intervals of `TreeR K` are connected iff the balls around
`0` are.  (The connectedness itself is not proved here: OPEN.) -/
theorem intervalsConnected_iff_origin :
    IntervalsConnected K ↔ ∀ k : TreeN, (realTopology K).Connected (Ball 𝟘 k) := by
  constructor
  · intro h k
    exact h 𝟘 k
  · intro h x k U V hU hV hcov hdis ⟨u, hu, hUu⟩ ⟨v, hv, hVv⟩
    refine h k (fun y => U (y + x)) (fun y => V (y + x)) (translate_open hU x) (translate_open hV x)
      (fun y hy => hcov (y + x) (ball_zero_iff x k y hy))
      (fun y hy => hdis (y + x) (ball_zero_iff x k y hy))
      ⟨u + -x, ball_to_zero hu, ?_⟩ ⟨v + -x, ball_to_zero hv, ?_⟩
    · show U (u + -x + x)
      rw [CSR.add_assoc, neg_add_cancel, add_zero]
      exact hUu
    · show V (v + -x + x)
      rw [CSR.add_assoc, neg_add_cancel, add_zero]
      exact hVv

end TreeR

end
