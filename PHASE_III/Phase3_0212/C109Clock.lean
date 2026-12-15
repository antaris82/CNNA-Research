import Phase3_0212.C109Trace
-- CL-109 (claim fb38b75102774816984d44a31b4065e0): accepted candidate C109Clock.lean, body verbatim, intra-candidate imports renamed to Phase3_0212; integrated as native module Phase3_0212.C109Clock.

/-!
# CL-109 (Paper E, EW-PH4), part C: rational doubled clock and wrong-register bound

The actual doubled foil tick `Q = q·q` (`q = ffFoilAdjacentCoord b`, arity `P = b + 2`) has rational
cosine `C = 2a² − 1 = 1 − 8λ(1−λ)` and sine `σ` with `σ ≤ 0` and `σ² = D = 1 − C²` rational.
Without trigonometry:

* generic step (`c109_step`): for a rotation `(c,σ)` with `c ≥ 0`, `σ ≤ 0`, `c² + σ² = 1` acting on
  a unit vector `(x,y)` with `y ≤ 0` and `d = x + y ≥ 0`: `y' ≤ 0`, `e' = x' − y' ≥ 0`,
  `d' ≤ d + σ` (because `e = x − y ≥ 1`), `−d' ≤ (−σ)e` and `e² ≤ 2`;
* generic clock (`c109_generic_clock`): with a decidable rational uncrossed test `T` whose sign
  agrees with `x² − y²`, if `N·(−σ) > 1` then there is a first crossing `k + 1 ≤ N`: `T` holds up to
  `k`, fails at `k + 1`, and at `k + 1` the left (wrong) register amplitude satisfies
  `(x + y)² ≤ 2σ²`;
* rational arithmetic (`c109_rational_bounds`): for every finite `P ≥ 2`, `C ≥ 0`, `a ≤ 0`,
  `1 < P²D` (indeed `16 P²D ≥ 36`) and `D ≤ 16/P²`;
* actual binding (`c109_doubled_clock`): the actual chart axis `C(1,0)` after `2(k+1) ≤ 2P` actual
  ticks, fed and protected, stores a left register energy `≤ D ≤ 16/P²` and a right register energy
  `≥ 1 − D`; the stopping index is the first index at which the rational test `2r² > 1` on the
  actual rational trace fails.

The clock is chosen (the stopping index is read from the rational trace); it is not produced by the
foil dynamics. No limit `P → ∞` statement beyond the explicit bound `D ≤ 16/P²` is made here.
-/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy

/-! ## 1. Order toolkit on `F` -/

theorem c109_le_of_sub_nonneg {x y : F} (h : (𝟘 : F) ≤ y + -x) : x ≤ y := by
  have h1 := TreeR.add_le_add_right x h
  rwa [zero_add, add_assoc, neg_add_cancel, add_zero] at h1

theorem c109_sub_nonneg_of_le {x y : F} (h : x ≤ y) : (𝟘 : F) ≤ y + -x := by
  have h1 := TreeR.add_le_add_right (-x) h
  rwa [add_neg_cancel] at h1

theorem c109_add_nonneg {x y : F} (hx : (𝟘 : F) ≤ x) (hy : (𝟘 : F) ≤ y) : (𝟘 : F) ≤ x + y := by
  have h1 := TreeR.add_le_add hx hy
  rwa [zero_add] at h1

theorem c109_mul_nonneg {x y : F} (hx : (𝟘 : F) ≤ x) (hy : (𝟘 : F) ≤ y) : (𝟘 : F) ≤ x * y :=
  r84C_mul_nonneg hx hy

theorem c109_neg_pos_of_neg {x : F} (h : x < 𝟘) : (𝟘 : F) < -x := by
  have h1 := TreeR.add_lt_add_right (-x) h
  rwa [add_neg_cancel, zero_add] at h1

theorem c109_mul_self_nonneg (x : F) : (𝟘 : F) ≤ x * x := by
  apply TreeR.le_of_not_lt
  intro h
  have ha : RApart x 𝟘 := TreeR.apart_of_apart_mul_left (y := x) (Or.inl h)
  cases ha with
  | inl hn =>
    have hp := c109_neg_pos_of_neg hn
    have hm := TreeR.mul_pos hp hp
    rw [neg_mul, mul_neg, neg_neg] at hm
    exact TreeR.lt_irrefl _ (TreeR.lt_trans hm h)
  | inr hp => exact TreeR.lt_irrefl _ (TreeR.lt_trans (TreeR.mul_pos hp hp) h)

theorem c109_le_one_of_sq {a : F} (_ha : (𝟘 : F) ≤ a) (h : a * a ≤ 𝟙) : a ≤ 𝟙 := by
  apply TreeR.le_of_not_lt
  intro h1
  have hp : (𝟘 : F) < a := TreeR.lt_trans TreeR.zero_lt_one h1
  have h2 := TreeR.mul_lt_mul_of_pos_left hp h1
  rw [mul_one] at h2
  exact TreeR.lt_irrefl a (TreeR.lt_trans (TreeR.lt_of_lt_of_le h2 h) h1)

theorem c109_one_le_of_sq {a : F} (ha : (𝟘 : F) ≤ a) (h : 𝟙 ≤ a * a) : 𝟙 ≤ a := by
  apply TreeR.le_of_not_lt
  intro h1
  have h2 := TreeR.mul_le_mul_of_nonneg_left ha (TreeR.le_of_lt h1)
  rw [mul_one] at h2
  exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt h (TreeR.lt_of_le_of_lt h2 h1))

theorem c109_sq_le_sq {a b : F} (ha : (𝟘 : F) ≤ a) (hab : a ≤ b) : a * a ≤ b * b := by
  have hb := TreeR.le_trans ha hab
  have h1 := TreeR.mul_le_mul_of_nonneg_left ha hab
  have h2 := TreeR.mul_le_mul_of_nonneg_left hb hab
  rw [mul_comm b a] at h2
  exact TreeR.le_trans h1 h2

theorem c109_nonneg_of_mul_pos {d e : F} (he : (𝟘 : F) ≤ e) (h : (𝟘 : F) < d * e) :
    (𝟘 : F) ≤ d := by
  apply TreeR.le_of_not_lt
  intro hd
  have h1 := TreeR.mul_le_mul_of_nonneg_left he (TreeR.le_of_lt hd)
  rw [mul_zero, mul_comm] at h1
  exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le h h1)

theorem c109_nonpos_of_mul_neg {d e : F} (he : (𝟘 : F) ≤ e) (h : d * e < 𝟘) : d ≤ 𝟘 := by
  apply TreeR.le_of_not_lt
  intro hd
  have h1 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hd) he
  rw [mul_zero] at h1
  exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt h1 h)

theorem c109_pos_of_mul_pos {a b : F} (hb : (𝟘 : F) < b) (h : (𝟘 : F) < a * b) : (𝟘 : F) < a := by
  have ha : RApart a 𝟘 := TreeR.apart_of_apart_mul_left (y := b) (Or.inr h)
  cases ha with
  | inl hn =>
    have h1 := TreeR.mul_lt_mul_of_pos_left hb hn
    rw [mul_zero, mul_comm] at h1
    exact absurd (TreeR.lt_trans h h1) (TreeR.lt_irrefl _)
  | inr hp => exact hp

theorem c109_add_neg_cancel_left (a b : F) : (a + b) + -a = b := by
  let pa := PE.var TreeN.zero
  let pb := PE.var (TreeN.succ TreeN.zero)
  have hc : polyCheck ((pa + pb) + -pa) pb = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [a,b]) hc

/-! ## 2. One doubled tick -/

local notation "v₀" => PE.var TreeN.zero
local notation "v₁" => PE.var (TreeN.succ TreeN.zero)
local notation "v₂" => PE.var (TreeN.succ (TreeN.succ TreeN.zero))
local notation "v₃" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
local notation "w₄'" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
local notation "e₂'" => (PE.one + PE.one)
local notation "e₂F" => ((𝟙 : TreeR QStar) + 𝟙)

theorem c109_step (c σ x y : F) (hc : (𝟘 : F) ≤ c) (hσ : (𝟘 : F) ≤ -σ)
    (hcs : c*c + σ*σ = 𝟙) (hxy : x*x + y*y = 𝟙) (hy : (𝟘 : F) ≤ -y) (hd : (𝟘 : F) ≤ x + y) :
    (𝟘 : F) ≤ -(σ*x + c*y) ∧
    (𝟘 : F) ≤ (c*x + -(σ*y)) + -(σ*x + c*y) ∧
    (c*x + -(σ*y)) + (σ*x + c*y) ≤ (x + y) + σ ∧
    -((c*x + -(σ*y)) + (σ*x + c*y)) ≤ (-σ)*(x + -y) ∧
    (x + -y)*(x + -y) ≤ 𝟙 + 𝟙 := by
  have j1 : (x + y) + -y = x := by
    have hc : polyCheck ((v₂ + v₃) + -v₃) v₂ = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c,σ,x,y]) hc
  have j2 : -(σ*x + c*y) = (-σ)*x + c*(-y) := by
    have hc : polyCheck (-(v₁*v₂ + v₀*v₃)) ((-v₁)*v₂ + v₀*(-v₃)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c,σ,x,y]) hc
  have j3 : (c*x + -(σ*y)) + -(σ*x + c*y) = c*(x + -y) + (-σ)*(x + y) := by
    have hc : polyCheck ((v₀*v₂ + -(v₁*v₃)) + -(v₁*v₂ + v₀*v₃))
        (v₀*(v₂ + -v₃) + (-v₁)*(v₂ + v₃)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c,σ,x,y]) hc
  have j4 : ((x + y) + σ) + -((c*x + -(σ*y)) + (σ*x + c*y)) =
      (𝟙 + -c)*(x + y) + (-σ)*((x + -y) + -𝟙) := by
    have hc : polyCheck (((v₂ + v₃) + v₁) + -((v₀*v₂ + -(v₁*v₃)) + (v₁*v₂ + v₀*v₃)))
        ((PE.one + -v₀)*(v₂ + v₃) + (-v₁)*((v₂ + -v₃) + -PE.one)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c,σ,x,y]) hc
  have j5 : (-σ)*(x + -y) + -(-((c*x + -(σ*y)) + (σ*x + c*y))) = c*(x + y) := by
    have hc : polyCheck ((-v₁)*(v₂ + -v₃) + -(-((v₀*v₂ + -(v₁*v₃)) + (v₁*v₂ + v₀*v₃))))
        (v₀*(v₂ + v₃)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c,σ,x,y]) hc
  have j6 : (x + -y)*(x + -y) = (x*x + y*y) + (x*(-y) + x*(-y)) := by
    have hc : polyCheck ((v₂ + -v₃)*(v₂ + -v₃)) ((v₂*v₂ + v₃*v₃) + (v₂*(-v₃) + v₂*(-v₃))) = true := by
      decide +kernel
    exact polyCheck_sound (ρ := lookup [c,σ,x,y]) hc
  have j7 : (x + -y)*(x + -y) + (x + y)*(x + y) = (x*x + y*y) + (x*x + y*y) := by
    have hc : polyCheck ((v₂ + -v₃)*(v₂ + -v₃) + (v₂ + v₃)*(v₂ + v₃))
        ((v₂*v₂ + v₃*v₃) + (v₂*v₂ + v₃*v₃)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c,σ,x,y]) hc
  have hx : (𝟘 : F) ≤ x := by
    have h1 := c109_add_nonneg hd hy
    rwa [j1] at h1
  have he : (𝟘 : F) ≤ x + -y := c109_add_nonneg hx hy
  have hc1 : c ≤ 𝟙 := by
    apply c109_le_one_of_sq hc
    apply c109_le_of_sub_nonneg
    rw [← hcs, c109_add_neg_cancel_left]
    exact c109_mul_self_nonneg σ
  have he1 : 𝟙 ≤ x + -y := by
    apply c109_one_le_of_sq he
    apply c109_le_of_sub_nonneg
    rw [j6, hxy, c109_add_neg_cancel_left]
    exact c109_add_nonneg (c109_mul_nonneg hx hy) (c109_mul_nonneg hx hy)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [j2]
    exact c109_add_nonneg (c109_mul_nonneg hσ hx) (c109_mul_nonneg hc hy)
  · rw [j3]
    exact c109_add_nonneg (c109_mul_nonneg hc he) (c109_mul_nonneg hσ hd)
  · apply c109_le_of_sub_nonneg
    rw [j4]
    exact c109_add_nonneg (c109_mul_nonneg (c109_sub_nonneg_of_le hc1) hd)
      (c109_mul_nonneg hσ (c109_sub_nonneg_of_le he1))
  · apply c109_le_of_sub_nonneg
    rw [j5]
    exact c109_mul_nonneg hc hd
  · apply c109_le_of_sub_nonneg
    rw [hxy] at j7
    rw [← j7, c109_add_neg_cancel_left]
    exact c109_mul_self_nonneg _

/-! ## 3. First failure of a decidable test -/

/-- `c109All T k`: the test `T` holds at every index `0,…,k`. -/
def c109All (T : TreeN → Prop) : TreeN → Prop
  | [] => T []
  | c :: k => c109All T k ∧ T (c :: k)

theorem c109_all_last (T : TreeN → Prop) (k : TreeN) (h : c109All T k) : T k := by
  cases k with
  | nil => exact h
  | cons c k => exact h.2

theorem c109_le_succ {m n : TreeN} (h : TreeN.PathLE m n) : TreeN.PathLE m (s n) := by
  induction h with
  | zero_le n => exact TreeN.PathLE.zero_le _
  | succ_le c d h ih =>
    cases d
    exact TreeN.PathLE.succ_le c _ ih

theorem c109_first_failure (T : TreeN → Prop) (hdec : ∀ n, T n ∨ ¬ T n) (h0 : T o) (n : TreeN) :
    c109All T n ∨ ∃ k, TreeN.PathLE (s k) n ∧ c109All T k ∧ ¬ T (s k) := by
  induction n with
  | nil => exact Or.inl h0
  | cons d n ih =>
    cases d
    cases ih with
    | inl hA =>
      cases hdec (s n) with
      | inl ht => exact Or.inl ⟨hA, ht⟩
      | inr ht => exact Or.inr ⟨n, TreeN.le_refl _, hA, ht⟩
    | inr hk =>
      obtain ⟨k, hk, hA, ht⟩ := hk
      exact Or.inr ⟨k, c109_le_succ hk, hA, ht⟩

/-! ## 4. Generic doubled clock -/

theorem c109_powers_unit (Q : r173RotationCoord) (hu : r173RotationUnit Q) (n : TreeN) :
    r173RotationUnit (r240Powers Q n) := by
  induction n with
  | nil => exact r173Rotation_one_unit
  | cons d n ih =>
    cases d
    exact r173Rotation_mul_unit _ _ hu ih

/-- Invariant before a crossing: `y ≤ 0`, `x − y ≥ 0`, `x + y ≤ 1 + nσ`. -/
def c109Inv (Q : r173RotationCoord) (n : TreeN) : Prop :=
  (𝟘 : F) ≤ -(r240Powers Q n).2 ∧ (𝟘 : F) ≤ (r240Powers Q n).1 + -(r240Powers Q n).2 ∧
    (r240Powers Q n).1 + (r240Powers Q n).2 ≤ 𝟙 + ofQ (natCast n) * Q.2

private theorem c109_de_poly (x y : F) : (x + y)*(x + -y) = x*x + -(y*y) := by
  have hc : polyCheck ((v₀ + v₁)*(v₀ + -v₁)) (v₀*v₀ + -(v₁*v₁)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [x,y]) hc

private theorem c109_count_poly (A σ : F) : (𝟙 + A*σ) + σ = 𝟙 + (𝟙 + A)*σ := by
  have hc : polyCheck ((PE.one + v₀*v₁) + v₁) (PE.one + (PE.one + v₀)*v₁) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [A,σ]) hc

theorem c109_inv_zero (Q : r173RotationCoord) : c109Inv Q o := by
  refine ⟨?_, ?_, ?_⟩
  · change (𝟘 : F) ≤ -𝟘
    rw [neg_zero]
    exact TreeR.le_refl _
  · change (𝟘 : F) ≤ 𝟙 + -𝟘
    rw [neg_zero, add_zero]
    exact TreeR.le_of_lt TreeR.zero_lt_one
  · change (𝟙 : F) + 𝟘 ≤ 𝟙 + ofQ (𝟘 : QStar) * Q.2
    rw [ofQ_zero, zero_mul]
    exact TreeR.le_refl _

section Generic

variable (Q : r173RotationCoord) (hc : (𝟘 : F) ≤ Q.1) (hσ : (𝟘 : F) ≤ -Q.2)
  (hu : r173RotationUnit Q) (T : TreeN → Prop)
  (hT : ∀ n, T n → (𝟘 : F) <
    (r240Powers Q n).1*(r240Powers Q n).1 + -((r240Powers Q n).2*(r240Powers Q n).2))
  (hNT : ∀ n, ¬ T n →
    (r240Powers Q n).1*(r240Powers Q n).1 + -((r240Powers Q n).2*(r240Powers Q n).2) < 𝟘)

include hT in
theorem c109_inv_open (n : TreeN) (hI : c109Inv Q n) (ht : T n) :
    (𝟘 : F) ≤ (r240Powers Q n).1 + (r240Powers Q n).2 := by
  apply c109_nonneg_of_mul_pos hI.2.1
  rw [c109_de_poly]
  exact hT n ht

include hc hσ hu hT in
theorem c109_inv_step (n : TreeN) (hI : c109Inv Q n) (ht : T n) : c109Inv Q (s n) := by
  have hd := c109_inv_open Q T hT n hI ht
  have hun := c109_powers_unit Q hu n
  change (r240Powers Q n).1*(r240Powers Q n).1 + (r240Powers Q n).2*(r240Powers Q n).2 = 𝟙 at hun
  have hcs : Q.1*Q.1 + Q.2*Q.2 = 𝟙 := hu
  obtain ⟨a1, a2, a3, _, _⟩ := c109_step Q.1 Q.2 _ _ hc hσ hcs hun hI.1 hd
  refine ⟨a1, a2, TreeR.le_trans a3 ?_⟩
  have h1 := TreeR.add_le_add_right Q.2 hI.2.2
  change _ ≤ 𝟙 + ofQ (𝟙 + natCast n) * Q.2
  rw [ofQ_add, ofQ_one, ← c109_count_poly]
  exact h1

include hc hσ hu hT in
theorem c109_inv_all (k : TreeN) (hA : c109All T k) : c109Inv Q k := by
  induction k with
  | nil => exact c109_inv_zero Q
  | cons d k ih =>
    cases d
    exact c109_inv_step Q hc hσ hu T hT k (ih hA.1) (c109_all_last T k hA.1)

private theorem c109_wrong_poly (σ e : F) : ((-σ)*e)*((-σ)*e) = (σ*σ)*(e*e) := by
  have hc : polyCheck (((-v₀)*v₁)*((-v₀)*v₁)) ((v₀*v₀)*(v₁*v₁)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [σ,e]) hc

private theorem c109_count_neg_poly (A σ : F) : 𝟙 + A*σ = 𝟙 + -(A*(-σ)) := by
  have hc : polyCheck (PE.one + v₀*v₁) (PE.one + -(v₀*(-v₁))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [A,σ]) hc

include hc hσ hu hT hNT in
/-- **Generic doubled clock.** -/
theorem c109_generic_clock (hdec : ∀ n, T n ∨ ¬ T n) (h0 : T o) (N : TreeN)
    (hN : 𝟙 < ofQ (natCast N) * -Q.2) :
    ∃ k, TreeN.PathLE (s k) N ∧ c109All T k ∧ ¬ T (s k) ∧
      (r240Powers Q (s k)).1 + (r240Powers Q (s k)).2 ≤ 𝟘 ∧
      ((r240Powers Q (s k)).1 + (r240Powers Q (s k)).2) *
        ((r240Powers Q (s k)).1 + (r240Powers Q (s k)).2) ≤ (Q.2*Q.2)*(𝟙 + 𝟙) := by
  have hneg : 𝟙 + ofQ (natCast N) * Q.2 < 𝟘 := by
    rw [c109_count_neg_poly]
    have h1 := TreeR.add_lt_add_right (-(ofQ (natCast N) * -Q.2)) hN
    rwa [add_neg_cancel] at h1
  cases c109_first_failure T hdec h0 N with
  | inl hA =>
    exfalso
    have hI := c109_inv_all Q hc hσ hu T hT N hA
    have hd := c109_inv_open Q T hT N hI (c109_all_last T N hA)
    exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt (TreeR.le_trans hd hI.2.2) hneg)
  | inr hk =>
    obtain ⟨k, hk, hA, hnt⟩ := hk
    have hI := c109_inv_all Q hc hσ hu T hT k hA
    have htk := c109_all_last T k hA
    have hd := c109_inv_open Q T hT k hI htk
    have hun := c109_powers_unit Q hu k
    change (r240Powers Q k).1*(r240Powers Q k).1 + (r240Powers Q k).2*(r240Powers Q k).2 = 𝟙 at hun
    have hcs : Q.1*Q.1 + Q.2*Q.2 = 𝟙 := hu
    obtain ⟨_, _, _, a4, a5⟩ := c109_step Q.1 Q.2 _ _ hc hσ hcs hun hI.1 hd
    have hI' := c109_inv_step Q hc hσ hu T hT k hI htk
    have hdn : (r240Powers Q (s k)).1 + (r240Powers Q (s k)).2 ≤ 𝟘 := by
      apply c109_nonpos_of_mul_neg hI'.2.1
      rw [c109_de_poly]
      exact hNT (s k) hnt
    refine ⟨k, hk, hA, hnt, hdn, ?_⟩
    have h0d : (𝟘 : F) ≤ -((r240Powers Q (s k)).1 + (r240Powers Q (s k)).2) := by
      have h1 := c109_sub_nonneg_of_le hdn
      rwa [zero_add] at h1
    have hsq := c109_sq_le_sq h0d a4
    rw [neg_mul, mul_neg, neg_neg, c109_wrong_poly] at hsq
    exact TreeR.le_trans hsq (TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg _) a5)

end Generic

/-! ## 4b. Nearest-mirror bound (algebraic, without trigonometry) -/

theorem c109_pos_add {a b : F} (ha : (𝟘 : F) ≤ a) (hb : (𝟘 : F) < b) : (𝟘 : F) < a + b := by
  have h1 := TreeR.add_lt_add_right a hb
  rw [zero_add, add_comm b a] at h1
  exact TreeR.lt_of_le_of_lt ha h1

/-- Across one doubled tick from an uncrossed (`d ≥ 0`) to a crossed (`d' ≤ 0`) state, the two
mirror distances cannot both exceed the half-step threshold: `¬ (m < d² ∧ m < d'²)` with
`m = 1 − c` (`= 2 sin²(φ/2)` in trigonometric language). -/
theorem c109_nearest_generic (c σ x y : F) (hcs : c*c + σ*σ = 𝟙) (hxy : x*x + y*y = 𝟙)
    (hd : (𝟘 : F) ≤ x + y) (hd' : (c*x + -(σ*y)) + (σ*x + c*y) ≤ 𝟘)
    (hm : (𝟘 : F) < 𝟙 + -c) :
    ¬ (𝟙 + -c < (x + y)*(x + y) ∧
        𝟙 + -c < ((c*x + -(σ*y)) + (σ*x + c*y))*((c*x + -(σ*y)) + (σ*x + c*y))) := by
  intro ⟨h1, h2⟩
  -- atoms
  have E1 : (x + -y)*(x + -y) + (x + y)*(x + y) = 𝟙 + 𝟙 := by
    have hc : polyCheck ((v₂ + -v₃)*(v₂ + -v₃) + (v₂ + v₃)*(v₂ + v₃)) (e₂' * (v₂*v₂ + v₃*v₃)) = true := by
      decide +kernel
    have e : (x + -y)*(x + -y) + (x + y)*(x + y) = (𝟙 + 𝟙)*(x*x + y*y) :=
      polyCheck_sound (ρ := lookup [c,σ,x,y]) hc
    rw [e, hxy, mul_one]
  have E2 : ((c*x + -(σ*y)) + -(σ*x + c*y))*((c*x + -(σ*y)) + -(σ*x + c*y)) +
      ((c*x + -(σ*y)) + (σ*x + c*y))*((c*x + -(σ*y)) + (σ*x + c*y)) = 𝟙 + 𝟙 := by
    have hc : polyCheck (((v₀*v₂ + -(v₁*v₃)) + -(v₁*v₂ + v₀*v₃))*((v₀*v₂ + -(v₁*v₃)) + -(v₁*v₂ + v₀*v₃)) +
        ((v₀*v₂ + -(v₁*v₃)) + (v₁*v₂ + v₀*v₃))*((v₀*v₂ + -(v₁*v₃)) + (v₁*v₂ + v₀*v₃)))
        (e₂' * ((v₀*v₀ + v₁*v₁)*(v₂*v₂ + v₃*v₃))) = true := by decide +kernel
    have e : ((c*x + -(σ*y)) + -(σ*x + c*y))*((c*x + -(σ*y)) + -(σ*x + c*y)) +
        ((c*x + -(σ*y)) + (σ*x + c*y))*((c*x + -(σ*y)) + (σ*x + c*y)) =
        (𝟙 + 𝟙)*((c*c + σ*σ)*(x*x + y*y)) := polyCheck_sound (ρ := lookup [c,σ,x,y]) hc
    rw [e, hcs, hxy, mul_one, mul_one]
  have E3 : (x + -y)*((c*x + -(σ*y)) + -(σ*x + c*y)) + (x + y)*((c*x + -(σ*y)) + (σ*x + c*y)) =
      c*(𝟙 + 𝟙) := by
    have hc : polyCheck ((v₂ + -v₃)*((v₀*v₂ + -(v₁*v₃)) + -(v₁*v₂ + v₀*v₃)) +
        (v₂ + v₃)*((v₀*v₂ + -(v₁*v₃)) + (v₁*v₂ + v₀*v₃)))
        (v₀*(e₂' * (v₂*v₂ + v₃*v₃))) = true := by decide +kernel
    have e : (x + -y)*((c*x + -(σ*y)) + -(σ*x + c*y)) + (x + y)*((c*x + -(σ*y)) + (σ*x + c*y)) =
        c*((𝟙 + 𝟙)*(x*x + y*y)) := polyCheck_sound (ρ := lookup [c,σ,x,y]) hc
    rw [e, hxy, mul_one]
  generalize x + -y = Ee at E1 E3
  generalize x + y = Dd at E1 E3 h1 hd
  generalize (c*x + -(σ*y)) + -(σ*x + c*y) = Ee' at E2 E3
  generalize (c*x + -(σ*y)) + (σ*x + c*y) = Dd' at E2 E3 h2 hd'
  generalize hmm : 𝟙 + -c = m at h1 h2 hm
  have hA : (𝟘 : F) < Dd*Dd + -m := by
    have h3 := TreeR.add_lt_add_right (-m) h1; rwa [add_neg_cancel] at h3
  have hB : (𝟘 : F) < Dd'*Dd' + -m := by
    have h3 := TreeR.add_lt_add_right (-m) h2; rwa [add_neg_cancel] at h3
  have hD' : (𝟘 : F) ≤ -Dd' := by
    have h3 := c109_sub_nonneg_of_le hd'; rwa [zero_add] at h3
  -- G = d·(−d') − m > 0
  have hG : (𝟘 : F) < Dd*(-Dd') + -m := by
    have hprod : (Dd*(-Dd') + -m)*(Dd*(-Dd') + m) = (Dd*Dd + -m)*(Dd'*Dd' + -m) + m*((Dd*Dd + -m) + (Dd'*Dd' + -m)) := by
      have hc : polyCheck ((v₀*(-v₁) + -v₂)*(v₀*(-v₁) + v₂))
          ((v₀*v₀ + -v₂)*(v₁*v₁ + -v₂) + v₂*((v₀*v₀ + -v₂) + (v₁*v₁ + -v₂))) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [Dd,Dd',m]) hc
    have hpos : (𝟘 : F) < (Dd*(-Dd') + -m)*(Dd*(-Dd') + m) := by
      rw [hprod]
      exact c109_pos_add (TreeR.le_of_lt (TreeR.mul_pos hA hB))
        (TreeR.mul_pos hm (c109_pos_add (TreeR.le_of_lt hA) hB))
    exact c109_pos_of_mul_pos (c109_pos_add (c109_mul_nonneg hd hD') hm) hpos
  have key : (Ee + -Ee')*(Ee + -Ee') + (Dd*Dd + -m) + (Dd'*Dd' + -m) +
      ((Dd*(-Dd') + -m) + (Dd*(-Dd') + -m)) =
      (Ee*Ee + Dd*Dd) + (Ee'*Ee' + Dd'*Dd') + -(e₂F*(Ee*Ee' + Dd*Dd')) + -(e₂F*(e₂F*m)) := by
    have hc : polyCheck ((v₀ + -v₁)*(v₀ + -v₁) + (v₂*v₂ + -w₄') + (v₃*v₃ + -w₄') +
        ((v₂*(-v₃) + -w₄') + (v₂*(-v₃) + -w₄')))
        ((v₀*v₀ + v₂*v₂) + (v₁*v₁ + v₃*v₃) + -(e₂'*(v₀*v₁ + v₂*v₃)) + -(e₂'*(e₂'*w₄'))) = true := by
      decide +kernel
    exact polyCheck_sound (ρ := lookup [Ee,Ee',Dd,Dd',m]) hc
  rw [E1, E2, E3, ← hmm] at key
  have hzero : (𝟙 + 𝟙 : F) + (𝟙 + 𝟙) + -(e₂F*(c*(𝟙 + 𝟙))) + -(e₂F*(e₂F*(𝟙 + -c))) = 𝟘 := by
    have hc : polyCheck (e₂' + e₂' + -(e₂'*(v₀*e₂')) + -(e₂'*(e₂'*(PE.one + -v₀)))) PE.zero = true := by
      decide +kernel
    exact polyCheck_sound (ρ := lookup [c]) hc
  rw [hzero, hmm] at key
  have hS : (𝟘 : F) < (Ee + -Ee')*(Ee + -Ee') + (Dd*Dd + -m) + (Dd'*Dd' + -m) +
      ((Dd*(-Dd') + -m) + (Dd*(-Dd') + -m)) :=
    c109_pos_add (TreeR.le_of_lt (c109_pos_add (TreeR.le_of_lt (c109_pos_add (c109_mul_self_nonneg _) hA)) hB))
      (c109_pos_add (TreeR.le_of_lt hG) hG)
  rw [key] at hS
  exact TreeR.lt_irrefl _ hS

/-! ## 5. Rational parameters of the actual doubled tick -/

/-- `t = 1/P`. -/
def c109T (b : TreeN) : QStar := inv (r249P b)
/-- Doubled-tick cosine `C = 2a² − 1`. -/
def c109C (b : TreeN) : QStar := (c109FirstCoord b + c109FirstCoord b)*c109FirstCoord b + -𝟙
/-- Doubled-tick squared sine `D = 1 − C²`. -/
def c109D (b : TreeN) : QStar := 𝟙 + -(c109C b * c109C b)
/-- The numeral `16`. -/
def c109Sixteen : QStar := ((𝟙+𝟙)*(𝟙+𝟙))*((𝟙+𝟙)*(𝟙+𝟙))

local notation "w₀" => PE.var TreeN.zero
local notation "w₁" => PE.var (TreeN.succ TreeN.zero)
local notation "w₂" => PE.var (TreeN.succ (TreeN.succ TreeN.zero))
local notation "w₃" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
local notation "e₂" => (PE.one + PE.one)
local notation "w₄" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))

theorem c109_q_add_nonneg {x y : QStar} (hx : (𝟘 : QStar) ≤ x) (hy : (𝟘 : QStar) ≤ y) :
    (𝟘 : QStar) ≤ x + y := by
  have h1 := TOField.add_le_add hx hy
  rwa [zero_add] at h1

theorem c109_two_nonneg : (𝟘 : QStar) ≤ 𝟙 + 𝟙 :=
  c109_q_add_nonneg (TOField.le_of_lt TOField.zero_lt_one) (TOField.le_of_lt TOField.zero_lt_one)

theorem c109_P_pos (b : TreeN) : (𝟘 : QStar) < r249P b := by
  change (𝟘 : QStar) < 𝟙 + natCast (TreeN.succ b)
  have h1 := TOField.add_lt_add_of_lt_of_le TOField.zero_lt_one (natCast_nonneg (K := QStar) (TreeN.succ b))
  rwa [zero_add] at h1

theorem c109_Pt (b : TreeN) : r249P b * c109T b = 𝟙 :=
  TField.mul_inv_cancel _ (fun h => TOField.lt_irrefl _ (h ▸ c109_P_pos b))

theorem c109_t_pos (b : TreeN) : (𝟘 : QStar) < c109T b := TOField.inv_pos (c109_P_pos b)

theorem c109_lam_t (b : TreeN) :
    ffGapAdjacent b = (c109T b * c109T b) * (𝟙 + -c109T b) := by
  rw [ff_foil_adjacent_native_lambda]
  have hM : r249M b = r249P b + -𝟙 := by
    change natCast (K := QStar) (TreeN.succ b) = (𝟙 + natCast (TreeN.succ b)) + -𝟙
    rw [add_comm, ← add_assoc, neg_add_cancel, zero_add]
  have hd : (r249P b + -𝟙) * c109T b = r249P b * c109T b + -c109T b := by
    have hc : polyCheck ((w₀ + -PE.one)*w₁) (w₀*w₁ + -w₁) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [r249P b, c109T b]) hc
  rw [hM]
  change (c109T b * c109T b) * ((r249P b + -𝟙) * c109T b) = _
  rw [hd, c109_Pt]

theorem c109_one_sub_two_t (b : TreeN) : (𝟘 : QStar) ≤ 𝟙 + -(c109T b + c109T b) := by
  apply TOField.sub_nonneg_of_le
  have h2 : 𝟙 + 𝟙 ≤ r249P b := by
    change (𝟙 : QStar) + 𝟙 ≤ 𝟙 + (𝟙 + natCast b)
    apply TOField.add_le_add_left
    have h1 := TOField.add_le_add_left (𝟙 : QStar) (natCast_nonneg (K := QStar) b)
    rwa [add_zero] at h1
  have h3 := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (c109_t_pos b)) h2
  rw [mul_comm (c109T b) (r249P b), c109_Pt] at h3
  have h4 : c109T b * (𝟙 + 𝟙) = c109T b + c109T b := by
    have hc : polyCheck (w₀*(PE.one + PE.one)) (w₀ + w₀) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c109T b]) hc
  rwa [h4] at h3

theorem c109_two_pos : (𝟘 : QStar) < 𝟙 + 𝟙 := by
  have h1 := TOField.add_lt_add_of_lt_of_le TOField.zero_lt_one (TOField.le_of_lt (TOField.zero_lt_one (K := QStar)))
  rwa [zero_add] at h1

theorem c109_D_upper_aux (L B K t A : QStar) (hL : L = (t*t)*A) (ht : (𝟘 : QStar) ≤ t)
    (hA0 : (𝟘 : QStar) ≤ A) (hA1 : A ≤ 𝟙) (hB0 : (𝟘 : QStar) ≤ B) (hB1 : B ≤ 𝟙)
    (hK0 : (𝟘 : QStar) ≤ K) (hK1 : K ≤ 𝟙) :
    c109Sixteen * ((L*B)*(K*K)) ≤ c109Sixteen * (t*t) := by
  have h16 : (𝟘 : QStar) ≤ c109Sixteen := by
    unfold c109Sixteen
    have h2 := TOField.le_of_lt c109_two_pos
    exact TOField.mul_nonneg (TOField.mul_nonneg h2 h2) (TOField.mul_nonneg h2 h2)
  have hprod1 : ∀ x y : QStar, (𝟘 : QStar) ≤ x → x ≤ 𝟙 → (𝟘 : QStar) ≤ y → y ≤ 𝟙 → x * y ≤ 𝟙 := by
    intro x y hx hx1 hy hy1
    have h1 := TOField.mul_le_mul hx hx1 hy hy1
    rwa [one_mul] at h1
  have hKK := hprod1 K K hK0 hK1 hK0 hK1
  have hBKK := hprod1 B (K*K) hB0 hB1 (TOField.mul_nonneg hK0 hK0) hKK
  have hX := hprod1 A (B*(K*K)) hA0 hA1 (TOField.mul_nonneg hB0 (TOField.mul_nonneg hK0 hK0)) hBKK
  have hid : (L*B)*(K*K) = (t*t)*(A*(B*(K*K))) := by
    rw [hL]
    have hc : polyCheck (((w₀*w₀)*w₁)*w₂*(w₃*w₃)) ((w₀*w₀)*(w₁*(w₂*(w₃*w₃)))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [t,A,B,K]) hc
  rw [hid]
  apply TOField.mul_le_mul_of_nonneg_left h16
  have h1 := TOField.mul_le_mul_of_nonneg_left (TOField.mul_nonneg ht ht) hX
  rwa [mul_one] at h1

theorem c109_D_lower_aux (L B K t A P : QStar) (hL : L = (t*t)*A) (hPt : P*t = 𝟙)
    (hA : 𝟙 ≤ (𝟙+𝟙)*A) (hB : (𝟙+𝟙)*(𝟙+𝟙) ≤ ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*B)
    (hK : (𝟙+𝟙)+𝟙 ≤ ((𝟙+𝟙)*(𝟙+𝟙))*K) :
    𝟙 < (P*P)*(c109Sixteen * ((L*B)*(K*K))) := by
  have h2 := TOField.le_of_lt c109_two_pos
  have h1 := TOField.le_of_lt (TOField.zero_lt_one (K := QStar))
  have h4 : (𝟘 : QStar) ≤ (𝟙+𝟙)*(𝟙+𝟙) := TOField.mul_nonneg h2 h2
  have h3 : (𝟘 : QStar) ≤ (𝟙+𝟙)+𝟙 := c109_q_add_nonneg h2 h1
  have m1 := TOField.mul_le_mul h1 hA h4 hB
  have m2 := TOField.mul_le_mul (TOField.mul_nonneg h1 h4) m1 h3 hK
  have m3 := TOField.mul_le_mul (TOField.mul_nonneg (TOField.mul_nonneg h1 h4) h3) m2 h3 hK
  have hid : c109Sixteen * ((P*P)*(c109Sixteen * ((L*B)*(K*K)))) =
      (((((𝟙+𝟙)*A)*(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*B))*(((𝟙+𝟙)*(𝟙+𝟙))*K))*(((𝟙+𝟙)*(𝟙+𝟙))*K)) *
        ((P*t)*(P*t)) := by
    rw [hL]
    unfold c109Sixteen
    have hc : polyCheck (((e₂*e₂)*(e₂*e₂))*((w₀*w₀)*(((e₂*e₂)*(e₂*e₂))*((((w₁*w₁)*w₂)*w₃)*(w₄*w₄)))))
        ((((((e₂)*w₂)*((e₂*(e₂*e₂))*w₃))*((e₂*e₂)*w₄))*((e₂*e₂)*w₄)) *
          ((w₀*w₁)*(w₀*w₁))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [P,t,A,B,K]) hc
  rw [hPt, mul_one, mul_one] at hid
  rw [← hid] at m3
  have hnum : ((𝟙*((𝟙+𝟙)*(𝟙+𝟙)))*((𝟙+𝟙)+𝟙))*((𝟙+𝟙)+𝟙) =
      c109Sixteen + ((𝟙+𝟙)*(𝟙+𝟙))*(((𝟙+𝟙)*(𝟙+𝟙)) + 𝟙) := by
    unfold c109Sixteen
    have hc : polyCheck (((PE.one*(e₂*e₂))*(e₂ + PE.one))*(e₂ + PE.one))
        (((e₂*e₂)*(e₂*e₂)) + (e₂*e₂)*((e₂*e₂) + PE.one)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup ([] : List QStar)) hc
  rw [hnum] at m3
  have h20 : (𝟘 : QStar) < ((𝟙+𝟙)*(𝟙+𝟙))*(((𝟙+𝟙)*(𝟙+𝟙)) + 𝟙) := by
    have h4p := TOField.mul_pos c109_two_pos c109_two_pos
    have h5 := TOField.add_lt_add_of_lt_of_le h4p h1
    rw [zero_add] at h5
    exact TOField.mul_pos h4p h5
  cases TOField.lt_or_le 𝟙 ((P*P)*(c109Sixteen * ((L*B)*(K*K)))) with
  | inl h => exact h
  | inr h =>
    exfalso
    have h16 : (𝟘 : QStar) ≤ c109Sixteen := by
      unfold c109Sixteen
      exact TOField.mul_nonneg h4 h4
    have h5 := TOField.mul_le_mul_of_nonneg_left h16 h
    rw [mul_one] at h5
    have h6 := TOField.le_trans m3 h5
    have h7 := TOField.add_lt_add_left c109Sixteen h20
    rw [add_zero] at h7
    exact TOField.lt_irrefl _ (TOField.lt_of_lt_of_le h7 h6)

/-- Rational facts for every finite arity `P = b + 2 ≥ 2`. -/
theorem c109_rational_bounds (b : TreeN) :
    (𝟘 : QStar) ≤ c109C b ∧ (𝟘 : QStar) ≤ -c109FirstCoord b ∧
    𝟙 < (r249P b * r249P b) * c109D b ∧
    c109D b ≤ c109Sixteen * (c109T b * c109T b) ∧
    c109D b = c109Sixteen * ((ffGapAdjacent b * (𝟙 + -ffGapAdjacent b)) *
      ((𝟙 + -(ffGapAdjacent b + ffGapAdjacent b))*(𝟙 + -(ffGapAdjacent b + ffGapAdjacent b)))) := by
  have ht := TOField.le_of_lt (c109_t_pos b)
  have hu := c109_one_sub_two_t b
  have hlam := c109_lam_t b
  -- abbreviations
  have h1t : (𝟘 : QStar) ≤ 𝟙 + -c109T b := by
    have hc : polyCheck (PE.one + -w₀) ((PE.one + -(w₀ + w₀)) + w₀) = true := by decide +kernel
    have he : 𝟙 + -c109T b = (𝟙 + -(c109T b + c109T b)) + c109T b :=
      polyCheck_sound (ρ := lookup [c109T b]) hc
    rw [he]
    exact c109_q_add_nonneg hu ht
  have hl0 : (𝟘 : QStar) ≤ ffGapAdjacent b := by
    rw [hlam]; exact TOField.mul_nonneg (TOField.mul_nonneg ht ht) h1t
  -- 1 - 8λ ≥ 0
  have h8 : (𝟘 : QStar) ≤ 𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*ffGapAdjacent b) := by
    rw [hlam]
    have hc : polyCheck (PE.one + -((e₂*(e₂*e₂))*((w₀*w₀)*(PE.one + -w₀))))
        ((PE.one + -(w₀ + w₀))*(PE.one + (w₀ + w₀)*(PE.one + -(w₀ + w₀)))) = true := by decide +kernel
    have he : 𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*((c109T b * c109T b)*(𝟙 + -c109T b))) =
        (𝟙 + -(c109T b + c109T b))*(𝟙 + (c109T b + c109T b)*(𝟙 + -(c109T b + c109T b))) :=
      polyCheck_sound (ρ := lookup [c109T b]) hc
    rw [he]
    exact TOField.mul_nonneg hu (c109_q_add_nonneg (TOField.le_of_lt TOField.zero_lt_one)
      (TOField.mul_nonneg (c109_q_add_nonneg ht ht) hu))
  -- general multiples of λ
  have hm2 : (𝟘 : QStar) ≤ (𝟙+𝟙)*ffGapAdjacent b := TOField.mul_nonneg c109_two_nonneg hl0
  have hm1 : (𝟘 : QStar) ≤ 𝟙 + 𝟙 := c109_two_nonneg
  have hD : c109D b = c109Sixteen * ((ffGapAdjacent b * (𝟙 + -ffGapAdjacent b)) *
      ((𝟙 + -(ffGapAdjacent b + ffGapAdjacent b))*(𝟙 + -(ffGapAdjacent b + ffGapAdjacent b)))) := by
    unfold c109D c109C c109FirstCoord c109Sixteen
    have hc : polyCheck (PE.one + -((((e₂*w₀ + -PE.one) + (e₂*w₀ + -PE.one))*(e₂*w₀ + -PE.one) + -PE.one) *
        (((e₂*w₀ + -PE.one) + (e₂*w₀ + -PE.one))*(e₂*w₀ + -PE.one) + -PE.one)))
        (((e₂*e₂)*(e₂*e₂))*((w₀*(PE.one + -w₀))*((PE.one + -(w₀ + w₀))*(PE.one + -(w₀ + w₀))))) = true := by
      decide +kernel
    exact polyCheck_sound (ρ := lookup [ffGapAdjacent b]) hc
  -- 1 - λ, 1 - 2λ in [0,1]
  have hB0 : (𝟘 : QStar) ≤ 𝟙 + -ffGapAdjacent b := by
    have hc : polyCheck (PE.one + -w₀) ((PE.one + -((e₂*(e₂*e₂))*w₀)) + ((e₂*(e₂ + PE.one) + PE.one)*w₀)) = true := by
      decide +kernel
    have he : 𝟙 + -ffGapAdjacent b = (𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*ffGapAdjacent b)) +
        (((𝟙+𝟙)*((𝟙+𝟙) + 𝟙) + 𝟙)*ffGapAdjacent b) := polyCheck_sound (ρ := lookup [ffGapAdjacent b]) hc
    rw [he]
    exact c109_q_add_nonneg h8 (TOField.mul_nonneg (c109_q_add_nonneg (TOField.mul_nonneg hm1
      (c109_q_add_nonneg hm1 (TOField.le_of_lt TOField.zero_lt_one))) (TOField.le_of_lt TOField.zero_lt_one)) hl0)
  have hC0 : (𝟘 : QStar) ≤ 𝟙 + -(ffGapAdjacent b + ffGapAdjacent b) := by
    have hc : polyCheck (PE.one + -(w₀ + w₀)) ((PE.one + -((e₂*(e₂*e₂))*w₀)) + ((e₂*(e₂ + PE.one))*w₀)) = true := by
      decide +kernel
    have he : 𝟙 + -(ffGapAdjacent b + ffGapAdjacent b) = (𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*ffGapAdjacent b)) +
        (((𝟙+𝟙)*((𝟙+𝟙) + 𝟙))*ffGapAdjacent b) := polyCheck_sound (ρ := lookup [ffGapAdjacent b]) hc
    rw [he]
    exact c109_q_add_nonneg h8 (TOField.mul_nonneg (TOField.mul_nonneg hm1
      (c109_q_add_nonneg hm1 (TOField.le_of_lt TOField.zero_lt_one))) hl0)
  have hle1 : ∀ z : QStar, (𝟘 : QStar) ≤ z → 𝟙 + -z ≤ 𝟙 := by
    intro z hz
    have h1 := TOField.add_le_add_left (𝟙 : QStar) (TOField.neg_le_neg hz)
    rwa [neg_zero, add_zero] at h1
  have hB1 := hle1 _ hl0
  have hC1 := hle1 _ (c109_q_add_nonneg hl0 hl0)
  have hA1 := hle1 _ ht
  have hprod1 : ∀ x y : QStar, (𝟘 : QStar) ≤ x → x ≤ 𝟙 → (𝟘 : QStar) ≤ y → y ≤ 𝟙 → x * y ≤ 𝟙 := by
    intro x y hx hx1 hy hy1
    have h1 := TOField.mul_le_mul hx hx1 hy hy1
    rwa [one_mul] at h1
  refine ⟨?_, ?_, ?_, ?_, hD⟩
  · -- C = 1 - 8λ + 8λ²
    unfold c109C c109FirstCoord
    have hc : polyCheck ((((e₂*w₀ + -PE.one) + (e₂*w₀ + -PE.one))*(e₂*w₀ + -PE.one)) + -PE.one)
        ((PE.one + -((e₂*(e₂*e₂))*w₀)) + (e₂*(e₂*e₂))*(w₀*w₀)) = true := by decide +kernel
    have he : (((𝟙+𝟙)*ffGapAdjacent b + -𝟙) + ((𝟙+𝟙)*ffGapAdjacent b + -𝟙))*((𝟙+𝟙)*ffGapAdjacent b + -𝟙) + -𝟙 =
        (𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*ffGapAdjacent b)) +
          ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*(ffGapAdjacent b*ffGapAdjacent b) :=
      polyCheck_sound (ρ := lookup [ffGapAdjacent b]) hc
    rw [he]
    exact c109_q_add_nonneg h8 (TOField.mul_nonneg (TOField.mul_nonneg hm1 (TOField.mul_nonneg hm1 hm1))
      (TOField.mul_nonneg hl0 hl0))
  · -- -a = 1 - 2λ
    unfold c109FirstCoord
    have hc : polyCheck (-(e₂*w₀ + -PE.one)) (PE.one + -(w₀ + w₀)) = true := by decide +kernel
    have he : -((𝟙+𝟙)*ffGapAdjacent b + -𝟙) = 𝟙 + -(ffGapAdjacent b + ffGapAdjacent b) :=
      polyCheck_sound (ρ := lookup [ffGapAdjacent b]) hc
    rw [he]
    exact hC0
  · -- 16 P²D ≥ 36
    rw [hD]
    apply c109_D_lower_aux _ _ _ (c109T b) (𝟙 + -c109T b) (r249P b) hlam (c109_Pt b)
    · have hc : polyCheck (e₂*(PE.one + -w₀)) (PE.one + (PE.one + -(w₀ + w₀))) = true := by decide +kernel
      have he : (𝟙+𝟙)*(𝟙 + -c109T b) = 𝟙 + (𝟙 + -(c109T b + c109T b)) :=
        polyCheck_sound (ρ := lookup [c109T b]) hc
      rw [he]
      have h1 := TOField.add_le_add_left (𝟙 : QStar) hu
      rwa [add_zero] at h1
    · apply TOField.le_of_sub_nonneg
      have hc : polyCheck ((e₂*(e₂*e₂))*(PE.one + -w₀) + -(e₂*e₂))
          ((PE.one + -((e₂*(e₂*e₂))*w₀)) + (e₂ + PE.one)) = true := by decide +kernel
      have he : ((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*(𝟙 + -ffGapAdjacent b) + -((𝟙+𝟙)*(𝟙+𝟙)) =
          (𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*ffGapAdjacent b)) + ((𝟙+𝟙) + 𝟙) :=
        polyCheck_sound (ρ := lookup [ffGapAdjacent b]) hc
      rw [he]
      exact c109_q_add_nonneg h8 (c109_q_add_nonneg hm1 (TOField.le_of_lt TOField.zero_lt_one))
    · apply TOField.le_of_sub_nonneg
      have hc : polyCheck ((e₂*e₂)*(PE.one + -(w₀ + w₀)) + -(e₂ + PE.one))
          (PE.one + -((e₂*(e₂*e₂))*w₀)) = true := by decide +kernel
      have he : ((𝟙+𝟙)*(𝟙+𝟙))*(𝟙 + -(ffGapAdjacent b + ffGapAdjacent b)) + -((𝟙+𝟙) + 𝟙) =
          𝟙 + -(((𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙)))*ffGapAdjacent b) :=
        polyCheck_sound (ρ := lookup [ffGapAdjacent b]) hc
      rw [he]
      exact h8
  · -- D ≤ 16 t²
    rw [hD]
    exact c109_D_upper_aux _ _ _ (c109T b) (𝟙 + -c109T b) hlam ht h1t hA1 hB0 hB1 hC0 hC1

end LocalStar.Rootless
