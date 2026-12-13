module

public import LocalStar.Algebra
public import LocalStar.Embedding

@[expose] public section

/-!
# A2. Potentials, currents, energy and the Kirchhoff operator of one outward star

All quantities take values in the Foundation's ordered field `QStar` (for every arity `b`).

**Constitutive choice.**  Every primitive star edge carries conductance `conductance = 𝟙`.  This
is an explicit electrical definition, not a consequence of any path-length statement.

* `volt U c = U_c − U_r` — the edge voltage along the star edge `Word.edgeTo v c`;
* `current U c = conductance · volt U c` — the signed edge current (outward orientation);
* `energy U = Σ_c d_c²`, `ebil U V = Σ_c d_c(U) d_c(V)`;
* `lap U` — the Kirchhoff operator `L(U)_c = d_c`, `L(U)_r = −Σ_c d_c`;
* `pair U V = U_r V_r + Σ_c U_c V_c` — the finite pairing on the local carrier `LV b`.

The ungauged form `energy` is only positive **semi**definite (its kernel is the constants,
`energy_eq_zero_iff`, `ungauged_not_definite`); it is positive definite after grounding the
center (`grounded_energy_pos`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## Finite sums over the local carrier -/

/-- The finite sum over the `b + 1` local vertices. -/
def sumV (b : TreeN) (f : LV b → QStar) : QStar := f LV.center + sumC b (fun i => f (LV.leaf i))

theorem sumV_eq (f : LV b → QStar) :
    sumV b f = f LV.center + sumC b (fun i => f (LV.leaf i)) := rfl

theorem sumV_congr {f g : LV b → QStar} (h : ∀ x, f x = g x) : sumV b f = sumV b g := by
  unfold sumV
  rw [h LV.center, sumC_congr (fun i => h (LV.leaf i))]

theorem sumV_add (f g : LV b → QStar) :
    sumV b (fun x => f x + g x) = sumV b f + sumV b g := by
  unfold sumV
  rw [sumC_add, add_add_add_comm]

theorem sumV_neg (f : LV b → QStar) : sumV b (fun x => -f x) = -sumV b f := by
  unfold sumV
  rw [sumC_neg, neg_add]

theorem sumV_sub (f g : LV b → QStar) :
    sumV b (fun x => f x + -g x) = sumV b f + -sumV b g := by
  have e := sumV_add f (fun x => -g x)
  rw [sumV_neg] at e
  exact e

theorem sumV_mul_left (a : QStar) (f : LV b → QStar) :
    sumV b (fun x => a * f x) = a * sumV b f := by
  unfold sumV
  rw [sumC_mul_left, left_distrib]

theorem sumV_mul_right (a : QStar) (f : LV b → QStar) :
    sumV b (fun x => f x * a) = sumV b f * a := by
  rw [mul_comm, ← sumV_mul_left]
  exact sumV_congr fun x => mul_comm (f x) a

theorem sumV_zero : sumV b (fun _ => (𝟘 : QStar)) = 𝟘 := by
  unfold sumV
  rw [sumC_zero, add_zero]

theorem sumV_eq_zero {f : LV b → QStar} (h : ∀ x, f x = 𝟘) : sumV b f = 𝟘 := by
  rw [sumV_congr h]
  exact sumV_zero

theorem sumV_swap (g : LV b → LV b → QStar) :
    sumV b (fun x => sumV b (fun y => g x y)) = sumV b (fun y => sumV b (fun x => g x y)) := by
  show (g LV.center LV.center + sumC b (fun i => g LV.center (LV.leaf i))) +
      sumC b (fun i => g (LV.leaf i) LV.center + sumC b (fun j => g (LV.leaf i) (LV.leaf j))) =
    (g LV.center LV.center + sumC b (fun i => g (LV.leaf i) LV.center)) +
      sumC b (fun j => g LV.center (LV.leaf j) + sumC b (fun i => g (LV.leaf i) (LV.leaf j)))
  rw [sumC_add, sumC_add, add_add_add_comm, sumC_swap b b (fun i j => g (LV.leaf i) (LV.leaf j))]

theorem sumC_sumV_swap (g : Child b → LV b → QStar) :
    sumC b (fun i => sumV b (fun y => g i y)) = sumV b (fun y => sumC b (fun i => g i y)) := by
  rw [sumV_eq, sumC_congr (fun i => sumV_eq (fun y => g i y)), sumC_add,
    sumC_swap b b (fun i j => g i (LV.leaf j))]

/-- The finite pairing on the local carrier. -/
def pair (U V : LV b → QStar) : QStar := sumV b (fun x => U x * V x)

theorem pair_comm (U V : LV b → QStar) : pair U V = pair V U :=
  sumV_congr fun x => mul_comm (U x) (V x)

/-! ## Electrical quantities -/

/-- The conductance of every primitive star edge (constitutive choice). -/
def conductance : QStar := 𝟙

/-- Edge voltage `d_c = U_c − U_r`. -/
def volt (U : LV b → QStar) (c : Child b) : QStar := U (LV.leaf c) + -U LV.center

/-- Signed edge current along the outward edge `r → c` (Ohm's law with conductance `1`). -/
def current (U : LV b → QStar) (c : Child b) : QStar := conductance * volt U c

theorem current_eq_volt (U : LV b → QStar) (c : Child b) : current U c = volt U c :=
  one_mul _

/-- The Kirchhoff operator: `L(U)_c = d_c`, `L(U)_r = −Σ_c d_c`. -/
def lap (U : LV b → QStar) : LV b → QStar
  | LV.center => -(sumC b (current U))
  | LV.leaf c => current U c

theorem lap_center (U : LV b → QStar) : lap U LV.center = -(sumC b (volt U)) := by
  show -(sumC b (current U)) = _
  rw [sumC_congr (current_eq_volt U)]

theorem lap_leaf (U : LV b → QStar) (c : Child b) : lap U (LV.leaf c) = volt U c :=
  current_eq_volt U c

/-- Energy `E(U) = Σ_c d_c²`. -/
def energy (U : LV b → QStar) : QStar := sumC b (fun c => volt U c * volt U c)

/-- The bilinear energy form `Σ_c d_c(U) d_c(V)`. -/
def ebil (U V : LV b → QStar) : QStar := sumC b (fun c => volt U c * volt V c)

theorem ebil_comm (U V : LV b → QStar) : ebil U V = ebil V U :=
  sumC_congr fun _ => mul_comm _ _

theorem ebil_self (U : LV b → QStar) : ebil U U = energy U := rfl

/-! ## Kirchhoff laws -/

/-- **Net-current conservation**: the total injected current vanishes. -/
theorem net_current_zero (U : LV b → QStar) : sumV b (lap U) = 𝟘 := by
  unfold sumV
  rw [lap_center, sumC_congr (lap_leaf U)]
  exact neg_add_cancel _

/-- `L(1) = 0` (indeed `L` kills every constant). -/
theorem lap_const (a : QStar) : ∀ x, lap (b := b) (fun _ => a) x = 𝟘 := by
  have hv : ∀ c, volt (b := b) (fun _ => a) c = 𝟘 := fun _ => add_neg_cancel a
  intro x
  cases x with
  | center =>
    rw [lap_center, sumC_congr hv, sumC_zero, neg_zero]
  | leaf c => rw [lap_leaf, hv]

/-- **Pairing identity** `⟨V, L U⟩ = Σ_c d_c(V) d_c(U)`. -/
theorem pair_lap (V U : LV b → QStar) : pair V (lap U) = ebil V U := by
  show V LV.center * lap U LV.center + sumC b (fun i => V (LV.leaf i) * lap U (LV.leaf i)) =
    sumC b (fun c => volt V c * volt U c)
  have e1 : sumC b (fun c => volt V c * volt U c) =
      sumC b (fun c => V (LV.leaf c) * volt U c + -(V LV.center * volt U c)) :=
    sumC_congr (fun c => sub_mul _ _ _)
  have e2 : sumC b (fun i => V (LV.leaf i) * lap U (LV.leaf i)) =
      sumC b (fun c => V (LV.leaf c) * volt U c) :=
    sumC_congr (fun c => by rw [lap_leaf])
  rw [e1, sumC_sub, sumC_mul_left, lap_center, e2, mul_neg, add_comm]

/-- **Symmetry of the Kirchhoff operator** with respect to the finite pairing. -/
theorem lap_symm (U V : LV b → QStar) : pair V (lap U) = pair (lap V) U := by
  rw [pair_lap, pair_comm, pair_lap, ebil_comm]

/-- `⟨U, L U⟩ = E(U)`. -/
theorem pair_lap_self (U : LV b → QStar) : pair U (lap U) = energy U := pair_lap U U

theorem energy_nonneg (U : LV b → QStar) : 𝟘 ≤ energy U :=
  sumC_nonneg b _ (fun _ => mul_self_nonneg _)

/-- **Exact kernel of the ungauged energy**: `E(U) = 0 ↔ ∀ c, U_c = U_r`. -/
theorem energy_eq_zero_iff (U : LV b → QStar) :
    energy U = 𝟘 ↔ ∀ c, U (LV.leaf c) = U LV.center := by
  constructor
  · intro h c
    have h2 := sumC_eq_zero_nonneg b _ (fun c => mul_self_nonneg (volt U c)) h c
    exact (sub_eq_zero_iff _ _).mp (eq_zero_of_mul_self_eq_zero h2)
  · intro h
    unfold energy
    have e : ∀ c, volt U c * volt U c = 𝟘 := fun c => by
      unfold volt
      rw [h c, add_neg_cancel, zero_mul]
    rw [sumC_congr e, sumC_zero]

/-- **Exact kernel of the Kirchhoff operator**: `L U = 0 ↔ ∀ c, U_c = U_r`. -/
theorem lap_eq_zero_iff (U : LV b → QStar) :
    (∀ x, lap U x = 𝟘) ↔ ∀ c, U (LV.leaf c) = U LV.center := by
  constructor
  · intro h c
    have h2 := h (LV.leaf c)
    rw [lap_leaf] at h2
    exact (sub_eq_zero_iff _ _).mp h2
  · intro h x
    have hu : U = fun _ => U LV.center := funext fun y => by
      cases y with
      | center => rfl
      | leaf c => exact h c
    rw [hu]
    exact lap_const _ x

/-- **Grounded positive definiteness**: with the center grounded (`U_r = 0`), every nonzero
potential has strictly positive energy. -/
theorem grounded_energy_pos (U : LV b → QStar) (hg : U LV.center = 𝟘) (hne : ∃ x, U x ≠ 𝟘) :
    𝟘 < energy U := by
  obtain ⟨x, hx⟩ := hne
  cases x with
  | center => exact absurd hg hx
  | leaf c =>
    apply sumC_pos (fun c => mul_self_nonneg (volt U c)) c
    intro e
    apply hx
    apply eq_zero_of_mul_self_eq_zero
    have hv : volt U c = U (LV.leaf c) := by
      unfold volt
      rw [hg, neg_zero, add_zero]
    rw [hv] at e
    exact e

/-- The ungauged form is **not** definite: the nonzero constant potential has zero energy. -/
theorem ungauged_not_definite :
    energy (b := b) (fun _ => 𝟙) = 𝟘 ∧ (fun _ => (𝟙 : QStar)) (LV.center (b := b)) ≠ 𝟘 :=
  ⟨(energy_eq_zero_iff _).mpr (fun _ => rfl), one_ne_zero'⟩

/-! ## Linearity -/

theorem volt_add (U D : LV b → QStar) (c : Child b) :
    volt (fun x => U x + D x) c = volt U c + volt D c :=
  (sub_add_sub_comm _ _ _ _).symm

theorem volt_sub (U D : LV b → QStar) (c : Child b) :
    volt (fun x => U x + -D x) c = volt U c + -volt D c := by
  unfold volt
  rw [neg_add, neg_add, add_add_add_comm]

theorem lap_add (U D : LV b → QStar) (x : LV b) :
    lap (fun y => U y + D y) x = lap U x + lap D x := by
  cases x with
  | center =>
    rw [lap_center, lap_center, lap_center, sumC_congr (volt_add U D), sumC_add, neg_add]
  | leaf c => rw [lap_leaf, lap_leaf, lap_leaf, volt_add]

theorem lap_sub (U D : LV b → QStar) (x : LV b) :
    lap (fun y => U y + -D y) x = lap U x + -lap D x := by
  cases x with
  | center =>
    rw [lap_center, lap_center, lap_center, sumC_congr (volt_sub U D), sumC_sub, neg_add]
  | leaf c => rw [lap_leaf, lap_leaf, lap_leaf, volt_sub]

/-- Energy of a sum: `E(U + D) = E(U) + 2·Σ d(U) d(D) + E(D)`. -/
theorem energy_add (U D : LV b → QStar) :
    energy (fun x => U x + D x) = energy U + (𝟙 + 𝟙) * ebil U D + energy D := by
  unfold energy ebil
  rw [sumC_congr (fun c => by rw [volt_add, add_mul_self]), sumC_add, sumC_add, sumC_mul_left]

end LocalStar
end
