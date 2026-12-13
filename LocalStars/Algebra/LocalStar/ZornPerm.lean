module

public import LocalStar.ZornProperties
public import LocalStar.ChildPerm

@[expose] public section

/-!
# Child permutations, parity and the orientation of the Zorn product (Task 14, Part VI §15, §17)

**Parity without group theory.**  For a permutation `σ : CPerm four` the Boolean `evenP σ` is the
parity of the number of inversions of the tuple `(σ q₁, σ q₂, σ q₃, σ q₄)` (with respect to the
child index order).  `sgnQ σ ∈ {1, −1}` is the corresponding element of `QStar`.

**Volume law** (`vol_pull`): for every child permutation, the pull-back `x ↦ x ∘ σ` of transverse
vectors satisfies `vol(x∘σ, y∘σ, z∘σ) = sgnQ σ · vol(x, y, z)`.  The proof is a kernel-checked
case distinction over the `4⁴` tuples of children (only the 24 injective ones are nontrivial),
using the explicit formula `x(q₁) = −(x(q₂) + x(q₃) + x(q₄))` on `T`.  Consequences, all derived
from the volume law (no external permutation-group theorem):
* `sgnQ_values` (`±1`), `evenP_id`, `evenP_swap` (**every transposition is odd**),
  `sgnQ_comp` / `evenP_comp` (parity is multiplicative), `sgnQ_inv`.

**Action on `Z₄`** (`actZ`): block-diagonal, `(a, x, α, d) ↦ (a, σ·x, α ∘ σ⁻¹, d)` (push-forward
on `T`, contragredient on `T*`; no identification `T ≅ T*`).  Linear, unital, norm preserving,
bijective (`actZ_inv`).

**Equivariance classification** (`actZ_zmulSZ`): `σ(z ·_{λ,μ} w) = σz ·_{sλ, sμ} σw` with
`s = sgnQ σ`.  Hence:
* (A) even `σ`: `σ` is an automorphism of the fixed oriented product (`actZ_even_aut`);
* (B) every `σ` transports the product of orientation `vol` to the product of the transported
  orientation `s · vol` (`actZ_zmulSZ`);
* (C) odd `σ`: `σ` maps the product to the opposite-orientation product (`actZ_odd_opp`) and is
  **not** an automorphism of the fixed product (`actZ_odd_not_aut`);
* (D) `θ ∘ σ` is an automorphism for odd `σ` (`theta_actZ_odd_aut`): all orientations give
  isomorphic algebras.
* **Obstruction** (`no_full_S4_equivariance`): the fixed oriented product is not equivariant under
  the full block-diagonal `S₄` action (witness: the transposition of `q₁, q₂`).
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

open PolyId

/-! ## Values of transverse vectors at the four children -/

/-- The value at child `c` of the transverse vector with coordinates `(x₁, x₂, x₃)`. -/
def valG {α : Type} [Add α] [Neg α] (c : Child four) (x1 x2 x3 : α) : α :=
  if c = q1 then -(x1 + x2 + x3) else if c = q2 then x1 else if c = q3 then x2 else x3

theorem shift_a : Child.shift UnitChild.only t3a = q2 := Child.ext rfl
theorem shift_b : Child.shift UnitChild.only t3b = q3 := Child.ext rfl
theorem shift_c : Child.shift UnitChild.only t3c = q4 := Child.ext rfl

theorem cx_a (x : TT) : cx x t3a = x.1 q2 := by unfold cx; rw [shift_a]
theorem cx_b (x : TT) : cx x t3b = x.1 q3 := by unfold cx; rw [shift_b]
theorem cx_c (x : TT) : cx x t3c = x.1 q4 := by unfold cx; rw [shift_c]

theorem val_q1 (x : TT) : x.1 q1 = -(x.1 q2 + x.1 q3 + x.1 q4) := by
  have hs : 𝟘 + x.1 q1 + x.1 q2 + x.1 q3 + x.1 q4 = 𝟘 := x.2
  have h2 : x.1 q1 + (x.1 q2 + x.1 q3 + x.1 q4) = 𝟘 := by
    rw [add_assoc (x.1 q2), ← add_assoc, ← add_assoc, ← zero_add (x.1 q1)]
    exact hs
  exact add_eq_zero_iff_eq_neg h2

theorem value_eq (x : TT) (c : Child four) : x.1 c = valG c (cx x t3a) (cx x t3b) (cx x t3c) := by
  rw [cx_a, cx_b, cx_c]
  unfold valG
  rcases four_cases c with h | h | h | h <;> subst h
  · rw [ite_eq_left rfl, val_q1]
  · rw [ite_eq_right (by decide), ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]

theorem eval_valG (ρ : TreeN → QStar) (c : Child four) (p1 p2 p3 : PE) :
    (valG c p1 p2 p3).eval ρ = valG c (p1.eval ρ) (p2.eval ρ) (p3.eval ρ) := by
  unfold valG
  by_cases h1 : c = q1
  · rw [ite_eq_left h1, ite_eq_left h1]; rfl
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : c = q2
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      by_cases h3 : c = q3
      · rw [ite_eq_left h3, ite_eq_left h3]
      · rw [ite_eq_right h3, ite_eq_right h3]

/-! ## Inversion parity -/

/-- `c > d` in the child index order. -/
def gtB (c d : Child four) : Bool := !(tle c.idx d.idx)

def neB (c d : Child four) : Bool := !decide (c = d)

def distinctB (c1 c2 c3 c4 : Child four) : Bool :=
  neB c1 c2 && neB c1 c3 && neB c1 c4 && neB c2 c3 && neB c2 c4 && neB c3 c4

/-- Even number of inversions. -/
def evenB4 (c1 c2 c3 c4 : Child four) : Bool :=
  !(xor (xor (xor (gtB c1 c2) (gtB c1 c3)) (xor (gtB c1 c4) (gtB c2 c3))) (xor (gtB c2 c4) (gtB c3 c4)))

/-- The sign of a tuple as a symbolic constant (`0` if not injective). -/
def sgnP (c1 c2 c3 c4 : Child four) : PE :=
  match distinctB c1 c2 c3 c4, evenB4 c1 c2 c3 c4 with
  | true, true => PE.one
  | true, false => -PE.one
  | false, _ => PE.zero

/-- `∀ c` over the four children, as a Boolean. -/
def allQ (p : Child four → Bool) : Bool := p q1 && p q2 && p q3 && p q4

theorem allQ_spec {p : Child four → Bool} (h : allQ p = true) (c : Child four) : p c = true := by
  unfold allQ at h
  have e := Bool.and_eq_true_iff.mp h
  have e1 := Bool.and_eq_true_iff.mp e.1
  have e2 := Bool.and_eq_true_iff.mp e1.1
  rcases four_cases c with h' | h' | h' | h' <;> subst h'
  · exact e2.1
  · exact e2.2
  · exact e1.2
  · exact e.2

/-! ## The kernel-checked volume law -/

/-- Symbolic coordinates: `x ↦ vars 0..2`, `y ↦ 3..5`, `z ↦ 6..8`. -/
def detAt (c2 c3 c4 : Child four) : PE :=
  det3 (valG c2 (vv i0) (vv i1) (vv i2)) (valG c3 (vv i0) (vv i1) (vv i2)) (valG c4 (vv i0) (vv i1) (vv i2))
    (valG c2 (vv i3) (vv i4) (vv i5)) (valG c3 (vv i3) (vv i4) (vv i5)) (valG c4 (vv i3) (vv i4) (vv i5))
    (valG c2 (vv i6) (vv i7) (vv i8)) (valG c3 (vv i6) (vv i7) (vv i8)) (valG c4 (vv i6) (vv i7) (vv i8))

def detStd : PE := det3 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7) (vv i8)

def volCheck (c1 c2 c3 c4 : Child four) : Bool :=
  !distinctB c1 c2 c3 c4 || polyCheck (detAt c2 c3 c4) (sgnP c1 c2 c3 c4 * detStd)

/-- **Kernel certificate**: for every injective tuple `(c₁, c₂, c₃, c₄)`, the determinant of the
values at `(c₂, c₃, c₄)` of three transverse vectors is `sign(c₁ c₂ c₃ c₄)` times their volume. -/
theorem vol_law_check :
    allQ (fun c1 => allQ (fun c2 => allQ (fun c3 => allQ (fun c4 => volCheck c1 c2 c3 c4)))) = true := by
  decide +kernel

theorem sgnP_distinct {c1 c2 c3 c4 : Child four} (h : distinctB c1 c2 c3 c4 = true) (ρ : TreeN → QStar) :
    (sgnP c1 c2 c3 c4).eval ρ = (match evenB4 c1 c2 c3 c4 with | true => 𝟙 | false => -𝟙) := by
  unfold sgnP
  rw [h]
  cases evenB4 c1 c2 c3 c4 <;> rfl

theorem vol_values (c1 c2 c3 c4 : Child four) (h : distinctB c1 c2 c3 c4 = true) (x y z : TT) :
    det3 (x.1 c2) (x.1 c3) (x.1 c4) (y.1 c2) (y.1 c3) (y.1 c4) (z.1 c2) (z.1 c3) (z.1 c4) =
    (sgnP c1 c2 c3 c4).eval (lookup []) * vol x y z := by
  have hc := allQ_spec (allQ_spec (allQ_spec (allQ_spec vol_law_check c1) c2) c3) c4
  unfold volCheck at hc
  rw [h] at hc
  have hp : polyCheck (detAt c2 c3 c4) (sgnP c1 c2 c3 c4 * detStd) = true := hc
  let ρ : TreeN → QStar := lookup [cx x t3a, cx x t3b, cx x t3c, cx y t3a, cx y t3b, cx y t3c,
    cx z t3a, cx z t3b, cx z t3c]
  have e := polyCheck_sound ρ hp
  have eL : (detAt c2 c3 c4).eval ρ = det3 (x.1 c2) (x.1 c3) (x.1 c4) (y.1 c2) (y.1 c3) (y.1 c4)
      (z.1 c2) (z.1 c3) (z.1 c4) := by
    show det3 ((valG c2 (vv i0) (vv i1) (vv i2)).eval ρ) ((valG c3 (vv i0) (vv i1) (vv i2)).eval ρ)
      ((valG c4 (vv i0) (vv i1) (vv i2)).eval ρ) ((valG c2 (vv i3) (vv i4) (vv i5)).eval ρ)
      ((valG c3 (vv i3) (vv i4) (vv i5)).eval ρ) ((valG c4 (vv i3) (vv i4) (vv i5)).eval ρ)
      ((valG c2 (vv i6) (vv i7) (vv i8)).eval ρ) ((valG c3 (vv i6) (vv i7) (vv i8)).eval ρ)
      ((valG c4 (vv i6) (vv i7) (vv i8)).eval ρ) = _
    rw [eval_valG, eval_valG, eval_valG, eval_valG, eval_valG, eval_valG, eval_valG, eval_valG,
      eval_valG]
    show det3 (valG c2 (cx x t3a) (cx x t3b) (cx x t3c)) (valG c3 (cx x t3a) (cx x t3b) (cx x t3c)) (valG c4 (cx x t3a) (cx x t3b) (cx x t3c)) (valG c2 (cx y t3a) (cx y t3b) (cx y t3c)) (valG c3 (cx y t3a) (cx y t3b) (cx y t3c)) (valG c4 (cx y t3a) (cx y t3b) (cx y t3c)) (valG c2 (cx z t3a) (cx z t3b) (cx z t3c)) (valG c3 (cx z t3a) (cx z t3b) (cx z t3c)) (valG c4 (cx z t3a) (cx z t3b) (cx z t3c)) = _
    rw [← value_eq, ← value_eq, ← value_eq, ← value_eq, ← value_eq, ← value_eq, ← value_eq,
      ← value_eq, ← value_eq]
  have eS : (sgnP c1 c2 c3 c4).eval ρ = (sgnP c1 c2 c3 c4).eval (lookup []) := by
    rw [sgnP_distinct h, sgnP_distinct h]
  rw [← eL, e]
  show (sgnP c1 c2 c3 c4).eval ρ * detStd.eval ρ = _
  rw [eS]
  rfl

/-! ## Pull-back and push-forward of transverse vectors -/

variable (σ : CPerm four)

/-- Pull-back `x ↦ x ∘ σ`. -/
def pullT (x : TT) : TT := ⟨fun i => x.1 (σ.fwd i), inS_perm σ.fwd σ.bwd σ.fb σ.bf x.2⟩

/-- Push-forward `σ · x = x ∘ σ⁻¹` (so that `σ · e_c = e_{σ c}`). -/
def pushT (x : TT) : TT := pullT (CPerm.inv σ) x

theorem pull_push (x : TT) : pullT σ (pushT σ x) = x := TT_ext fun i => congrArg x.1 (σ.bf i)
theorem push_pull (x : TT) : pushT σ (pullT σ x) = x := TT_ext fun i => congrArg x.1 (σ.fb i)

/-- The sign of `σ` as an element of `QStar`. -/
def sgnQ : QStar := (sgnP (σ.fwd q1) (σ.fwd q2) (σ.fwd q3) (σ.fwd q4)).eval (lookup [])

/-- The inversion parity of `σ`. -/
def evenP : Bool := evenB4 (σ.fwd q1) (σ.fwd q2) (σ.fwd q3) (σ.fwd q4)

theorem distinct_perm : distinctB (σ.fwd q1) (σ.fwd q2) (σ.fwd q3) (σ.fwd q4) = true := by
  have ne : ∀ {c d : Child four}, c ≠ d → neB (σ.fwd c) (σ.fwd d) = true := fun {c d} h => by
    unfold neB
    rw [decide_eq_false (fun e => h (CPerm.fwd_injective σ e))]
    rfl
  unfold distinctB
  rw [ne (by decide), ne (by decide), ne (by decide), ne (by decide), ne (by decide), ne (by decide)]
  rfl

theorem sgnQ_eq : sgnQ σ = (match evenP σ with | true => 𝟙 | false => -𝟙) :=
  sgnP_distinct (distinct_perm σ) _

/-- **Volume law** `vol(x∘σ, y∘σ, z∘σ) = sgn(σ) vol(x, y, z)`. -/
theorem vol_pull (x y z : TT) : vol (pullT σ x) (pullT σ y) (pullT σ z) = sgnQ σ * vol x y z := by
  have h := vol_values _ _ _ _ (distinct_perm σ) x y z
  unfold vol
  rw [cx_a, cx_b, cx_c, cx_a, cx_b, cx_c, cx_a, cx_b, cx_c]
  exact h

theorem sgnQ_values : sgnQ σ = 𝟙 ∨ sgnQ σ = -𝟙 := by
  rw [sgnQ_eq]
  cases evenP σ
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem sgnQ_sq : sgnQ σ * sgnQ σ = 𝟙 := by
  rcases sgnQ_values σ with h | h <;> rw [h]
  · exact mul_one _
  · rw [neg_mul_neg, one_mul]

theorem sgnQ_ne_zero : sgnQ σ ≠ 𝟘 := fun h => by
  have e := sgnQ_sq σ
  rw [h, zero_mul] at e
  exact zero_ne_one e

/-- The sign is determined by the parity. -/
theorem sgnQ_one_iff : sgnQ σ = 𝟙 ↔ evenP σ = true := by
  rw [sgnQ_eq]
  cases evenP σ
  · exact ⟨fun h => absurd h.symm one_ne_neg_one', fun h => Bool.noConfusion h⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem evenP_id : evenP (CPerm.id four) = true := by decide

/-- **Every transposition is odd.** -/
theorem evenP_swap {i j : Child four} (h : i ≠ j) : evenP (CPerm.swap i j) = false := by
  rcases four_cases i with hi | hi | hi | hi <;> rcases four_cases j with hj | hj | hj | hj <;>
    subst hi <;> subst hj <;> first | exact absurd rfl h | decide

theorem pull_comp (τ : CPerm four) (x : TT) : pullT (CPerm.comp σ τ) x = pullT τ (pullT σ x) := rfl

/-- **Parity is multiplicative**: `sgn(σ τ) = sgn σ · sgn τ`. -/
theorem sgnQ_comp (τ : CPerm four) : sgnQ (CPerm.comp σ τ) = sgnQ σ * sgnQ τ := by
  have e := vol_pull (CPerm.comp σ τ) (fT t3a) (fT t3b) (fT t3c)
  rw [pull_comp, pull_comp, pull_comp, vol_pull, vol_pull, vol_basis, mul_one, mul_one] at e
  rw [← e, mul_comm]

theorem evenP_comp (τ : CPerm four) : evenP (CPerm.comp σ τ) = (evenP σ == evenP τ) := by
  have e := sgnQ_comp σ τ
  rw [sgnQ_eq, sgnQ_eq σ, sgnQ_eq τ] at e
  revert e
  cases evenP (CPerm.comp σ τ) <;> cases evenP σ <;> cases evenP τ <;> intro e
  · have e' : -𝟙 = -𝟙 * -(𝟙 : QStar) := e
    rw [neg_mul_neg, one_mul] at e'; exact absurd e'.symm one_ne_neg_one'
  · rfl
  · rfl
  · have e' : -𝟙 = 𝟙 * (𝟙 : QStar) := e
    rw [one_mul] at e'; exact absurd e'.symm one_ne_neg_one'
  · rfl
  · have e' : 𝟙 = -𝟙 * (𝟙 : QStar) := e
    rw [neg_mul, one_mul] at e'; exact absurd e' one_ne_neg_one'
  · have e' : 𝟙 = 𝟙 * -(𝟙 : QStar) := e
    rw [one_mul] at e'; exact absurd e' one_ne_neg_one'
  · rfl

theorem sgnQ_inv : sgnQ (CPerm.inv σ) = sgnQ σ := by
  have e := sgnQ_comp σ (CPerm.inv σ)
  have hid : sgnQ (CPerm.comp σ (CPerm.inv σ)) = 𝟙 := by
    have e2 := vol_pull (CPerm.comp σ (CPerm.inv σ)) (fT t3a) (fT t3b) (fT t3c)
    have hp : ∀ x, pullT (CPerm.comp σ (CPerm.inv σ)) x = x := fun x => TT_ext fun i =>
      congrArg x.1 (σ.fb i)
    rw [hp, hp, hp, vol_basis, mul_one] at e2
    exact e2.symm
  rw [hid] at e
  have e3 : sgnQ σ * sgnQ (CPerm.inv σ) = sgnQ σ * sgnQ σ := by rw [← e, sgnQ_sq]
  exact mul_left_cancel' (sgnQ_ne_zero σ) e3

theorem vol_push (x y z : TT) : vol (pushT σ x) (pushT σ y) (pushT σ z) = sgnQ σ * vol x y z := by
  unfold pushT
  rw [vol_pull, sgnQ_inv]

/-! ## The block-diagonal action on `Z₄` -/

/-- Contragredient action on `T*`: `(σ · α)(y) = α(σ⁻¹ · y)`. -/
def pushD (α : TD) : TD where
  fn := fun y => α.fn (pullT σ y)
  map_add := fun y y' => α.map_add (pullT σ y) (pullT σ y')
  map_smul := fun c y => α.map_smul c (pullT σ y)

/-- Its inverse. -/
def pullD (γ : TD) : TD where
  fn := fun y => γ.fn (pushT σ y)
  map_add := fun y y' => γ.map_add (pushT σ y) (pushT σ y')
  map_smul := fun c y => γ.map_smul c (pushT σ y)

theorem pushD_pullD (γ : TD) : pushD σ (pullD σ γ) = γ :=
  TD_ext fun y => congrArg γ.fn (push_pull σ y)

theorem pushD_eval (α : TD) (x : TT) : (pushD σ α).fn (pushT σ x) = α.fn x :=
  congrArg α.fn (pull_push σ x)

/-- The block-diagonal action `(a, x, α, d) ↦ (a, σ·x, σ·α, d)`. -/
def actZ (z : Z4) : Z4 := ⟨z.a, pushT σ z.x, pushD σ z.al, z.d⟩

theorem crossTT_push (x y : TT) :
    crossTT (pushT σ x) (pushT σ y) = smulD (sgnQ σ) (pushD σ (crossTT x y)) :=
  TD_ext fun t => by
    show vol (pushT σ x) (pushT σ y) t = sgnQ σ * vol x y (pullT σ t)
    rw [← vol_push, push_pull]

theorem volD_push (α β γ : TD) : volD (pushD σ α) (pushD σ β) (pushD σ γ) = sgnQ σ * volD α β γ := by
  have e := pair_det (pushD σ α) (pushD σ β) (pushD σ γ) (pushT σ (fT t3a)) (pushT σ (fT t3b))
    (pushT σ (fT t3c))
  rw [pushD_eval, pushD_eval, pushD_eval, pushD_eval, pushD_eval, pushD_eval, pushD_eval, pushD_eval,
    pushD_eval, pair_det, vol_push, vol_basis, mul_one, mul_one] at e
  have e2 : sgnQ σ * volD α β γ = sgnQ σ * (volD (pushD σ α) (pushD σ β) (pushD σ γ) * sgnQ σ) := by
    rw [e]
  rw [e2, mul_comm (volD _ _ _), ← mul_assoc, sgnQ_sq, one_mul]

theorem crossDD_push (α β : TD) :
    crossDD (pushD σ α) (pushD σ β) = smulT (sgnQ σ) (pushT σ (crossDD α β)) := by
  symm
  apply crossDD_unique
  intro γ
  rw [γ.map_smul]
  have e : γ.fn (pushT σ (crossDD α β)) = (pullD σ γ).fn (crossDD α β) := rfl
  rw [e, crossDD_eval, ← pushD_pullD σ γ, volD_push, pushD_pullD]

theorem Z4_mk_eq {a a' d d' : QStar} {x x' : TT} {α α' : TD} (ha : a = a') (hx : x = x') (hl : α = α')
    (hd : d = d') : (⟨a, x, α, d⟩ : Z4) = ⟨a', x', α', d'⟩ := by
  rw [ha, hx, hl, hd]

/-- **Equivariance law**: `σ(z ·_{λ,μ} w) = σz ·_{sλ, sμ} σw` with `s = sgn σ`. -/
theorem actZ_zmulSZ (lam mu : QStar) (z w : Z4) :
    actZ σ (zmulSZ lam mu z w) = zmulSZ (sgnQ σ * lam) (sgnQ σ * mu) (actZ σ z) (actZ σ w) := by
  apply Z4_mk_eq
  · show z.a * w.a + w.al.fn z.x = z.a * w.a + (pushD σ w.al).fn (pushT σ z.x)
    rw [pushD_eval]
  · apply TT_ext
    intro i
    show z.a * w.x.1 (σ.bwd i) + w.d * z.x.1 (σ.bwd i) + -(mu * (crossDD z.al w.al).1 (σ.bwd i)) =
      z.a * w.x.1 (σ.bwd i) + w.d * z.x.1 (σ.bwd i) +
        -(sgnQ σ * mu * (crossDD (pushD σ z.al) (pushD σ w.al)).1 i)
    rw [crossDD_push]
    show _ = _ + -(sgnQ σ * mu * (sgnQ σ * (crossDD z.al w.al).1 (σ.bwd i)))
    rw [mul_comm (sgnQ σ) mu, mul_assoc, ← mul_assoc (sgnQ σ), sgnQ_sq, one_mul]
  · apply TD_ext
    intro t
    show w.a * z.al.fn (pullT σ t) + z.d * w.al.fn (pullT σ t) + lam * vol z.x w.x (pullT σ t) =
      w.a * z.al.fn (pullT σ t) + z.d * w.al.fn (pullT σ t) +
        sgnQ σ * lam * (crossTT (pushT σ z.x) (pushT σ w.x)).fn t
    rw [crossTT_push]
    show _ = _ + sgnQ σ * lam * (sgnQ σ * vol z.x w.x (pullT σ t))
    rw [mul_comm (sgnQ σ) lam, mul_assoc, ← mul_assoc (sgnQ σ), sgnQ_sq, one_mul]
  · show z.d * w.d + z.al.fn w.x = z.d * w.d + (pushD σ z.al).fn (pushT σ w.x)
    rw [pushD_eval]

theorem actZ_inv (z : Z4) : actZ (CPerm.inv σ) (actZ σ z) = z := by
  cases z with
  | mk a x α d =>
    show (⟨a, pushT (CPerm.inv σ) (pushT σ x), pushD (CPerm.inv σ) (pushD σ α), d⟩ : Z4) = ⟨a, x, α, d⟩
    refine Z4_mk_eq rfl ?_ ?_ rfl
    · apply TT_ext
      intro i
      show x.1 (σ.bwd (σ.fwd i)) = x.1 i
      rw [σ.bf]
    · apply TD_ext
      intro y
      show α.fn (pullT σ (pullT (CPerm.inv σ) y)) = α.fn y
      exact congrArg α.fn (TT_ext fun i => congrArg y.1 (σ.bf i))

theorem actZ_inv' (z : Z4) : actZ σ (actZ (CPerm.inv σ) z) = z := actZ_inv (CPerm.inv σ) z

theorem actZ_one : actZ σ oneZ = oneZ := Z4_mk_eq rfl (TT_ext fun _ => rfl) (TD_ext fun _ => rfl) rfl

theorem actZ_norm (z : Z4) : normZ (actZ σ z) = normZ z := by
  unfold normZ actZ
  show z.a * z.d + -(pushD σ z.al).fn (pushT σ z.x) = _
  rw [pushD_eval]

/-- (A) **Even relabellings are automorphisms** of the fixed oriented product. -/
theorem actZ_even_aut (h : evenP σ = true) (z w : Z4) :
    actZ σ (zmul z w) = zmul (actZ σ z) (actZ σ w) := by
  rw [← zmulSZ_one, actZ_zmulSZ, (sgnQ_one_iff σ).mpr h, mul_one, zmulSZ_one]

/-- (C) **Odd relabellings map the product to the opposite-orientation product.** -/
theorem actZ_odd_opp (h : evenP σ = false) (z w : Z4) :
    actZ σ (zmul z w) = zmulOpp (actZ σ z) (actZ σ w) := by
  have hs : sgnQ σ = -𝟙 := by rw [sgnQ_eq, h]
  rw [← zmulSZ_one, actZ_zmulSZ, hs, mul_one]
  rfl

/-- (D) For odd `σ`, `θ ∘ σ` is an automorphism (orientation reversal is an isomorphism). -/
theorem theta_actZ_odd_aut (h : evenP σ = false) (z w : Z4) :
    thetaZ (actZ σ (zmul z w)) = zmul (thetaZ (actZ σ z)) (thetaZ (actZ σ w)) := by
  rw [actZ_odd_opp σ h, theta_iso]

/-- (C') **Odd relabellings are not automorphisms** of the fixed oriented product. -/
theorem actZ_odd_not_aut (h : evenP σ = false) :
    ¬ ∀ z w, actZ σ (zmul z w) = zmul (actZ σ z) (actZ σ w) := by
  intro hall
  apply opposite_ne
  have e := hall (actZ (CPerm.inv σ) X1) (actZ (CPerm.inv σ) X2)
  rw [actZ_odd_opp σ h, actZ_inv', actZ_inv'] at e
  exact e

/-- **Obstruction to full fixed-product `S₄` equivariance** for the block-diagonal action. -/
theorem no_full_S4_equivariance :
    ¬ ∀ σ : CPerm four, ∀ z w, actZ σ (zmul z w) = zmul (actZ σ z) (actZ σ w) := fun hall =>
  actZ_odd_not_aut (CPerm.swap q1 q2) (evenP_swap (by decide)) (hall _)

end Zorn
end LocalStar
end
