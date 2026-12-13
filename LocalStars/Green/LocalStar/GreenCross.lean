module

public import LocalStar.FinEnergy
public import LocalStar.GreenConverge

@[expose] public section

/-!
# Task 06 — B4–B6. The cross-energy identity of the nested grounded solutions

Fix `b ≥ 2`, a finitely supported source `φ : Charge b`, a terminal carrier `B ⊇ supp φ` and an
admissible cutoff `N` (exactly the Task 05 data of `Ugr`, `Egr`).  Write `n_k = N + k + 1`.

* `ugr N k B φ ∈ F₀(b)` — the actual Task 05 grounded solution `Ugr N k B φ.fn` on `T_{n_k}`,
  extended by zero outside `T_{n_k}` (`zext`).  It vanishes from depth `n_k` (`ugr_vanish`, derived
  from `Ugr_solution`: zero on the grounded level), and its global energy is the Task 05 finite
  energy: `E₀(u_k) = Egr N k B φ` (`ugr_energy`, from `Egr_energy`).
* **Finite Green identity** (`ugr_cross`): for every `v ∈ F₀(b)` vanishing from depth `n_j`
  (i.e. supported in the interior of the grounded tree `T_{n_j}`),
    `𝓔₀(u_j, v) = Σ_x φ(x) v(x)`  (`srcPair φ v`, a finite sum over the support of `φ`).
  Proof: summation by parts on `T_{n_j}` (`green`), the Kirchhoff equations `actT u_j = φ` at depth
  `< n_j` (`Ugr_solution`), and `v = 0` on the grounded level.
* **Nested orthogonality** (`ugr_cross_nested`): for `k ≤ j`, `𝓔₀(u_j, u_k) = E₀(u_k) = Egr N k B φ`.
* **Pythagorean identity** (`ugr_pythagoras`): for `k ≤ j`,
    `E₀(u_j − u_k) = Egr N j B φ − Egr N k B φ`.
  (Direction checked: the larger grounded tree has the larger energy, and `E₀(u_j − u_k) ≥ 0`.)
* **Energy-Cauchy with explicit modulus** (`ugr_cauchy`): with
  `gmod N B φ p = modulus N (archBound (S²) + (p + p))` (`S = Sconst B φ`, the Task 05 tail
  constant), for all `i, j ≥ gmod N B φ p`:  `E₀(u_i − u_j) ≤ 2^{−p} · 2^{−p}`.
  This controls differences of potentials (not just energies); it reuses `energy_tail`.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Green

open FTree Ground Energy

variable {b : TreeN}

/-- The source–potential pairing `Σ_x φ(x) v(x)` (finite: over the support witness of `φ`). -/
def srcPair (φ : Charge b) (v : Word (Child b) → QStar) : QStar :=
  sumL (nubL φ.supp) (fun x => φ.fn x * v x)

/-- `srcPair` is the terminal pairing on any carrier containing the support. -/
theorem srcPair_eq_dotB (φ : Charge b) {B : Terminals b} (hsupp : ∀ z, InL z φ.supp → InL z B.list)
    (v : Word (Child b) → QStar) : srcPair φ v = dotB B φ.fn v :=
  sumL_witness (nodup_nubL _) B.nodup (fun x hx => by rw [φ.vanish_nub x hx, zero_mul])
    (fun x hx => by rw [φ.vanish x (fun h => hx (hsupp x h)), zero_mul])

theorem srcPair_congr (φ : Charge b) {v w : Word (Child b) → QStar} (h : ∀ x, v x = w x) :
    srcPair φ v = srcPair φ w :=
  sumL_congr fun x _ => by rw [h x]

/-- **The zero-extended grounded solution** `u_k ∈ F₀(b)`. -/
def ugr (N k : TreeN) (B : Terminals b) (φ : Charge b) : FinPot b :=
  zext (N + succ k) (Ugr N k B φ.fn)

section Fixed

variable (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
  (φ : Charge b) (hsupp : ∀ z, InL z φ.supp → InL z B.list)

include hb hN hsupp

/-- `u_k` vanishes from the grounded level `n_k` on (derived from `Ugr_solution`). -/
theorem ugr_vanish (k : TreeN) : VanishFrom (ugr N k B φ).fn (N + succ k) :=
  zext_vanish (Ugr_solution hb hN k φ hsupp).1

/-- **The extension matches the finite energy**: `E₀(u_k) = Egr N k B φ`. -/
theorem ugr_energy (k : TreeN) : energy0 (ugr N k B φ) = Egr N k B φ.fn :=
  (energy0_zext (Ugr_solution hb hN k φ hsupp).1).trans (Egr_energy hb hN k φ.fn).1

/-- **Finite Green identity / summation by parts**: for `v` vanishing from depth `n_j`,
`𝓔₀(u_j, v) = Σ_x φ(x) v(x)`. -/
theorem ugr_cross (j : TreeN) (v : FinPot b) (hv : VanishFrom v.fn (N + succ j)) :
    ebil0 (ugr N j B φ) v = srcPair φ v.fn := by
  let T := Tfull b (N + succ j)
  rw [ebil0_eq (ugr_vanish hb hN φ hsupp j), ebilT_comm, ← green]
  have hsol := (Ugr_solution hb hN j φ hsupp).2
  have e1 : pairT T v.fn (actT T (ugr N j B φ).fn) = sumL T.verts (fun x => φ.fn x * v.fn x) := by
    unfold pairT
    refine sumL_congr fun x hx => ?_
    rw [actT_congr T (U := (ugr N j B φ).fn) (U' := Ugr N j B φ.fn) (fun y hy => zext_on hy) x]
    cases TreeN.eq_or_lt_of_le ((Tfull_mem _ x).mp hx) with
    | inl e => rw [hv x (by rw [e]; exact TreeN.le_refl _), zero_mul, mul_zero]
    | inr h => rw [hsol x h, mul_comm]
  rw [e1]
  refine sumL_witness T.nodup (nodup_nubL _) (fun x hx => ?_) (fun x hx => ?_)
  · rw [hv x (TreeN.le_of_lt (not_mem_Tfull_lt hx)), mul_zero]
  · rw [φ.vanish_nub x hx, zero_mul]

/-- **Nested orthogonality**: for `k ≤ j`, `𝓔₀(u_j, u_k) = E₀(u_k) = Egr N k B φ`. -/
theorem ugr_cross_nested {j k : TreeN} (hkj : PathLE k j) :
    ebil0 (ugr N j B φ) (ugr N k B φ) = Egr N k B φ.fn := by
  have hk := ugr_vanish hb hN φ hsupp k
  have hkj' : PathLE (N + succ k) (N + succ j) :=
    TreeN.add_le_add_left N (succ_le_succ' hkj)
  rw [ugr_cross hb hN φ hsupp j _ (vanishFrom_mono hk hkj'),
    ← ugr_cross hb hN φ hsupp k _ hk]
  exact ugr_energy hb hN φ hsupp k

/-- **Pythagorean identity** (`k ≤ j`): `E₀(u_j − u_k) = Egr_j − Egr_k`. -/
theorem ugr_pythagoras {j k : TreeN} (hkj : PathLE k j) :
    energy0 ((ugr N j B φ).sub (ugr N k B φ)) = Egr N j B φ.fn + -Egr N k B φ.fn := by
  rw [energy0_sub, ugr_cross_nested hb hN φ hsupp hkj, ugr_energy hb hN φ hsupp j,
    ugr_energy hb hN φ hsupp k]
  exact sub2_cancel _ _

omit hsupp in
/-- The explicit energy-Cauchy modulus (reusing the Task 05 tail constant). -/
def gmod (N : TreeN) (B : Terminals b) (φ : Charge b) (p : TreeN) : TreeN :=
  modulus N (archBound (Sconst B φ.fn * Sconst B φ.fn) + (p + p))

/-- Tail estimate in the form used below. -/
theorem ugr_tail {p k : TreeN} (hk : PathLE (gmod N B φ p) k) :
    pairG φ φ + -Egr N k B φ.fn ≤ eps p * eps p := by
  let a := archBound (Sconst B φ.fn * Sconst B φ.fn)
  have hk' : PathLE (modulus N (a + (p + p))) (N + succ k) :=
    TreeN.le_trans hk (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self k))
      (by rw [TreeN.add_comm N]; exact TreeN.le_add _ _))
  have h1 := (energy_tail hb hN φ hsupp (a + (p + p)) k hk').2
  have hS : Sconst B φ.fn * Sconst B φ.fn ≤ natCast (twoPow a) :=
    le_trans (le_archBound _) (natCast_le (TreeN.le_of_lt (lt_twoPow a)))
  have hb2 : eps (a + (p + p)) * (Sconst B φ.fn * Sconst B φ.fn) ≤ eps (p + p) := by
    rw [eps_add, mul_comm (eps a), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (eps_nonneg _)
      (mul_le_mul_of_nonneg_left (eps_nonneg a) hS)) ?_
    rw [mul_comm (eps a), natCast_twoPow_mul_eps, mul_one]
    exact TOField.le_refl _
  rw [← eps_add]
  exact le_trans h1 hb2

/-- **Effective energy-Cauchy theorem**: for all `i, j ≥ gmod N B φ p`,
`E₀(u_i − u_j) ≤ 2^{−p} · 2^{−p}`. -/
theorem ugr_cauchy (p i j : TreeN) (hi : PathLE (gmod N B φ p) i) (hj : PathLE (gmod N B φ p) j) :
    energy0 ((ugr N i B φ).sub (ugr N j B φ)) ≤ eps p * eps p := by
  have key : ∀ {i j : TreeN}, PathLE j i → PathLE (gmod N B φ p) j →
      energy0 ((ugr N i B φ).sub (ugr N j B φ)) ≤ eps p * eps p := by
    intro i j hji hj
    rw [ugr_pythagoras hb hN φ hsupp hji]
    exact le_trans (add_le_add_right _ (energy_le_limit hb hN i φ hsupp))
      (ugr_tail hb hN φ hsupp hj)
  cases TreeN.le_or_lt j i with
  | inl h => exact key h hj
  | inr h =>
    rw [energy0_sub_comm]
    exact key (TreeN.le_of_lt h) hi

end Fixed

end Green

end LocalStar
end
