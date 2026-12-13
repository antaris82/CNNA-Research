module

public import LocalStar.FinCoercive
public import LocalStar.ModCompletion
public import Foundation.OrderEstimates

@[expose] public section

/-!
# Task 06 — C7–C9 and D11 (part 1). The energy completion `H₀^E` and continuous point evaluation

* `energyForm b` — the global edge energy `ebil0` of `FinEnergy` as a `PosForm` (all fields are the
  proved finite identities); it is **definite** on `F₀(b)` for `b ≥ 1` (`energyForm_definite`).
* `HE b := Comp (energyForm b)` — **the tracked energy completion** `H₀^E` of `F₀(b)`; its pairing
  `cpair` is the completed energy `𝓔` with values in `TreeRStar`.
* **Point evaluation** (`b ≥ 2`).  The A3 lower bound gives
  `u(x)² ≤ S₀(u,u) ≤ 2(b+1) E₀(u)` (`eval_sq_le`), so evaluation at a fixed address is continuous for
  the energy seminorm with an explicit modulus (`eval_small`), extends to the completion
  (`evalC`, well defined: `eval_resp`) and agrees with evaluation on `F₀(b)` (`evalC_embed`).
  The construction is generic (`PosForm.EvalBound`) and is reused for the `ℓ²` completion.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ maxN)
open Word (depth)

namespace LocalStar

namespace Energy

open FTree Ground

variable {b : TreeN}

/-! ## The energy form -/

/-- **The global edge energy as a finite positive form.** -/
def energyForm (b : TreeN) : PosForm b where
  form := ebil0
  comm := ebil0_comm
  add_left := ebil0_add_left
  smul_left := ebil0_smul_left
  neg_left := ebil0_neg_left
  nonneg := energy0_nonneg
  congr := ebil0_congr

theorem energyForm_sq (u : FinPot b) : (energyForm b).sq u = energy0 u := rfl

/-- The energy is definite on `F₀(b)` for `b ≥ 1` (witness child `c`). -/
theorem energyForm_definite (c : Child b) : (energyForm b).Definite :=
  fun _ h => energy0_pos_def c h

/-- **The tracked energy completion** `H₀^E` of the finitely supported potentials. -/
abbrev HE (b : TreeN) : Type := Comp (energyForm b)

/-! ## Elementary order lemmas -/

/-! abs_le_of_sq_le is provided by Foundation.OrderEstimates. -/

theorem abs_le_one_add_of_sq_le {a M : QStar} (h : a * a ≤ M) : abs a ≤ 𝟙 + M := by
  have hM : 𝟘 ≤ M := le_trans (mul_self_nonneg a) h
  match lt_or_le 𝟙 (abs a) with
  | Or.inr hle =>
    refine le_trans hle ?_
    have h2 := add_le_add_left (𝟙 : QStar) hM
    rw [add_zero] at h2
    exact h2
  | Or.inl hlt =>
    have hA : abs a * abs a = a * a := by
      rw [← abs_mul, abs_of_nonneg (nonneg_of_zero_le (mul_self_nonneg a))]
    have h1 : abs a ≤ abs a * abs a := by
      have h2 := mul_le_mul_of_nonneg_left (abs_nonneg a) (le_of_lt hlt)
      rw [mul_one] at h2
      exact h2
    rw [hA] at h1
    refine le_trans (le_trans h1 h) ?_
    have h2 := add_le_add_right M (zero_le_one (K := QStar))
    rw [zero_add] at h2
    exact h2

theorem single_le_sumL {α : Type} {l : List α} {f : α → QStar} (hf : ∀ y, InL y l → 𝟘 ≤ f y)
    {x : α} (hx : InL x l) : f x ≤ sumL l f := by
  induction l with
  | nil => exact hx.elim
  | cons a l ih =>
    show f x ≤ f a + sumL l f
    cases hx with
    | inl e =>
      rw [e]
      have h := add_le_add_left (f a) (sumL_nonneg fun y hy => hf y (Or.inr hy))
      rw [add_zero] at h
      exact h
    | inr hx =>
      have h := add_le_add_right (sumL l f) (hf a (Or.inl rfl))
      rw [zero_add] at h
      exact le_trans (ih (fun y hy => hf y (Or.inr hy)) hx) h

/-! ## Point evaluation is controlled by the energy (`b ≥ 2`) -/

/-- A single value is controlled by the vertex `ℓ²` sum. -/
theorem sq_le_pair0 (u : FinPot b) (x : Word (Child b)) : u.fn x * u.fn x ≤ pair0 u u := by
  let n := TreeN.maxN u.dep (depth x)
  rw [pair0_eq (n := n) (vanishFrom_mono u.vanishFrom (succ_le_succ' (TreeN.le_maxN_left _ _)))]
  exact single_le_sumL (f := fun v => u.fn v * u.fn v) (fun _ _ => mul_self_nonneg _)
    ((Tfull_mem n x).mpr (TreeN.le_maxN_right _ _))

theorem inv_cUp_le_cLow {b : TreeN} (hb : PathLT TreeN.one b) : inv (cUp b) ≤ cLow b := by
  have h1 : 𝟙 < natCast (K := QStar) b := by
    have h := natCast_lt (K := QStar) hb
    rw [natCast_one] at h
    exact h
  have hge : 𝟙 ≤ natCast (K := QStar) b + -𝟙 := by
    have h := natCast_le (K := QStar) (TreeN.succ_le_of_lt hb)
    have e : natCast (K := QStar) (succ TreeN.one) = 𝟙 + 𝟙 := by
      rw [show natCast (K := QStar) (succ TreeN.one) = 𝟙 + natCast TreeN.one from rfl, natCast_one]
    rw [e] at h
    have h2 := add_le_add_right (-𝟙) h
    rw [add_assoc, add_neg_cancel, add_zero] at h2
    exact h2
  have hsq : 𝟙 ≤ (natCast (K := QStar) b + -𝟙) * (natCast b + -𝟙) := by
    have h := mul_le_mul zero_le_one hge zero_le_one hge
    rw [one_mul] at h
    exact h
  have h := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos (cUp_pos b))) hsq
  rw [one_mul] at h
  exact h

/-- `S₀(u,u) ≤ 2(b+1) E₀(u)` for `b ≥ 2`. -/
theorem pair0_le_cUp_energy {b : TreeN} (hb : PathLT TreeN.one b) (u : FinPot b) :
    pair0 u u ≤ cUp b * energy0 u := by
  have h1 := coercive_lower (Wired.zero_lt_of_one_lt hb) u
  have h2 := mul_le_mul_of_nonneg_right (pair0_nonneg u) (inv_cUp_le_cLow hb)
  have h3 := mul_le_mul_of_nonneg_left (le_of_lt (cUp_pos b)) (le_trans h2 h1)
  rw [← mul_assoc, mul_inv_self (ne_zero_of_pos (cUp_pos b)), one_mul] at h3
  exact h3

/-- **Point evaluation estimate** (`b ≥ 2`): `u(x)² ≤ 2(b+1) E₀(u)`. -/
theorem eval_sq_le {b : TreeN} (hb : PathLT TreeN.one b) (u : FinPot b) (x : Word (Child b)) :
    u.fn x * u.fn x ≤ cUp b * energy0 u :=
  le_trans (sq_le_pair0 u x) (pair0_le_cUp_energy hb u)

/-! ## Generic continuous evaluation on a tracked completion -/

/-- `Q` controls point values with the dyadic constant `2^r`. -/
def PosForm.EvalBound (Q : PosForm b) (r : TreeN) : Prop :=
  ∀ (u : FinPot b) (x : Word (Child b)), u.fn x * u.fn x ≤ natCast (twoPow r) * Q.sq u

/-- **Explicit continuity modulus of evaluation**: `Q(u) ≤ 2^{−(r+k)}·2^{−(r+k)}` implies
`|u(x)| ≤ 2^{−k}`. -/
theorem eval_small {Q : PosForm b} {r : TreeN} (hQ : Q.EvalBound r) {u : FinPot b} {k : TreeN}
    (h : Q.sq u ≤ eps (r + k) * eps (r + k)) (x : Word (Child b)) : abs (u.fn x) ≤ eps k := by
  refine abs_le_of_sq_le (eps_nonneg k) (le_trans (hQ u x) ?_)
  refine le_trans (mul_le_mul_of_nonneg_left (natCast_nonneg _) h) ?_
  have e : natCast (K := QStar) (twoPow r) * (eps (r + k) * eps (r + k)) =
      (natCast (twoPow r) * eps r) * (eps k * eps (r + k)) := by
    rw [eps_add r k, mul_assoc (natCast (twoPow r)) (eps r), mul_assoc (eps r) (eps k)]
  rw [e, natCast_twoPow_mul_eps, one_mul]
  exact mul_le_mul_of_nonneg_left (eps_nonneg k) (eps_le_eps (TreeN.le_add_left k r))

/-- Rational Cauchy data of the values at `x`. -/
def evalCSeq {Q : PosForm b} {r : TreeN} (hQ : Q.EvalBound r) (X : MC Q) (x : Word (Child b)) :
    CSeq QStar :=
  ⟨fun n => (X.seq n).fn x, fun k => X.mod (r + k), fun k i j hi hj =>
    eval_small hQ (X.cauchy (r + k) i j hi hj) x⟩

theorem eval_resp {Q : PosForm b} {r : TreeN} (hQ : Q.EvalBound r) {X X' : MC Q} (h : MRel Q X X')
    (x : Word (Child b)) : SeqEquiv (evalCSeq hQ X x).seq (evalCSeq hQ X' x).seq := fun k => by
  obtain ⟨N, hN⟩ := h (r + k)
  exact ⟨N, fun n hn => eval_small hQ (hN n hn) x⟩

/-- **The continuous extension of point evaluation** to the completion. -/
def evalC {Q : PosForm b} {r : TreeN} (hQ : Q.EvalBound r) (z : Comp Q) (x : Word (Child b)) :
    TreeRStar :=
  Quotient.lift (fun X => mkR (evalCSeq hQ X x)) (fun _ _ h => mkR_sound (eval_resp hQ h x)) z

theorem evalC_cls {Q : PosForm b} {r : TreeN} (hQ : Q.EvalBound r) (X : MC Q) (x : Word (Child b)) :
    evalC hQ (cls X) x = mkR (evalCSeq hQ X x) := rfl

/-- Evaluation on the completion extends evaluation on `F₀(b)`. -/
theorem evalC_embed {Q : PosForm b} {r : TreeN} (hQ : Q.EvalBound r) (u : FinPot b)
    (x : Word (Child b)) : evalC hQ (embed Q u) x = ofQ (u.fn x) :=
  mkR_sound (seqEquiv_of_eq fun _ => rfl)

/-- The dyadic evaluation constant of the energy (`2^r ≥ 2(b+1)`). -/
def evalExp (b : TreeN) : TreeN := archBound (cUp b)

/-- **The energy controls point values** (`b ≥ 2`). -/
theorem energy_evalBound {b : TreeN} (hb : PathLT TreeN.one b) :
    (energyForm b).EvalBound (evalExp b) := fun u x => by
  refine le_trans (eval_sq_le hb u x) (mul_le_mul_of_nonneg_right (energy0_nonneg u) ?_)
  exact le_trans (le_archBound _) (natCast_le (TreeN.le_of_lt (lt_twoPow _)))

end Energy

end LocalStar
end
