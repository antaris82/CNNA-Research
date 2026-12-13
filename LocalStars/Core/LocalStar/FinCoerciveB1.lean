module

public import LocalStar.FinCoercive

@[expose] public section

/-!
# Task 06 — A3 for `b = 1`: definite energy, but no uniform coercivity constant

For every `b`, the indicator `ballPot k` of the finite ball `T_k` (all words of depth `≤ k`) is a
finitely supported potential with

  `E₀(ballPot k) = b · b^k`  (`ballPot_energy`: only the `b^{k+1}` edges leaving `T_k` carry
  voltage) and `S₀(ballPot k) = #T_k` (`ballPot_pair`).

For `b = 1` (the unary tree is a single ray) this gives `E₀ = 1` and `S₀ = k + 1` on arbitrarily
long paths, hence **no positive constant** `c` satisfies `c · S₀(u,u) ≤ E₀(u)` on `F₀(1)`
(`no_uniform_coercivity_b1`), while `E₀` is still positive definite on `F₀(1)`
(`energy0_pos_def_b1`).  For `b ≥ 2` the constant `(b−1)²/(2(b+1))` works (`coercive_bounds`).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Energy

open FTree Ground

variable {b : TreeN}

/-- The indicator of the ball `T_k`. -/
def ballPot (b k : TreeN) : FinPot b where
  fn := fun x => ind (memB x (ballL b k))
  supp := ballL b k
  vanish := fun x hx => by
    show ind (memB x (ballL b k)) = 𝟘
    rw [memB_false hx]
    rfl

theorem ballPot_in {k : TreeN} {x : Word (Child b)} (h : PathLE (depth x) k) :
    (ballPot b k).fn x = 𝟙 := by
  show ind (memB x (ballL b k)) = 𝟙
  rw [memB_true (l := ballL b k) ((Tfull_mem (b := b) k x).mpr h)]
  rfl

theorem ballPot_out {k : TreeN} {x : Word (Child b)} (h : PathLT k (depth x)) :
    (ballPot b k).fn x = 𝟘 := by
  show ind (memB x (ballL b k)) = 𝟘
  rw [memB_false (l := ballL b k) (fun hm => TreeN.not_lt_of_le ((Tfull_mem (b := b) k x).mp hm) h)]
  rfl

theorem ballPot_vanish (k : TreeN) : VanishFrom (ballPot b k).fn (succ k) :=
  fun _ hx => ballPot_out (TreeN.lt_of_succ_le hx)

/-- The star term of `ballPot k` is `b` on level `k` and zero elsewhere. -/
theorem ballPot_star (k : TreeN) (v : Word (Child b)) :
    sumC b (fun c => ((ballPot b k).fn (c :: v) + -(ballPot b k).fn v) *
      ((ballPot b k).fn (c :: v) + -(ballPot b k).fn v)) =
      ind (decide (depth v = k)) * natCast b := by
  match TreeN.lt_or_eq_or_gt (depth v) k with
  | Or.inl h =>
    rw [sumC_eq_zero (fun c => by
      rw [ballPot_in (x := c :: v) (TreeN.succ_le_of_lt h), ballPot_in (x := v) (TreeN.le_of_lt h),
        add_neg_cancel, zero_mul]),
      decide_eq_false (TreeN.ne_of_lt h)]
    exact (zero_mul _).symm
  | Or.inr (Or.inl h) =>
    rw [sumC_congr (g := fun _ => 𝟙) (fun c => by
      rw [ballPot_out (show PathLT k (depth (c :: v)) from by
        rw [depth_cons, h]; exact TreeN.lt_succ_self k), ballPot_in (show PathLE (depth v) k from by
        rw [h]; exact TreeN.le_refl k), zero_add, neg_mul_neg, one_mul]), sumC_const, mul_one,
      decide_eq_true h]
    exact (one_mul _).symm
  | Or.inr (Or.inr h) =>
    rw [sumC_eq_zero (fun c => by
      rw [ballPot_out (TreeN.lt_trans h (TreeN.lt_succ_self _)), ballPot_out h, neg_zero, add_zero,
        zero_mul]),
      decide_eq_false (fun e => TreeN.ne_of_lt h e.symm)]
    exact (zero_mul _).symm

/-- **Energy of the ball indicator**: `E₀(ballPot k) = b · b^k`. -/
theorem ballPot_energy (k : TreeN) :
    energy0 (ballPot b k) = natCast b * natCast (Wired.powN b k) := by
  rw [energy0_eq_energyT (ballPot_vanish k), energyT_Tfull_star (ballPot_vanish k),
    sumL_congr (fun v _ => ballPot_star k v)]
  rw [← sumL_sub_carrier (nodup_levelL k) (nodup_ballL (succ k))
    (fun v hv => (Tfull_mem (succ k) v).mpr (by
      rw [(mem_levelL k v).mp hv]; exact TreeN.le_of_lt (TreeN.lt_succ_self k)))
    (fun v _ hv => by
      rw [decide_eq_false (fun e => hv ((mem_levelL k v).mpr e))]
      exact zero_mul _)]
  rw [sumL_congr (g := fun _ => natCast b * 𝟙) (fun v hv => by
    rw [decide_eq_true ((mem_levelL k v).mp hv), mul_one]
    exact one_mul _), sumL_mul_left, level_count]

/-- **Vertex sum of the ball indicator**: `S₀(ballPot k) = #T_k`. -/
theorem ballPot_pair (k : TreeN) :
    pair0 (ballPot b k) (ballPot b k) = sumL (ballL b k) (fun _ => 𝟙) := by
  rw [pair0_eq (ballPot_vanish k)]
  exact sumL_congr fun x hx => by
    rw [ballPot_in ((Tfull_mem k x).mp hx), one_mul]

/-- The unary ball `T_k` has `k + 1` vertices. -/
theorem ball_count_one : (k : TreeN) → sumL (ballL TreeN.one k) (fun _ => (𝟙 : QStar)) = natCast (succ k)
  | [] => rfl
  | u :: k => by
    cases u
    show sumL (appL (ballL TreeN.one k) (levelL TreeN.one (succ k))) (fun _ => (𝟙 : QStar)) =
      natCast (succ (succ k))
    rw [sumL_appL, ball_count_one k, level_count, Wired.natCast_powN, natCast_one, Wired.pw_one_base]
    exact add_comm _ _

/-- For `b = 1`: `E₀(ballPot k) = 1` and `S₀(ballPot k) = k + 1`. -/
theorem ballPot_b1 (k : TreeN) :
    energy0 (ballPot TreeN.one k) = 𝟙 ∧
      pair0 (ballPot TreeN.one k) (ballPot TreeN.one k) = natCast (succ k) := by
  refine ⟨?_, (ballPot_pair k).trans (ball_count_one k)⟩
  rw [ballPot_energy, Wired.natCast_powN, natCast_one, Wired.pw_one_base, one_mul]

/-- **`b = 1`: no uniform coercivity constant.**  For every rational `c > 0` there is a nonzero
finitely supported potential (an explicit long path indicator) with `E₀(u) < c · S₀(u,u)`. -/
theorem no_uniform_coercivity_b1 (c : QStar) (hc : 𝟘 < c) :
    ∃ u : FinPot TreeN.one, (∃ x, u.fn x ≠ 𝟘) ∧ energy0 u < c * pair0 u u := by
  let k := archBound (inv c)
  refine ⟨ballPot TreeN.one k, ⟨[], by rw [ballPot_in (x := []) (TreeN.zero_le k)]; exact one_ne_zero'⟩, ?_⟩
  obtain ⟨hE, hS⟩ := ballPot_b1 k
  rw [hE, hS]
  have h1 : inv c < natCast (succ k) := by
    refine lt_of_le_of_lt (le_archBound (inv c)) ?_
    exact natCast_lt (TreeN.lt_succ_self k)
  have h2 : 𝟘 < natCast (K := QStar) (succ k) + -inv c := by
    have h := add_lt_add_right (-inv c) h1
    rw [add_neg_cancel] at h
    exact h
  have h3 := mul_pos hc h2
  rw [left_distrib, mul_neg, mul_inv_self (ne_zero_of_pos hc)] at h3
  have h4 := add_lt_add_right 𝟙 h3
  rw [zero_add, add_assoc, neg_add_cancel, add_zero] at h4
  exact h4

/-- Equivalently: no `c > 0` satisfies `c S₀ ≤ E₀` on all of `F₀(1)`. -/
theorem not_coercive_b1 :
    ¬ ∃ c : QStar, 𝟘 < c ∧ ∀ u : FinPot TreeN.one, c * pair0 u u ≤ energy0 u := by
  intro ⟨c, hc, h⟩
  obtain ⟨u, _, hu⟩ := no_uniform_coercivity_b1 c hc
  exact not_lt_of_le (h u) hu

/-- **`b = 1`: the energy is still positive definite on `F₀(1)`.** -/
theorem energy0_pos_def_b1 {u : FinPot TreeN.one} (h : energy0 u = 𝟘) : ∀ x, u.fn x = 𝟘 :=
  energy0_pos_def (Child.first (TreeN.zero_lt_succ TreeN.zero)) h

end Energy

end LocalStar
end
