module

public import LocalStar.ShuntBounds
public import LocalStar.TailShunt

@[expose] public section

/-!
# Task 04 — C8–C10. Shunt stability, explicit convergence modulus, cutoff independence

* `sumL_level_ind` — a sum over `T_N` weighted by the level-`N` indicator is the sum over the
  level list.
* `Kcore_sub` — exact variation of the finite-core response with the shunt:
  `K_N(g₁)(x,y) − K_N(g₂)(x,y) = (g₁ − g₂) · S`, `S = Σ_{v ∈ level N} U^{x}_{g₂}(v) U^{y}_{g₁}(v)`;
  `Kcore_S_bounds` — `0 ≤ S ≤ b^N` (maximum principle).
* **`Kcore_stability`** — `|K_N(g₁)(x,y) − K_N(g₂)(x,y)| ≤ b^N · |g₁ − g₂|` for all shunts
  `g₁, g₂ ≥ 0` (the constant is the level count `b^N`, better than the suggested `2 b^N`);
  `Kcore_monotone` — `0 ≤ K_N(g₁) − K_N(g₂) ≤ b^N (g₁ − g₂)` for `g₂ ≤ g₁`.
* `KcoreInf N B := K_N(b − 1)` — the finite-core candidate, *derived* from the core construction
  with the fixed-point shunt; `Kgr_error` — `|K(N+k+1,B)(x,y) − K_N(b−1)(x,y)| ≤ b^N · (1/b)^k`.
* `modulus N m := N + (N + m + 1)` — **explicit intrinsic modulus**; `Kgr_tail` — for every
  `m` and every `n ≥ modulus N m`, `|K(n,B)(x,y) − K_N(b−1)(x,y)| ≤ 2^{−m}` (`b ≥ 2`, any
  admissible `N`, any terminals).
* **Cutoff independence**: `KcoreInf_succ`, `KcoreInf_add`, `KcoreInf_indep` — for admissible
  `N, M`, `K_N(b−1)` and `K_M(b−1)` agree entrywise on all addresses (from the one-level
  reduction `shunt_step` and the fixed point `tailMap_Ginf`).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Ground

open FTree Shunt
open Wired (wiredR)

variable {b : TreeN}

/-! ## Level-weighted sums -/

theorem sumL_level_ind (N : TreeN) (h : Word (Child b) → QStar) :
    sumL (Tfull b N).verts (fun v => ind (decide (depth v = N)) * h v) = sumL (levelL b N) h := by
  rw [← sumL_sub_carrier (nodup_levelL N) (Tfull b N).nodup
    (fun v hv => level_mem_Tfull N ((mem_levelL N v).mp hv))
    (f := fun v => ind (decide (depth v = N)) * h v) (fun v _ hv => by
      show ind (decide (depth v = N)) * h v = 𝟘
      rw [decide_eq_false (fun e => hv ((mem_levelL N v).mpr e)), ind_false, zero_mul])]
  exact sumL_congr fun v hv => by rw [decide_eq_true ((mem_levelL N v).mp hv), ind_true, one_mul]

/-! ## Exact shunt variation and the stability estimate -/

/-- The level-`N` interaction sum of the variation formula. -/
def coreS (N : TreeN) (g₁ g₂ : QStar) (B : Terminals b) (x y : Word (Child b)) : QStar :=
  sumL (levelL b N) (fun v => harmS (Tfull b N) (levelShunt N g₂) B.memB (pt x) v *
    harmS (Tfull b N) (levelShunt N g₁) B.memB (pt y) v)

/-- **Exact variation formula** of the finite-core response. -/
theorem Kcore_sub {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g₁ g₂ : QStar}
    (hg₁ : 𝟘 ≤ g₁) (hg₂ : 𝟘 ≤ g₂) {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) :
    Kcore N g₁ B x y + -Kcore N g₂ B x y = (g₁ + -g₂) * coreS N g₁ g₂ B x y := by
  unfold Kcore
  rw [dtnMatS_sub (levelShunt_nonneg _ N hg₁) (levelShunt_nonneg _ N hg₂) (terminals_nonempty B N hN)
    (terminal_mem_Tfull hN hx) (terminal_mem_Tfull hN hy)]
  unfold coreS
  rw [← sumL_mul_left, ← sumL_level_ind]
  refine sumL_congr fun v _ => ?_
  unfold levelShunt
  rw [← mul_neg, ← left_distrib, mul_assoc]

theorem prod_bounds {a c : QStar} (ha : 𝟘 ≤ a ∧ a ≤ 𝟙) (hc : 𝟘 ≤ c ∧ c ≤ 𝟙) :
    𝟘 ≤ a * c ∧ a * c ≤ 𝟙 := by
  refine ⟨mul_nonneg ha.1 hc.1, ?_⟩
  have h := mul_le_mul ha.1 ha.2 hc.1 hc.2
  rw [one_mul] at h
  exact h

/-- **Maximum-principle bound** on the interaction sum: `0 ≤ S ≤ b^N`. -/
theorem Kcore_S_bounds {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g₁ g₂ : QStar}
    (hg₁ : 𝟘 ≤ g₁) (hg₂ : 𝟘 ≤ g₂) (x y : Word (Child b)) :
    𝟘 ≤ coreS N g₁ g₂ B x y ∧ coreS N g₁ g₂ B x y ≤ natCast (Wired.powN b N) := by
  have hb : ∀ v, InL v (levelL b N) → 𝟘 ≤ harmS (Tfull b N) (levelShunt N g₂) B.memB (pt x) v *
      harmS (Tfull b N) (levelShunt N g₁) B.memB (pt y) v ∧
      harmS (Tfull b N) (levelShunt N g₂) B.memB (pt x) v *
      harmS (Tfull b N) (levelShunt N g₁) B.memB (pt y) v ≤ 𝟙 := fun v hv => by
    have hvV := level_mem_Tfull (b := b) N ((mem_levelL N v).mp hv)
    exact prod_bounds (harmS_pt_bounds (levelShunt_nonneg _ N hg₂) (terminals_nonempty B N hN) x hvV)
      (harmS_pt_bounds (levelShunt_nonneg _ N hg₁) (terminals_nonempty B N hN) y hvV)
  refine ⟨sumL_nonneg fun v hv => (hb v hv).1, ?_⟩
  rw [← level_count N]
  exact sumL_le fun v hv => (hb v hv).2

/-- **Monotone stability**: for shunts `0 ≤ g₂ ≤ g₁`,
`0 ≤ K_N(g₁)(x,y) − K_N(g₂)(x,y) ≤ b^N · (g₁ − g₂)`. -/
theorem Kcore_monotone {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g₁ g₂ : QStar}
    (hg₂ : 𝟘 ≤ g₂) (h12 : g₂ ≤ g₁) {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) :
    𝟘 ≤ Kcore N g₁ B x y + -Kcore N g₂ B x y ∧
      Kcore N g₁ B x y + -Kcore N g₂ B x y ≤ natCast (Wired.powN b N) * (g₁ + -g₂) := by
  have hg₁ := le_trans hg₂ h12
  rw [Kcore_sub hN hg₁ hg₂ hx hy]
  have hS := Kcore_S_bounds (B := B) hN hg₁ hg₂ x y
  have hd := sub_nonneg_of_le h12
  refine ⟨mul_nonneg hd hS.1, ?_⟩
  rw [mul_comm (natCast _)]
  exact mul_le_mul_of_nonneg_left hd hS.2

/-- **Stability estimate** of the finite-core grounded response under a change of the positive
shunt: `|K_N(g₁)(x,y) − K_N(g₂)(x,y)| ≤ b^N · |g₁ − g₂|` (`b^N` = number of level-`N` vertices). -/
theorem Kcore_stability {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g₁ g₂ : QStar}
    (hg₁ : 𝟘 ≤ g₁) (hg₂ : 𝟘 ≤ g₂) {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) :
    abs (Kcore N g₁ B x y + -Kcore N g₂ B x y) ≤ natCast (Wired.powN b N) * abs (g₁ + -g₂) := by
  rw [Kcore_sub hN hg₁ hg₂ hx hy, abs_mul]
  have hS := Kcore_S_bounds (B := B) hN hg₁ hg₂ x y
  rw [abs_of_zero_le hS.1, mul_comm (natCast _)]
  exact mul_le_mul_of_nonneg_left (abs_nonneg _) hS.2

/-! ## The finite-core candidate and the explicit modulus -/

/-- **The finite-core candidate** `K_N(b − 1)`: the core response with the positive fixed-point
shunt `b − 1` of the conductance recursion. -/
def KcoreInf (N : TreeN) (B : Terminals b) (x y : Word (Child b)) : QStar :=
  Kcore N (Wired.Ginf b) B x y

theorem Ginf_nonneg (hb : PathLT TreeN.one b) : 𝟘 ≤ Wired.Ginf b := le_of_lt (Ginf_pos hb)

/-- **Error at depth `N + k + 1`**: `|K(N+k+1,B)(x,y) − K_N(b−1)(x,y)| ≤ b^N (1/b)^k`. -/
theorem Kgr_error (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (k : TreeN) {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) :
    abs (Kgr (N + succ k) B x y + -KcoreInf N B x y) ≤
      natCast (Wired.powN b N) * Wired.pw (Wired.binv b) k := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  rw [Kgr_eq_Kcore hb0 hN k hx hy]
  unfold KcoreInf
  have hm := Kcore_monotone hN (Ginf_nonneg hb) (tail_conductance_ge hb k) hx hy
  rw [abs_of_zero_le hm.1]
  exact le_trans hm.2 (mul_le_mul_of_nonneg_left (natCast_nonneg _) (tail_conductance_tail hb k).2)

/-- **The explicit intrinsic modulus** `μ_{B,N}(m) = N + (N + m + 1)`. -/
def modulus (N m : TreeN) : TreeN := N + succ (N + m)

theorem powN_mul_pw_binv (hb : PathLT TreeN.zero b) (N j : TreeN) :
    natCast (Wired.powN b N) * Wired.pw (Wired.binv b) (N + j) = Wired.pw (Wired.binv b) j := by
  rw [Wired.natCast_powN, Wired.pw_add, ← mul_assoc, ← Wired.pw_mul, Wired.natCast_mul_binv hb,
    Wired.pw_one_base, one_mul]

/-- **Constructive entrywise convergence with an explicit modulus**: for `b ≥ 2`, every admissible
cutoff `N`, all terminals `x, y ∈ B`, every requested accuracy `2^{−m}` and every
`n ≥ modulus N m`: `|K(n,B)(x,y) − K_N(b−1)(x,y)| ≤ 2^{−m}`. -/
theorem Kgr_tail (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) (m n : TreeN)
    (hn : PathLE (modulus N m) n) : abs (Kgr n B x y + -KcoreInf N B x y) ≤ eps m := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  obtain ⟨j, hj⟩ := TreeN.exists_of_le hn
  have e : n = N + succ (N + (m + j)) := by
    rw [hj]
    unfold modulus
    rw [TreeN.add_assoc, TreeN.succ_add, TreeN.add_assoc]
  rw [e]
  refine le_trans (Kgr_error hb hN (N + (m + j)) hx hy) ?_
  rw [powN_mul_pw_binv hb0]
  exact le_trans (Wired.pw_antitone (Wired.binv_nonneg hb0) (Wired.binv_le_one hb0) (TreeN.le_add m j))
    (Wired.pw_binv_le_eps hb m)

/-! ## Cutoff independence -/

/-- **One level deeper cutoff gives the same core response** (fixed point `b − 1`). -/
theorem KcoreInf_succ (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (x y : Word (Child b)) : KcoreInf (succ N) B x y = KcoreInf N B x y := by
  unfold KcoreInf Kcore
  obtain ⟨z, hz⟩ := B.nonempty
  rw [shunt_step B.memB N (admissible_le hN) ⟨z, Terminals.memB_true hz⟩ (Ginf_nonneg hb) x y,
    tailMap_Ginf hb]

theorem KcoreInf_add (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N) :
    (j : TreeN) → ∀ x y : Word (Child b), KcoreInf (N + j) B x y = KcoreInf N B x y
  | [], x, y => by rw [show N + [] = N from TreeN.add_zero N]
  | c :: j, x, y => by
    cases c
    show KcoreInf (N + succ j) B x y = KcoreInf N B x y
    rw [TreeN.add_succ, KcoreInf_succ hb (admissible_mono hN (TreeN.le_add N j)),
      KcoreInf_add hb hN j x y]

/-- **Cutoff independence**: for any two admissible cutoffs `N, M` (both strictly deeper than every
terminal), `K_N(b−1)` and `K_M(b−1)` agree entrywise on identical global word addresses. -/
theorem KcoreInf_indep (hb : PathLT TreeN.one b) {B : Terminals b} {N M : TreeN}
    (hN : Admissible B N) (hM : Admissible B M) (x y : Word (Child b)) :
    KcoreInf N B x y = KcoreInf M B x y := by
  cases TreeN.le_or_lt N M with
  | inl h =>
    obtain ⟨j, hj⟩ := TreeN.exists_of_le h
    rw [hj, KcoreInf_add hb hN j x y]
  | inr h =>
    obtain ⟨j, hj⟩ := TreeN.exists_of_le (TreeN.le_of_lt h)
    rw [hj, KcoreInf_add hb hM j x y]

end Ground

end LocalStar
end
