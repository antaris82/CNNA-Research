module

public import LocalStar.Grounded
public import LocalStar.Shunt

@[expose] public section

/-!
# Task 04 — B5–B7. Tail shunts derived from the unit-edge network, and the finite-core formula

Fix a cutoff level `N`.  For `n > N`, the vertices of `T_n` below level `N` are eliminated
level by level, using only the actual Kirchhoff equations of `T_n`:

* `act_succ_eq_actS` — the current identity: if the currents through the `b` edges below each
  level-`M` vertex equal `σ · U(z)`, the Kirchhoff currents of `T_{M+1}` at the vertices of `T_M`
  are those of `T_M` with a diagonal shunt `σ` at level `M` (`levelShunt M σ`).
* `ground_to_shunt` (**base**, `n = M + 1`): the grounded level `M+1` acts on `T_M` as the shunt
  `b` at every level-`M` vertex; `shunt_step` (**one level**): a shunt `g` at level `M + 1` acts as
  the shunt `tailMap b g = b g / (1 + g)` at level `M`.  Both are proved by showing that the actual
  harmonic potential, restricted to the smaller tree, solves the shunted problem, then uniqueness.
* `tailMap_inv` — the **conductance recursion** of the measured wired resistances (Task 02,
  `wiredR_succ`): `tailMap b (1/R_{k+1}) = 1/R_{k+2}`; `tail_shunt_measured` — the shunt
  coefficient `1/R_k` is literally the measured grounded response of the singleton root of `T_k`
  (via the Task 02 unit-current experiment `wiredR_measured`).
* `ground_to_core` / **`Kgr_eq_Kcore`** — the **exact network equality**
  `K(n,B) = K_N(1/R_{n−N})` for all `n > N` (any predicate / any admissible terminal set);
  `Kgr_succ` — the obligatory index regression `n = N + 1` (`K(N+1,B) = K_N(b)`);
  `core_retained` / `branches_decoupled` — with all core vertices retained the reduction is
  `L_{T_N} + diag(1/R_{n−N} on level N)`: distinct level-`N` branches stay decoupled.
* `Kcore N g B` — the finite-core response (shunted DtN of `T_N` with terminals `B`);
  `Kcore_schur` / `Kcore_pivots_pos` — it is the iterated Schur complement of
  `L_{T_N} + diag(g on level N)` along any valid schedule, all pivots positive, for `g ≥ 0`.
* Recursions: `tailMap_zero`, `tailMap_Ginf` (both `0` and `b − 1` are fixed points of the
  conductance recursion), `resistance_fixed_unique` (the resistance recursion has the unique
  fixed point `1/(b−1)`), `tail_conductance_ge` (all measured positive-depth conductances are
  `≥ b − 1 > 0`, so they cannot converge to the fixed point `0`), `tail_conductance_tail`.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Ground

open FTree Shunt
open Wired (wiredR)

variable {b : TreeN}

/-! ## Level shunts -/

/-- The shunt `g` at every vertex of depth `N`, `0` elsewhere. -/
def levelShunt (N : TreeN) (g : QStar) (x : Word (Child b)) : QStar := ind (decide (depth x = N)) * g

theorem levelShunt_nonneg (T : FTree b) (N : TreeN) {g : QStar} (hg : 𝟘 ≤ g) :
    ShuntNonneg T (levelShunt N g) := fun _ _ => mul_nonneg (ind_nonneg _) hg

theorem levelShunt_at {N : TreeN} (g : QStar) {x : Word (Child b)} (h : depth x = N) :
    levelShunt N g x = g := by
  unfold levelShunt
  rw [decide_eq_true h, ind_true, one_mul]

theorem levelShunt_off {N : TreeN} (g : QStar) {x : Word (Child b)} (h : depth x ≠ N) :
    levelShunt N g x = 𝟘 := by
  unfold levelShunt
  rw [decide_eq_false h, ind_false, zero_mul]

/-- The conductance recursion map `g ↦ b g / (1 + g)`. -/
def tailMap (b : TreeN) (g : QStar) : QStar := natCast b * (g * inv (𝟙 + g))

theorem ne_succ_of_le {a M : TreeN} (h : PathLE a M) : a ≠ succ M := fun e => by
  rw [e] at h
  exact TreeN.not_lt_of_le h (TreeN.lt_succ_self M)

theorem le_succ_self (M : TreeN) : PathLE M (succ M) := TreeN.le_of_lt (TreeN.lt_succ_self M)

/-! ## The current identity -/

/-- **Current identity.**  If below every level-`M` vertex the `b` downward edge currents of `U`
add up to `σ · U(z)`, then at every vertex of `T_M` the Kirchhoff current of `T_{M+1}` equals the
shunted current of `T_M` with shunt `σ` at level `M`. -/
theorem act_succ_eq_actS {M : TreeN} {σ : QStar} {U : Word (Child b) → QStar}
    (hdown : ∀ z : Word (Child b), depth z = M → Wired.down U z = σ * U z)
    {x : Word (Child b)} (hx : PathLE (depth x) M) :
    actT (Tfull b (succ M)) U x = actS (Tfull b M) (levelShunt M σ) U x := by
  have hxV : InL x (Tfull b M).verts := (Tfull_mem M x).mpr hx
  unfold actS
  rw [shD_mem _ _ hxV]
  cases TreeN.eq_or_lt_of_le hx with
  | inl e => rw [actT_Tfull_succ_level U e, hdown x e, levelShunt_at σ e]
  | inr h => rw [actT_Tfull_succ_interior U h, levelShunt_off σ (TreeN.ne_of_lt h), zero_mul, add_zero]

/-! ## Base step: the grounded level as a shunt -/

theorem nonempty_Tfull {P : Word (Child b) → Bool} {M : TreeN}
    (hP : ∀ z, P z = true → PathLE (depth z) M) (hne : ∃ z, P z = true) : BNonempty (Tfull b M) P :=
  match hne with
  | ⟨z, hz⟩ => ⟨z, (Tfull_mem M z).mpr (hP z hz), hz⟩

/-- **Base reduction** (`n = M + 1`): eliminating the grounded level `M + 1` of the actual network
`T_{M+1}` leaves `T_M` with the shunt `b` (the `b` unit edges to the grounded level) at every
level-`M` vertex.  Entrywise for all addresses of depth `≤ M`. -/
theorem ground_to_shunt (P : Word (Child b) → Bool) (M : TreeN)
    (hP : ∀ z, P z = true → PathLE (depth z) M) (hne : ∃ z, P z = true)
    {x y : Word (Child b)} (hx : PathLE (depth x) M) (hy : PathLE (depth y) M) :
    dtnMat (Tfull b (succ M)) (gP P (succ M)) x y =
      dtnMatS (Tfull b M) (levelShunt M (natCast b)) P x y := by
  have hB1 : BNonempty (Tfull b (succ M)) (gP P (succ M)) :=
    match hne with
    | ⟨z, hz⟩ => ⟨z, Tfull_nested (le_succ_self M) ((Tfull_mem M z).mpr (hP z hz)), gP_of_P hz⟩
  have hB0 := nonempty_Tfull hP hne
  have hs := levelShunt_nonneg (Tfull b M) M (natCast_nonneg (K := QStar) b)
  have hU := harm_spec (Tfull b (succ M)) hB1 (pt y)
  have hlev : ∀ z : Word (Child b), depth z = succ M →
      harm (Tfull b (succ M)) (gP P (succ M)) (pt y) z = 𝟘 := fun z hz => by
    rw [hU.1 z (level_mem_Tfull _ hz) (gP_of_level P hz)]
    exact pt_ne (fun e => ne_succ_of_le hy (e ▸ hz))
  have hdown : ∀ z : Word (Child b), depth z = M →
      Wired.down (harm (Tfull b (succ M)) (gP P (succ M)) (pt y)) z =
        natCast b * harm (Tfull b (succ M)) (gP P (succ M)) (pt y) z := fun z hz => by
    unfold Wired.down
    rw [sumC_congr (g := fun _ => harm (Tfull b (succ M)) (gP P (succ M)) (pt y) z) (fun c => by
      show _ + -harm (Tfull b (succ M)) (gP P (succ M)) (pt y) (c :: z) = _
      rw [hlev (c :: z) (by rw [depth_cons, hz]), neg_zero, add_zero]), sumC_const]
  have hS : IsHarmS (Tfull b M) (levelShunt M (natCast b)) P (pt y)
      (harm (Tfull b (succ M)) (gP P (succ M)) (pt y)) := by
    refine ⟨fun z hz hb => hU.1 z (Tfull_nested (le_succ_self M) hz) (gP_of_P hb),
      fun z hz hb => ?_⟩
    have hzM := (Tfull_mem M z).mp hz
    rw [← act_succ_eq_actS hdown hzM]
    exact hU.2 z (Tfull_nested (le_succ_self M) hz) (gP_false hb (ne_succ_of_le hzM))
  unfold dtnMatS
  rw [dtnS_eq_of_harm hs hB0 hS x, ← act_succ_eq_actS hdown hx]
  rfl

/-! ## One level: a shunt at level `M + 1` as a shunt at level `M` -/

theorem one_sub_inv (g : QStar) (hg : 𝟘 ≤ g) : 𝟙 + -inv (𝟙 + g) = g * inv (𝟙 + g) := by
  have h1 : 𝟙 + g ≠ 𝟘 := ne_zero_of_pos (Wired.one_add_pos hg)
  have e : (𝟙 + g) * inv (𝟙 + g) = 𝟙 := mul_inv_self h1
  rw [right_distrib, one_mul, add_comm] at e
  have h2 : g * inv (𝟙 + g) + inv (𝟙 + g) + -inv (𝟙 + g) = 𝟙 + -inv (𝟙 + g) :=
    congrArg (fun t => t + -inv (𝟙 + g)) e
  rw [add_sub_cancel_right] at h2
  exact h2.symm

/-- **One-level reduction**: eliminating the level-`(M+1)` vertices of `T_{M+1}`, each carrying a
shunt `g ≥ 0`, leaves `T_M` with the shunt `b g / (1 + g)` at every level-`M` vertex.  Entrywise
on the whole ambient carrier. -/
theorem shunt_step (P : Word (Child b) → Bool) (M : TreeN)
    (hP : ∀ z, P z = true → PathLE (depth z) M) (hne : ∃ z, P z = true) {g : QStar} (hg : 𝟘 ≤ g)
    (x y : Word (Child b)) :
    dtnMatS (Tfull b (succ M)) (levelShunt (succ M) g) P x y =
      dtnMatS (Tfull b M) (levelShunt M (tailMap b g)) P x y := by
  have hP1 : ∀ z, P z = true → PathLE (depth z) (succ M) := fun z hz =>
    TreeN.le_trans (hP z hz) (le_succ_self M)
  have hB1 := nonempty_Tfull (M := succ M) hP1 hne
  have hB0 := nonempty_Tfull hP hne
  have hs1 := levelShunt_nonneg (Tfull b (succ M)) (succ M) hg
  have h1g : 𝟙 + g ≠ 𝟘 := ne_zero_of_pos (Wired.one_add_pos hg)
  have htg : 𝟘 ≤ tailMap b g :=
    mul_nonneg (natCast_nonneg b) (mul_nonneg hg (le_of_lt (inv_pos (Wired.one_add_pos hg))))
  have hs0 := levelShunt_nonneg (Tfull b M) M htg
  let U := harmS (Tfull b (succ M)) (levelShunt (succ M) g) P (pt y)
  have hU : IsHarmS (Tfull b (succ M)) (levelShunt (succ M) g) P (pt y) U := harmS_spec hs1 hB1 (pt y)
  have hPfalse : ∀ z : Word (Child b), ¬ PathLE (depth z) M → P z = false := fun z hz => by
    cases e : P z with
    | false => rfl
    | true => exact absurd (hP z e) hz
  have hchild : ∀ (z : Word (Child b)) (c : Child b), depth z = M →
      U (c :: z) = U z * inv (𝟙 + g) := fun z c hz => by
    have hw : depth (c :: z) = succ M := by rw [depth_cons, hz]
    have h0 := hU.2 (c :: z) (level_mem_Tfull _ hw) (hPfalse _ (fun h => ne_succ_of_le h hw))
    unfold actS at h0
    rw [actT_Tfull_level U hw, shD_mem _ _ (level_mem_Tfull _ hw), levelShunt_at g hw] at h0
    have h2 : U (c :: z) * (𝟙 + g) = U z := by
      have h3 : U (c :: z) + -U z + g * U (c :: z) = 𝟘 := h0
      rw [add_right_comm] at h3
      rw [left_distrib, mul_one, mul_comm (U (c :: z)) g]
      exact eq_of_add_neg_eq_zero h3
    rw [← h2, mul_assoc, mul_inv_self h1g, mul_one]
  have hdown : ∀ z : Word (Child b), depth z = M → Wired.down U z = tailMap b g * U z := fun z hz => by
    unfold Wired.down
    rw [sumC_congr (g := fun _ => U z * (g * inv (𝟙 + g))) (fun c => by
      rw [hchild z c hz, ← one_sub_inv g hg, CRing.mul_sub, mul_one]), sumC_const]
    unfold tailMap
    rw [mul_assoc (natCast b) (g * inv (𝟙 + g)) (U z), mul_comm (U z) (g * inv (𝟙 + g))]
  have hact : ∀ z : Word (Child b), PathLE (depth z) M →
      actS (Tfull b (succ M)) (levelShunt (succ M) g) U z = actT (Tfull b (succ M)) U z := fun z hz => by
    unfold actS
    rw [shD_mem _ _ (Tfull_nested (le_succ_self M) ((Tfull_mem M z).mpr hz)),
      levelShunt_off g (ne_succ_of_le hz), zero_mul, add_zero]
  have hS : IsHarmS (Tfull b M) (levelShunt M (tailMap b g)) P (pt y) U := by
    refine ⟨fun z hz hb => hU.1 z (Tfull_nested (le_succ_self M) hz) hb, fun z hz hb => ?_⟩
    have hzM := (Tfull_mem M z).mp hz
    rw [← act_succ_eq_actS hdown hzM, ← hact z hzM]
    exact hU.2 z (Tfull_nested (le_succ_self M) hz) hb
  cases TreeN.le_or_lt (depth x) M with
  | inl hx =>
    unfold dtnMatS
    rw [dtnS_eq_of_harm hs0 hB0 hS x, ← act_succ_eq_actS hdown hx, ← hact x hx]
    rfl
  | inr hx =>
    have hxM : ¬ PathLE (depth x) M := fun h => TreeN.not_lt_of_le h hx
    rw [dtnMatS_row_zero hs1 hB1 (fun _ => hPfalse x hxM),
      dtnMatS_row_zero hs0 hB0 (fun h => absurd ((Tfull_mem M x).mp h) hxM)]

/-! ## The conductance recursion of the measured wired resistances -/

theorem inv_wiredR_one (hb : PathLT TreeN.zero b) : inv (wiredR b (succ TreeN.zero)) = natCast b := by
  rw [Wired.wiredR_succ hb TreeN.zero, Wired.wiredR_zero, add_zero, one_mul]
  exact inv_inv' (natCast_ne_zero_of_pos hb)

/-- **Conductance recursion** of the measured finite-depth wired conductances `g_k = 1/R_k`
(from the Task 02 recursion `R_{k+1} = (1 + R_k)/b`, itself derived from the measured experiment):
`g_{k+2} = b g_{k+1} / (1 + g_{k+1})`. -/
theorem tailMap_inv (hb : PathLT TreeN.zero b) (k : TreeN) :
    tailMap b (inv (wiredR b (succ k))) = inv (wiredR b (succ (succ k))) := by
  have hR := Wired.wiredR_pos hb (TreeN.zero_lt_succ k)
  have hR0 := ne_zero_of_pos hR
  have h1 : 𝟙 + inv (wiredR b (succ k)) ≠ 𝟘 := ne_zero_of_pos (Wired.one_add_pos (le_of_lt (inv_pos hR)))
  have h2 : 𝟙 + wiredR b (succ k) ≠ 𝟘 := ne_zero_of_pos (Wired.one_add_pos (le_of_lt hR))
  have hbn := natCast_ne_zero_of_pos (K := QStar) hb
  unfold tailMap
  rw [← inv_mul_distrib hR0 h1, left_distrib, mul_one, mul_inv_self hR0, Wired.wiredR_succ hb (succ k)]
  unfold Wired.binv
  rw [inv_mul_distrib h2 (inv_ne_zero hbn), inv_inv' hbn, add_comm, mul_comm]

/-- `0` is a fixed point of the conductance recursion. -/
theorem tailMap_zero (b : TreeN) : tailMap b 𝟘 = 𝟘 := by
  unfold tailMap
  rw [zero_mul, mul_zero]

/-- `b − 1` is a fixed point of the conductance recursion (`b ≥ 2`). -/
theorem tailMap_Ginf (hb : PathLT TreeN.one b) : tailMap b (Wired.Ginf b) = Wired.Ginf b := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  have hbn := natCast_ne_zero_of_pos (K := QStar) hb0
  unfold tailMap Wired.Ginf Wired.bm1
  rw [add_comm (𝟙 : QStar), add_assoc, neg_add_cancel, add_zero, mul_left_comm, mul_inv_self hbn,
    mul_one]

/-- The resistance recursion `r ↦ (1 + r)/b` has the **unique** fixed point `1/(b − 1)` (`b ≥ 2`). -/
theorem resistance_fixed_unique (hb : PathLT TreeN.one b) {r : QStar}
    (h : r = (𝟙 + r) * Wired.binv b) : r = Wired.Rinf b := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  have h2 : r * natCast b = 𝟙 + r := by
    rw [h, mul_assoc, Wired.binv_mul_natCast hb0, mul_one, ← h]
  have h3 : r * Wired.bm1 b = 𝟙 := by
    unfold Wired.bm1
    rw [left_distrib, h2, mul_neg, mul_one, add_sub_cancel_right]
  unfold Wired.Rinf
  rw [mul_comm] at h3
  exact (eq_inv_mul_of_mul_eq (Wired.bm1_ne_zero hb) h3).trans (mul_one _)

/-- `1/(b − 1)` is a fixed point of the resistance recursion. -/
theorem resistance_fixed (hb : PathLT TreeN.one b) :
    Wired.Rinf b = (𝟙 + Wired.Rinf b) * Wired.binv b := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  have hbn := natCast_ne_zero_of_pos (K := QStar) hb0
  have e : 𝟙 + Wired.Rinf b = natCast b * Wired.Rinf b := by
    have h1 := Wired.bm1_mul_Rinf hb
    unfold Wired.bm1 at h1
    rw [right_distrib, neg_mul, one_mul] at h1
    rw [← h1, add_assoc, neg_add_cancel, add_zero]
  rw [e, mul_comm, ← mul_assoc]
  unfold Wired.binv
  rw [inv_mul_self hbn, one_mul]

/-- **The measured positive-depth tail conductances never drop below `b − 1 > 0`**, so they do not
converge to the fixed point `0`. -/
theorem tail_conductance_ge (hb : PathLT TreeN.one b) (k : TreeN) :
    Wired.Ginf b ≤ inv (wiredR b (succ k)) := by
  have h := (Wired.wiredG_tail_bounds hb k).1
  have h2 := add_le_add_right (Wired.Ginf b) (le_of_sub_nonneg (y := Wired.wiredG b k + -Wired.Ginf b)
    (x := 𝟘) (by rw [add_neg_cancel_zero]; exact h))
  rw [zero_add, add_sub_cancel_right'] at h2
  exact h2
where
  add_neg_cancel_zero : Wired.wiredG b k + -Wired.Ginf b + -𝟘 = Wired.wiredG b k + -Wired.Ginf b := by
    rw [neg_zero, add_zero]
  add_sub_cancel_right' : Wired.wiredG b k + -Wired.Ginf b + Wired.Ginf b = Wired.wiredG b k := by
    rw [add_assoc, neg_add_cancel, add_zero]

/-- **Explicit convergence of the tail conductances** to `b − 1` (Task 02 bound):
`0 ≤ 1/R_{k+1} − (b − 1) ≤ (1/b)^k`. -/
theorem tail_conductance_tail (hb : PathLT TreeN.one b) (k : TreeN) :
    𝟘 ≤ inv (wiredR b (succ k)) + -Wired.Ginf b ∧
      inv (wiredR b (succ k)) + -Wired.Ginf b ≤ Wired.pw (Wired.binv b) k :=
  Wired.wiredG_tail_bounds hb k

theorem Ginf_pos (hb : PathLT TreeN.one b) : 𝟘 < Wired.Ginf b := Wired.bm1_pos hb

/-! ## The exact network equality `K(n,B) = K_N(1/R_{n−N})` -/

theorem add_succ_succ (N k : TreeN) : N + succ (succ k) = succ N + succ k := by
  rw [TreeN.add_succ, TreeN.add_succ, TreeN.succ_add, TreeN.add_succ]

/-- **Full-depth elimination below level `N`** (any terminal predicate `P` above level `N`):
for every `k`, the actual grounded network `T_{N+k+1}` reduces exactly to `T_N` with the shunt
`1/R_{k+1}` at every level-`N` vertex. -/
theorem ground_to_core (hb : PathLT TreeN.zero b) (P : Word (Child b) → Bool) (hne : ∃ z, P z = true) :
    ∀ (k N : TreeN), (∀ z, P z = true → PathLE (depth z) N) → ∀ x y : Word (Child b),
    PathLE (depth x) N → PathLE (depth y) N →
    dtnMat (Tfull b (N + succ k)) (gP P (N + succ k)) x y =
      dtnMatS (Tfull b N) (levelShunt N (inv (wiredR b (succ k)))) P x y
  | [], N, hP, x, y, hx, hy => by
    show dtnMat (Tfull b (N + succ TreeN.zero)) (gP P (N + succ TreeN.zero)) x y =
      dtnMatS (Tfull b N) (levelShunt N (inv (wiredR b (succ TreeN.zero)))) P x y
    rw [TreeN.add_succ, TreeN.add_zero, ground_to_shunt P N hP hne hx hy, inv_wiredR_one hb]
  | c :: k, N, hP, x, y, hx, hy => by
    cases c
    show dtnMat (Tfull b (N + succ (succ k))) (gP P (N + succ (succ k))) x y =
      dtnMatS (Tfull b N) (levelShunt N (inv (wiredR b (succ (succ k))))) P x y
    have hP' : ∀ z, P z = true → PathLE (depth z) (succ N) := fun z hz =>
      TreeN.le_trans (hP z hz) (le_succ_self N)
    rw [add_succ_succ, ground_to_core hb P hne k (succ N) hP' x y
      (TreeN.le_trans hx (le_succ_self N)) (TreeN.le_trans hy (le_succ_self N)),
      shunt_step P N hP hne (le_of_lt (inv_pos (Wired.wiredR_pos hb (TreeN.zero_lt_succ k)))) x y,
      tailMap_inv hb k]

/-- **The finite-core response** `K_N(g)`: the shunted DtN response of the core `T_N` with the
shunt `g` at every level-`N` vertex and terminals `B`. -/
def Kcore (N : TreeN) (g : QStar) (B : Terminals b) (x y : Word (Child b)) : QStar :=
  dtnMatS (Tfull b N) (levelShunt N g) B.memB x y

theorem admissible_le {B : Terminals b} {N : TreeN} (hN : Admissible B N) :
    ∀ z, B.memB z = true → PathLE (depth z) N :=
  fun z hz => TreeN.le_of_lt (hN z (Terminals.mem_of_memB hz))

/-- **Exact network equality** `K(N+k+1, B) = K_N(1/R_{k+1})`, entrywise on the identical
terminal addresses. -/
theorem Kgr_eq_Kcore (hb : PathLT TreeN.zero b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (k : TreeN) {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) :
    Kgr (N + succ k) B x y = Kcore N (inv (wiredR b (succ k))) B x y :=
  match B.nonempty with
  | ⟨z, hz⟩ => ground_to_core hb B.memB ⟨z, Terminals.memB_true hz⟩ k N (admissible_le hN) x y
      (TreeN.le_of_lt (hN x hx)) (TreeN.le_of_lt (hN y hy))

/-- **Exact network equality, indexed by the depth `n > N`**: `K(n,B) = K_N(1/R_{n−N})`. -/
theorem Kgr_eq_Kcore' (hb : PathLT TreeN.zero b) {B : Terminals b} {N n : TreeN}
    (hN : Admissible B N) (hn : PathLT N n) {x y : Word (Child b)} (hx : InL x B.list)
    (hy : InL y B.list) :
    Kgr n B x y = Kcore N (inv (wiredR b (TreeN.diff N n))) B x y := by
  obtain ⟨k, hk⟩ := TreeN.exists_of_lt hn
  rw [hk, TreeN.diff_add]
  exact Kgr_eq_Kcore hb hN k hx hy

/-- **Index regression `n = N + 1`**: `K(N+1, B) = K_N(b)` (the shunt `b = 1/R_1`). -/
theorem Kgr_succ (hb : PathLT TreeN.zero b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) :
    Kgr (succ N) B x y = Kcore N (natCast b) B x y := by
  have e : N + succ TreeN.zero = succ N := by rw [TreeN.add_succ, TreeN.add_zero]
  rw [← inv_wiredR_one hb, ← Kgr_eq_Kcore hb hN TreeN.zero hx hy, e]

/-- The core predicate: all vertices of depth `≤ N`. -/
def coreP (N : TreeN) (x : Word (Child b)) : Bool := decide (PathLE (depth x) N)

/-- **Decoupled diagonal tail shunts**: retaining every core vertex (depth `≤ N`) and eliminating
exactly the vertices strictly between level `N` and the grounded level `n = N + k + 1`, the
reduced operator is `L_{T_N} + diag(1/R_{k+1})` on level `N`. -/
theorem core_retained (hb : PathLT TreeN.zero b) (N k : TreeN) {x y : Word (Child b)}
    (hx : PathLE (depth x) N) (hy : PathLE (depth y) N) :
    dtnMat (Tfull b (N + succ k)) (gP (coreP N) (N + succ k)) x y =
      lapT (Tfull b N) x y + pt x y * levelShunt N (inv (wiredR b (succ k))) x := by
  have hP : ∀ z, coreP (b := b) N z = true → PathLE (depth z) N := fun z hz => of_decide_eq_true hz
  rw [ground_to_core hb (coreP N) ⟨[], decide_eq_true (TreeN.zero_le N)⟩ k N hP x y hx hy,
    dtnMatS_full (B := coreP N) (levelShunt_nonneg _ N (le_of_lt (inv_pos (Wired.wiredR_pos hb
      (TreeN.zero_lt_succ k))))) (fun z hz => decide_eq_true ((Tfull_mem N z).mp hz))]
  unfold lapS
  rw [shD_mem _ _ ((Tfull_mem N x).mpr hx)]

/-- Distinct level-`N` vertices are not adjacent in `T_N`. -/
theorem lapT_level_off (N : TreeN) {v w : Word (Child b)} (hv : depth v = N) (hw : depth w = N)
    (hvw : v ≠ w) : lapT (Tfull b N) v w = 𝟘 := by
  rw [lapT_eq]
  refine sumL_eq_zero fun e he => ?_
  have hpar : PathLT (depth e.parent) N := (Tfull_edge_iff N e).mp he
  have hvp : v ≠ e.parent := fun h => by rw [← h, hv] at hpar; exact TreeN.lt_irrefl N hpar
  have hwp : w ≠ e.parent := fun h => by rw [← h, hw] at hpar; exact TreeN.lt_irrefl N hpar
  match decEq v e.child with
  | isTrue hvc =>
    rw [inc_out (x := w) (fun h => hvw (hvc.trans h.symm)) hwp, mul_zero]
  | isFalse hvc => rw [inc_out hvc hvp, zero_mul]

/-- **Distinct level-`N` branches remain decoupled** after grounding: the core-retained reduced
operator has no entry between two distinct level-`N` vertices. -/
theorem branches_decoupled (hb : PathLT TreeN.zero b) (N k : TreeN) {v w : Word (Child b)}
    (hv : depth v = N) (hw : depth w = N) (hvw : v ≠ w) :
    dtnMat (Tfull b (N + succ k)) (gP (coreP N) (N + succ k)) v w = 𝟘 := by
  rw [core_retained hb N k (by rw [hv]; exact TreeN.le_refl N) (by rw [hw]; exact TreeN.le_refl N),
    lapT_level_off N hv hw hvw, pt_ne (fun e => hvw e.symm), zero_mul, add_zero]

/-- **Exactly one diagonal shunt per level-`N` vertex**: its core-retained diagonal entry is the
core Kirchhoff diagonal plus `1/R_{k+1}`. -/
theorem branch_shunt_diag (hb : PathLT TreeN.zero b) (N k : TreeN) {v : Word (Child b)}
    (hv : depth v = N) :
    dtnMat (Tfull b (N + succ k)) (gP (coreP N) (N + succ k)) v v =
      lapT (Tfull b N) v v + inv (wiredR b (succ k)) := by
  rw [core_retained hb N k (by rw [hv]; exact TreeN.le_refl N) (by rw [hv]; exact TreeN.le_refl N),
    pt_self, one_mul, levelShunt_at _ hv]

/-! ## Schur form of the finite-core response -/

/-- **`K_N(g)` is a Schur reduction** of `L_{T_N} + diag(g on level N)` along any valid schedule of
the core vertices outside `B` (for every shunt `g ≥ 0`). -/
theorem Kcore_schur {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g : QStar} (hg : 𝟘 ≤ g)
    {l : List (Word (Child b))} (hl : ValidSchedule (Tfull b N) B.memB l) (x y : Word (Child b)) :
    schurSeq (lapS (Tfull b N) (levelShunt N g)) l x y = Kcore N g B x y :=
  schurS_eq_dtnS (levelShunt_nonneg _ N hg) (terminals_nonempty B N hN) hl x y

/-- **All pivots of the finite-core Schur reduction are positive** (`g ≥ 0`). -/
theorem Kcore_pivots_pos {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g : QStar}
    (hg : 𝟘 ≤ g) {p q : List (Word (Child b))} {v : Word (Child b)}
    (hl : ValidSchedule (Tfull b N) B.memB (appL p (v :: q))) :
    𝟘 < schurSeq (lapS (Tfull b N) (levelShunt N g)) p v v :=
  schurS_pivots_pos (levelShunt_nonneg _ N hg) (terminals_nonempty B N hN) hl

theorem Kcore_symm {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g : QStar} (hg : 𝟘 ≤ g)
    (x y : Word (Child b)) : Kcore N g B x y = Kcore N g B y x :=
  dtnMatS_symm (levelShunt_nonneg _ N hg) (terminals_nonempty B N hN) x y

/-! ## The tail shunt is a measured grounded response -/

/-- The singleton terminal set `{root}`. -/
def rootTerm (b : TreeN) : Terminals b := ⟨[[]], ⟨fun h => h, trivial⟩, ⟨[], Or.inl rfl⟩⟩

theorem rootTerm_admissible {n : TreeN} (hn : PathLT TreeN.zero n) : Admissible (rootTerm b) n :=
  fun x hx => by
    cases hx with
    | inl e => rw [e]; exact hn
    | inr h => exact h.elim

/-- **The grounded singleton-root response of `T_n` is the inverse measured wired resistance**
(`n ≥ 1`): `K(n, {root})(root, root) = 1/R_n`, via the Task 02 unit-current experiment. -/
theorem tail_shunt_measured (hb : PathLT TreeN.zero b) {n : TreeN} (hn : PathLT TreeN.zero n) :
    Kgr n (rootTerm b) [] [] = inv (wiredR b n) := by
  have hN := rootTerm_admissible (b := b) hn
  have hB := gP_nonempty (rootTerm b) n hN
  obtain ⟨V, hVeq⟩ : ∃ V, V = harm (Tfull b n) (gP (rootTerm b).memB n) (pt []) := ⟨_, rfl⟩
  have hV := harm_spec (Tfull b n) hB (pt [])
  rw [← hVeq] at hV
  have hroot : (rootTerm b).memB [] = true := rfl
  have hr : InL [] (Tfull b n).verts := (Tfull_mem n []).mpr (TreeN.zero_le n)
  let g := deepWord (Child.first hb) n
  have hgd : depth g = n := depth_deepWord _ n
  have hg0 : g ≠ [] := fun e => by
    rw [e] at hgd
    exact TreeN.ne_zero_of_pos hn hgd.symm
  have hKdef : Kgr n (rootTerm b) [] [] = actT (Tfull b n) V [] := by rw [hVeq]; rfl
  have hK : 𝟘 < Kgr n (rootTerm b) [] [] := by
    rw [hKdef]
    exact pivot_pos (Tfull b n) hr (gP_of_P hroot) (level_mem_Tfull n hgd) (gP_of_level _ hgd) hg0 hV
  have hK0 := ne_zero_of_pos hK
  have hexp : Wired.IsExperiment n 𝟙 (fun z => inv (Kgr n (rootTerm b) [] []) * V z) := by
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · show inv (Kgr n (rootTerm b) [] []) * V z = 𝟘
      rw [hV.1 z (level_mem_Tfull n hz) (gP_of_level _ hz), pt_ne (fun e => by
        rw [e] at hz; exact TreeN.ne_zero_of_pos hn hz.symm), mul_zero]
    · rw [← actT_Tfull_interior _ hz, actT_smul]
      cases z with
      | nil =>
        show inv (Kgr n (rootTerm b) [] []) * actT (Tfull b n) V [] = 𝟙 * 𝟙
        rw [← hKdef, inv_mul_self hK0, one_mul]
      | cons c p =>
        have hz' : InL (c :: p) (Tfull b n).verts := (Tfull_mem n _).mpr (TreeN.le_of_lt hz)
        have hgf : gP (rootTerm b).memB n (c :: p) = false := by
          refine gP_false ?_ (TreeN.ne_of_lt hz)
          show LocalStar.memB (c :: p) [[]] = false
          exact memB_false (fun h => by
            cases h with
            | inl e => exact nomatch e
            | inr h => exact h.elim)
        show inv (Kgr n (rootTerm b) [] []) * actT (Tfull b n) V (c :: p) = 𝟙 * 𝟘
        rw [hV.2 _ hz' hgf, mul_zero, mul_zero]
  have hm := Wired.wiredR_measured hb hexp
  have hV0 : V [] = 𝟙 := by rw [hV.1 [] hr (gP_of_P hroot), pt_self]
  have hm' : inv (Kgr n (rootTerm b) [] []) * V Word.root = wiredR b n := hm
  rw [show V Word.root = 𝟙 from hV0, mul_one] at hm'
  rw [← hm', inv_inv' hK0]

end Ground

end LocalStar
end
