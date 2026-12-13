module

public import LocalStar.FreeTrace
public import LocalStar.GroundedLimit
public import LocalStar.HistoryBoundary
public import LocalStar.HistorySecondOrder

@[expose] public section

/-!
# Task 12 — Parts III and VI. Exhaustion-independent static responses versus historical data

**Static data** (free finite-terminal response `Λ(T,B) = dtnMat T B.memB`):
* `IHist.eventually_terminals`, `IHist.eventually_root_anchored` — every finite terminal set, and
  the root, eventually lie in the stages of every exhaustive history (late stages are
  root-anchored: their anchor is `[]`).
* **`free_stabilization`** (D3) — for every exhaustive history `H` and every nonempty finite
  terminal set `B` there is `N` (explicitly: any stage containing `B`, `free_stabilization_at`)
  with `Λ(H.stage n, B) = freeResp B = Λ(Hull_root(B), B)` for all `n ≥ N`: exact equality in
  `QStar`.
* **`two_history_independence`** (D4) — for any two exhaustive histories, eventual agreement.
* `free_singleton_zero`, `free_vs_grounded_root` — the free stabilized response is a different
  object from the grounded limit `Klim`: for `B = {root}` it is `0`, while `Klim` is `b − 1 > 0`
  (`b ≥ 2`).

**Historical data** (`Σ_C`, `Ω`):
* `two_child_static_vs_historical` — same final static response, opposite nonzero `Ω`.
* **`static_vs_historical_exhaustive`** (C1–C3) — the level and perturbed exhaustive histories
  have eventually identical free responses on every finite nonempty terminal set, yet their
  stabilized local root observables differ (`b ≥ 2`, two distinct children).  The difference is a
  statement about a fixed finite local carrier; no operator on the infinite boundary is claimed.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE)

namespace LocalStar

open FTree Ground

variable {b : TreeN}

/-! ## Exhaustive histories eventually contain any finite terminal set -/

/-- Every finite terminal set eventually lies in all later stages. -/
theorem IHist.eventually_terminals (H : IHist b) (B : Terminals b) :
    ∃ N, ∀ n, PathLE N n → ∀ x, InL x B.list → InL x (H.stage n).verts :=
  match H.eventually_list B.list with
  | ⟨N, hN⟩ => ⟨N, fun _ hn x hx => H.mono_le hn x (hN x hx)⟩

/-- **Late stages are root-anchored**: from some stage on, the root is a vertex and is the
anchor. -/
theorem IHist.eventually_root_anchored (H : IHist b) :
    ∃ N, ∀ n, PathLE N n → InL [] (H.stage n).verts ∧ (H.stage n).anchor = [] :=
  match H.exhaust [] with
  | ⟨N, hN⟩ => ⟨N, fun _ hn => ⟨H.mono_le hn [] hN, anchor_eq_nil (H.mono_le hn [] hN)⟩⟩

/-! ## D3. Eventual exact stabilization -/

/-- **Explicit-witness stabilization**: once a stage `N` contains `B`, every later stage has the
free response of the canonical hull. -/
theorem free_stabilization_at (H : IHist b) (B : Terminals b) {N : TreeN}
    (hN : ∀ x, InL x B.list → InL x (H.stage N).verts) :
    ∀ n, PathLE N n → ∀ x y, FTree.dtnMat (H.stage n) B.memB x y = freeResp B x y :=
  fun _ hn x y => dtnMat_eq_freeResp B (fun z hz => H.mono_le hn z (hN z hz)) x y

/-- **D3. Eventual exact stabilization** of the free finite-terminal response along every
exhaustive history. -/
theorem free_stabilization (H : IHist b) (B : Terminals b) :
    ∃ N, ∀ n, PathLE N n → ∀ x y, FTree.dtnMat (H.stage n) B.memB x y = freeResp B x y :=
  match H.eventually_list B.list with
  | ⟨N, hN⟩ => ⟨N, free_stabilization_at H B hN⟩

/-- **D4. Two-history independence.** -/
theorem two_history_independence (H₁ H₂ : IHist b) (B : Terminals b) :
    ∃ N₁ N₂, ∀ n m, PathLE N₁ n → PathLE N₂ m → ∀ x y,
      FTree.dtnMat (H₁.stage n) B.memB x y = FTree.dtnMat (H₂.stage m) B.memB x y :=
  match free_stabilization H₁ B, free_stabilization H₂ B with
  | ⟨N₁, h₁⟩, ⟨N₂, h₂⟩ =>
    ⟨N₁, N₂, fun n m hn hm x y => (h₁ n hn x y).trans (h₂ m hm x y).symm⟩

/-- The level history's free response `Kfree n B` stabilizes to `freeResp B`. -/
theorem Kfree_stabilizes (B : Terminals b) :
    ∃ N, ∀ n, PathLE N n → ∀ x y, Kfree n B x y = freeResp B x y :=
  free_stabilization (levelHist b) B

/-! ## Free versus grounded -/

/-- The free response of a singleton terminal set is zero. -/
theorem free_singleton_zero (B : Terminals b) {p : Word (Child b)} (hp : B.list = [p])
    (x y : Word (Child b)) : freeResp B x y = 𝟘 := by
  have hpl : InL p B.list := by rw [hp]; exact Or.inl rfl
  refine dtnMat_singleton (hull B) (hull_contains B hpl) (Terminals.memB_true hpl) (fun z _ hz => ?_) x y
  have hz' := terminal_mem_list hz
  rw [hp] at hz'
  cases hz' with
  | inl e => exact e
  | inr h => exact h.elim

/-- **Free and grounded responses are different objects** (`b ≥ 2`): for `B = {root}` the
exhaustion-independent free response is `0`, whereas the grounded limit `Klim` is the positive
value `b − 1`. -/
theorem free_vs_grounded_root (hb : TreeN.PathLT TreeN.one b) :
    freeResp (rootTerm b) [] [] = 𝟘 ∧ Klim (rootTerm b) [] [] = Wired.Ginf b ∧
      𝟘 < Klim (rootTerm b) [] [] ∧ freeResp (rootTerm b) [] [] ≠ Klim (rootTerm b) [] [] := by
  have h0 := free_singleton_zero (rootTerm b) (p := []) rfl [] []
  obtain ⟨_, h2, h3⟩ := free_ne_grounded hb
  exact ⟨h0, h2, h3, fun e => by rw [h0] at e; rw [← e] at h3; exact TOField.lt_irrefl _ h3⟩

/-! ## Static versus historical data -/

/-- **Local static versus historical data** (`i ≠ j`): the two-child histories have the same final
response but opposite, nonzero second-order observables `Ω`. -/
theorem two_child_static_vs_historical (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    ResponseEq (twoHist v i j) (twoHist v j i) ∧
      (∀ u w, omegaH (incs respR (pairSel i j) [single i, emptySel]) u w =
        -omegaH (incs respR (pairSel j i) [single j, emptySel]) u w) ∧
      ¬ (∀ u w, omegaH (incs respR (pairSel i j) [single i, emptySel]) u w =
        omegaH (incs respR (pairSel j i) [single j, emptySel]) u w) := by
  refine ⟨two_child_response v i j, two_child_omega_opposite hij, fun h => ?_⟩
  have e := two_child_omega_opposite hij (LV.leaf j) (LV.leaf i)
  rw [← h, two_child_omega_entry hij] at e
  exact one_ne_zero' (eq_zero_of_eq_neg e)

/-- **Combined classification for exhaustive histories** (`b ≥ 2`, i.e. two distinct children
`c ≠ d` at the root).  The level history and the perturbed history `pertHist c`:
* are exhaustive and cofinally equivalent;
* have eventually identical free DtN responses on **every** fixed nonempty finite terminal set
  (static data, D4);
* have different stabilized root historical observables at every stage `n + 2` (historical data,
  existing `stabilized_observable_history_dependent`).
The historical difference lives on the fixed finite local carrier at the root. -/
theorem static_vs_historical_exhaustive {c d : Child b} (hcd : d ≠ c) :
    CofinalEq (levelHist b) (pertHist c) ∧
      (∀ B : Terminals b, ∃ N₁ N₂, ∀ n m, PathLE N₁ n → PathLE N₂ m → ∀ x y,
        FTree.dtnMat ((levelHist b).stage n) B.memB x y = FTree.dtnMat ((pertHist c).stage m) B.memB x y) ∧
      ∀ n, locSig (rootSel (levelHist b)) (TreeN.succ (TreeN.succ n)) (LV.leaf d) (LV.leaf c) ≠
        locSig (rootSel (pertHist c)) (TreeN.succ (TreeN.succ n)) (LV.leaf d) (LV.leaf c) :=
  ⟨(stabilized_observable_history_dependent hcd).1,
   fun B => two_history_independence (levelHist b) (pertHist c) B,
   (stabilized_observable_history_dependent hcd).2⟩

end LocalStar
end
