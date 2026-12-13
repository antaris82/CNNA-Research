module

public import LocalStar.StaticHistoryComparison
public import LocalStar.Task11Tests
public import LocalStar.FiniteTreeCertificatesAndExamples

@[expose] public section

/-!
# Task 12 — regression controls (`b = 1, 2, 4`)

These are instances of the universal theorems, not substitutes for them.

* **Free trace controls** (`b = 1`, `b = 2`): pruning a nonterminal leaf of the path `path3`;
  attachment of the block `{[c2a], [c2a,c2a]}` at the **interior** vertex `[c2a]` and at the
  **terminal** vertex `[c2a]` (the case excluded by `attach_dtn_invariant`), with the value `1/2`
  computed by kernel evaluation; a **new terminal** in the attached block changes the response
  (`1/3 ≠ 0`), so the terminal hypothesis is necessary; a non-root-anchored tree has the
  canonical hull response; the free singleton response is `0` while the grounded `Klim` is
  positive (`b = 2, 4`).
* **Historical controls** (`b = 4`): the mandatory two-child histories through the increment
  identity (`Ω(H₁)(e_j,e_i) = 1`, `Ω(H₂) = −Ω(H₁)`, transposition); a complete four-child order and
  its reverse, both in the 24-element enumeration, with equal final responses and different `Ω`;
  the cancellation example; the combined exhaustive-history theorem; `b = 1`: a single-child order
  has `Ω = 0`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.Task12Tests

open LocalStar LocalStar.FTree LocalStar.Tests LocalStar.FiniteTreeCertificatesAndExamples LocalStar.Ground

/-! ## Free trace controls -/

/-- `b = 1`: the two-vertex path `{[], [c1]}`. -/
def path2 : FTree TreeN.one := ofCheck [] [[], [c1]] rfl

/-- `b = 1`, nonterminal leaf removal: the path `[] — [c1] — [c1,c1]` with terminals `{[], [c1]}`
has the same free response as the path `{[], [c1]}`. -/
theorem test_b1_leaf (x y : Word (Child TreeN.one)) :
    FTree.dtnMat path3 (pairB [] [c1]) x y = FTree.dtnMat path2 (pairB [] [c1]) x y :=
  leaf_dtn_invariant (T := path3) (T' := path2) (v := [c1, c1]) (fun z => ⟨fun h => by
      rcases h with e | e | e
      · rw [e]; exact ⟨Or.inl rfl, fun e' => nomatch e'⟩
      · rw [e]; exact ⟨Or.inr (Or.inl rfl), fun e' => nomatch (List.cons.inj e').2⟩
      · exact e.elim,
    fun ⟨h, hne⟩ => by
      rcases h with e | e | e | e
      · rw [e]; exact Or.inl rfl
      · rw [e]; exact Or.inr (Or.inl rfl)
      · exact absurd e hne
      · exact e.elim⟩) rfl ⟨[], Or.inl rfl, pairB_p _ _⟩ x y

/-- `b = 1`: kernel evaluation, end-to-end conductance `1/2` of the three-vertex path. -/
theorem test_b1_value : FTree.dtnMat path3 (pairB [] [c1, c1]) [] [] = inv two' := by
  decide +kernel

/-- `b = 2`, **attachment at an interior vertex** `[c2a]` (terminals `{[], [c2b]}`). -/
theorem test_b2_attach_interior (x y : Word (Child TreeN.two)) :
    FTree.dtnMat pruned (pairB [] [c2b]) x y = FTree.dtnMat block1 (pairB [] [c2b]) x y :=
  attach_dtn_at glue_pruned ⟨[], Or.inl rfl, pairB_p _ _⟩ (p := [c2a]) (Or.inr (Or.inl rfl))
    (fun z hz hne => by
      rcases hz with e | e | e
      · exact absurd e hne
      · rw [e]; rfl
      · exact e.elim) x y

/-- `b = 2`, **attachment at a terminal vertex** `[c2a]` (terminals `{[c2a], [c2b]}`): not covered
by `attach_dtn_invariant`, covered by `attach_dtn_at_terminal`. -/
theorem test_b2_attach_terminal (x y : Word (Child TreeN.two)) :
    FTree.dtnMat pruned (pairB [c2a] [c2b]) x y = FTree.dtnMat block1 (pairB [c2a] [c2b]) x y :=
  attach_dtn_at_terminal glue_pruned (Or.inr (Or.inl rfl)) (pairB_p _ _)
    (fun z hz hne => by
      rcases hz with e | e | e
      · exact absurd e hne
      · rw [e]; rfl
      · exact e.elim) x y

/-- The common value `1/2` (kernel evaluation on the larger tree). -/
theorem test_b2_attach_terminal_value :
    FTree.dtnMat pruned (pairB [c2a] [c2b]) [c2a] [c2a] = inv two' := by
  decide +kernel

/-- **A new terminal in the attached block changes the response** (`1/3` versus `0`): the
terminal hypothesis of the attachment theorem cannot be dropped. -/
theorem test_b2_new_terminal :
    FTree.dtnMat pruned prunedB [c2a, c2a] [c2a, c2a] = inv three' ∧
      FTree.dtnMat block1 prunedB [c2a, c2a] [c2a, c2a] = 𝟘 ∧
      FTree.dtnMat pruned prunedB [c2a, c2a] [c2a, c2a] ≠
        FTree.dtnMat block1 prunedB [c2a, c2a] [c2a, c2a] := by
  refine ⟨test_pruned_direct, ?_, ?_⟩ <;> decide +kernel

/-- Terminal set `{[c2a], [c2a,c2a]}`. -/
def Bnr : Terminals TreeN.two := ⟨[[c2a], [c2a, c2a]], nodupB_spec rfl, ⟨[c2a], Or.inl rfl⟩⟩

/-- **Non-root-anchored tree**: `block2` (anchor `[c2a]`) has the canonical hull response. -/
theorem test_b2_nonroot (x y : Word (Child TreeN.two)) :
    FTree.dtnMat block2 Bnr.memB x y = freeResp Bnr x y :=
  dtnMat_eq_freeResp Bnr (fun z hz => by
    rcases hz with e | e | e
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact Or.inr (Or.inl rfl)
    · exact e.elim) x y

theorem test_b2_nonroot_anchor : block2.anchor ≠ [] ∧ (hull Bnr).anchor = [] :=
  ⟨fun e => (nomatch e), rfl⟩

/-- The two trees `block2` and `pruned` (different anchors) give the same response for `Bnr`. -/
theorem test_b2_two_trees (x y : Word (Child TreeN.two)) :
    FTree.dtnMat block2 Bnr.memB x y = FTree.dtnMat pruned Bnr.memB x y :=
  dtnMat_two_trees Bnr (fun z hz => by
    rcases hz with e | e | e
    · rw [e]; exact Or.inl rfl
    · rw [e]; exact Or.inr (Or.inl rfl)
    · exact e.elim) (fun z hz => by
    rcases hz with e | e | e
    · rw [e]; exact Or.inr (Or.inl rfl)
    · rw [e]; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact e.elim) x y

/-- Free (`0`) versus grounded (`> 0`) singleton-root responses at `b = 2` and `b = 4`. -/
theorem test_free_vs_grounded :
    (freeResp (rootTerm TreeN.two) [] [] = 𝟘 ∧ 𝟘 < Klim (rootTerm TreeN.two) [] []) ∧
      (freeResp (rootTerm four) [] [] = 𝟘 ∧ 𝟘 < Klim (rootTerm four) [] []) :=
  ⟨⟨(free_vs_grounded_root lt12).1, (free_vs_grounded_root lt12).2.2.1⟩,
   ⟨(free_vs_grounded_root lt14).1, (free_vs_grounded_root lt14).2.2.1⟩⟩

/-! ## Historical controls -/

/-- `b = 4`: `Ω(H₁)(e_j, e_i) = 1` for `H₁ : ∅ → {i} → {i,j}`. -/
theorem test_b4_omega_entry :
    omegaH (incs respR (pairSel c4a c4b) [single c4a, emptySel]) (LV.leaf c4b) (LV.leaf c4a) = 𝟙 :=
  two_child_omega_entry Task11Tests.c4_ne'

/-- `b = 4`: `Σ_C(H₁) = Ω(H₁)` (zero initial operator) and `Ω(H₁) = −Ω(H₂)`. -/
theorem test_b4_sigma_omega (u w : LV four) :
    sigmaC respR (pairSel c4a c4b) [single c4a, emptySel] u w =
        omegaH (incs respR (pairSel c4a c4b) [single c4a, emptySel]) u w ∧
      omegaH (incs respR (pairSel c4a c4b) [single c4a, emptySel]) u w =
        -omegaH (incs respR (pairSel c4b c4a) [single c4b, emptySel]) u w :=
  ⟨sigmaC_zero_initial respR _ [single c4a, emptySel] (respR_empty emptySel (fun _ => rfl)) u w,
   two_child_omega_opposite Task11Tests.c4_ne' u w⟩

/-- `b = 4`: same final response, different `Ω`; transposition conjugates the two. -/
theorem test_b4_static_vs_historical :
    ResponseEq (twoHist [] c4a c4b) (twoHist [] c4b c4a) ∧
      ¬ (∀ u w, omegaH (incs respR (pairSel c4a c4b) [single c4a, emptySel]) u w =
        omegaH (incs respR (pairSel c4b c4a) [single c4b, emptySel]) u w) :=
  ⟨(two_child_static_vs_historical [] Task11Tests.c4_ne').1,
   (two_child_static_vs_historical [] Task11Tests.c4_ne').2.2⟩

theorem test_b4_conj (u w : LV four) :
    omegaH (incs respR (pairSel c4b c4a) [single c4b, emptySel]) (lvMap (CPerm.swap c4a c4b) u)
        (lvMap (CPerm.swap c4a c4b) w) =
      omegaH (incs respR (pairSel c4a c4b) [single c4a, emptySel]) u w :=
  two_child_omega_conj Task11Tests.c4_ne' u w

/-- A complete four-child order and its reverse. -/
def ordA : List (Child four) := Child.enum four
def ordB : List (Child four) := revA (Child.enum four) []

theorem ordA_mem : InL ordA orders4 := (memB_iff _ _).mp (by decide +kernel)
theorem ordB_mem : InL ordB orders4 := (memB_iff _ _).mp (by decide +kernel)
theorem ordA_ne_ordB : ordA ≠ ordB := by decide +kernel

/-- **Complete four-child history against the 24-history classification**: `Σ_C` equals the
ordered child-edge observable `Ω`; the two orders have the same final response `R_all` and
different `Ω`, consistently with `orders4_sigma_iff`. -/
theorem test_b4_complete_order :
    (∀ u w, sigmaC respR (ordSel ordA) (ordStages ordA) u w =
      omegaH (mapL (fun c => respR (single c)) ordA) u w) ∧
    (∀ u w, respR (ordSel ordA) u w = respR (ordSel ordB) u w) ∧
    ¬ (∀ u w, omegaH (mapL (fun c => respR (single c)) ordA) u w =
      omegaH (mapL (fun c => respR (single c)) ordB) u w) :=
  ⟨ordSigma_omega ordA (orders4_valid ordA ordA_mem).1,
   complete_orders_static_vs_omega (orders4_valid ordA ordA_mem).1 (orders4_valid ordB ordB_mem).1
     (orders4_valid ordA ordA_mem).2 (orders4_valid ordB ordB_mem).2 ordA_ne_ordB⟩

/-- `b = 4`: the cancellation example (`Σ_C = 0` with non-commuting increments). -/
theorem test_b4_cancel :
    IsZeroOp (sigmaC respR (single c4a) [pairSel c4a c4b, single c4a, emptySel]) ∧
      ¬ PairComm (incs respR (single c4a) [pairSel c4a c4b, single c4a, emptySel]) :=
  ⟨(cancel_example Task11Tests.c4_ne').1, (cancel_example Task11Tests.c4_ne').2.2.2.2⟩

/-- `b = 4`: the combined exhaustive-history statement. -/
example /- test_b4_exhaustive -/ := static_vs_historical_exhaustive (b := four) (c := c4a) (d := c4b) c4_ne

/-- `b = 1`: a single-child order has vanishing `Ω` (only one increment). -/
theorem test_b1_order (u w : LV TreeN.one) :
    sigmaC respR (ordSel [c1]) (ordStages [c1]) u w = 𝟘 := by
  rw [ordSigma_omega [c1] ⟨fun h => h, trivial⟩]
  show comm (respR (single c1)) opZero u w + 𝟘 = 𝟘
  rw [comm_zero_right (X := respR (single c1)) (Y := opZero) (fun _ _ => rfl) u w, add_zero]

end LocalStar.Task12Tests
end
