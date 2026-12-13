module

public import LocalStar.Tests
public import LocalStar.TreeCompose
public import LocalStar.TreeResistance
public import LocalStar.TreeStars

@[expose] public section

/-!
# Task 03 — E13. Regression instances (Lean-checked, exact rational arithmetic)

Concrete finite addressed subtrees are built with the certified constructor `ofCheck`, whose
side conditions are Boolean checks evaluated by the kernel (`rfl`).  Exact `QStar` values are
established either by the general theorems or by kernel evaluation of the decidable equality of
`QStar` (`decEqK`), never by an external computation.  These instances supplement — they do not
replace — the general theorems.

* (i) a non-root singleton (`singleT`) and the unary path `path3` (`b = 1`), resistance `2`;
* (ii) the non-root anchored star section `starTree [c2a]` (`b = 2`): the incoming edge is absent,
  center elimination gives pair conductance `1/2`;
* (iii) the pruned binary section `pruned` (`b = 2`, root, both children, one grandchild): two
  different valid elimination orders, equal responses, every pivot `> 0`; the pruned star at
  `[c2a]` does not acquire its missing child;
* (iv) shared-vertex elimination in the two-star subtree at `b = 4`: pivot `5`, clique `1/5`,
  versus isolated four-star center elimination: `1/4`;
* (v) the two-terminal resistance `3` of `pruned` between its two leaves, preserved under both
  two-step elimination schedules, and matching the length of the unique leaf-to-leaf path.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.FiniteTreeCertificatesAndExamples

open LocalStar LocalStar.FTree LocalStar.Tests

/-! ## Certified constructor for concrete subtrees -/

section Check

variable {b : TreeN}

/-- Boolean "for all listed elements". -/
def allL {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | a :: l => p a && allL p l

theorem andB {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
  cases x with
  | false => exact nomatch h
  | true => exact ⟨rfl, h⟩

theorem orB {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
  cases x with
  | false => exact Or.inr h
  | true => exact Or.inl rfl

theorem allL_mem {α : Type} {p : α → Bool} : {l : List α} → allL p l = true → ∀ x, InL x l → p x = true
  | [], _, _, hx => hx.elim
  | a :: l, h, x, hx => by
    obtain ⟨h1, h2⟩ := andB h
    cases hx with
    | inl e => rw [e]; exact h1
    | inr hx => exact allL_mem h2 x hx

/-- Boolean duplicate-freeness. -/
def nodupB {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | a :: l => !memB a l && nodupB l

theorem nodupB_spec {α : Type} [DecidableEq α] : {l : List α} → nodupB l = true → NodupL l
  | [], _ => trivial
  | a :: l, h => by
    obtain ⟨h1, h2⟩ := andB h
    refine ⟨fun hm => ?_, nodupB_spec h2⟩
    rw [memB_true hm] at h1
    exact nomatch h1

/-- Boolean "is a descendant of `a`". -/
def suffixB (a : Word (Child b)) : Word (Child b) → Bool
  | [] => decide ([] = a)
  | c :: x => decide (c :: x = a) || suffixB a x

theorem suffixB_spec (a : Word (Child b)) : (x : Word (Child b)) → suffixB a x = true → Word.IsDesc a x
  | [], h => by rw [of_decide_eq_true h]; exact Word.isDesc_refl a
  | c :: x, h => by
    cases orB h with
    | inl h1 => rw [of_decide_eq_true h1]; exact Word.isDesc_refl a
    | inr h2 => exact Word.isDesc_cons c (suffixB_spec a x h2)

/-- Boolean parent-closure condition. -/
def parentOkB (V : List (Word (Child b))) (a : Word (Child b)) : Word (Child b) → Bool
  | [] => true
  | c :: p => decide (c :: p = a) || memB p V

/-- All side conditions of a finite addressed subtree, as one Boolean. -/
def checkB (a : Word (Child b)) (V : List (Word (Child b))) : Bool :=
  memB a V && nodupB V && allL (suffixB a) V && allL (parentOkB V a) V

/-- **Certified constructor**: a finite addressed subtree from a kernel-checked Boolean. -/
def ofCheck (a : Word (Child b)) (V : List (Word (Child b))) (h : checkB a V = true) : FTree b where
  anchor := a
  verts := V
  nodup := nodupB_spec (andB (andB (andB h).1).1).2
  anchor_mem := (memB_iff a V).mp (andB (andB (andB h).1).1).1
  desc := fun x hx => suffixB_spec a x (allL_mem (andB (andB h).1).2 x hx)
  closed := fun c p hx hne => by
    have h1 := allL_mem (andB h).2 _ hx
    cases orB h1 with
    | inl e => exact absurd (of_decide_eq_true e) hne
    | inr e => exact (memB_iff p V).mp e

/-- Valid schedules of concrete subtrees, from kernel-checked Booleans. -/
theorem validSchedule_of_check (T : FTree b) (B : Word (Child b) → Bool) (l : List (Word (Child b)))
    (h1 : nodupB l = true) (h2 : allL (fun x => memB x T.verts && !B x) l = true)
    (h3 : allL (fun x => B x || memB x l) T.verts = true) : ValidSchedule T B l := by
  refine ⟨nodupB_spec h1, fun x => ⟨fun hx => ?_, fun ⟨hx, hb⟩ => ?_⟩⟩
  · obtain ⟨e1, e2⟩ := andB (allL_mem h2 x hx)
    refine ⟨(memB_iff _ _).mp e1, ?_⟩
    cases e : B x with
    | false => rfl
    | true => rw [e] at e2; exact nomatch e2
  · cases orB (allL_mem h3 x hx) with
    | inl e => rw [hb] at e; exact nomatch e
    | inr e => exact (memB_iff _ _).mp e

end Check

/-- Decidable equality of `QStar` (from its decidable order), used for exact kernel-evaluated
checks (`decide +kernel`; no native code, no extra axiom). -/
instance qDecEq : DecidableEq QStar := fun x y => decEqK x y

/-! ## Constants -/

def two' : QStar := 𝟙 + 𝟙
def three' : QStar := 𝟙 + 𝟙 + 𝟙

/-! ## (i) Singleton and unary path -/

/-- A non-root one-vertex subtree. -/
def singleT : FTree TreeN.two := ofCheck [c2a] [[c2a]] rfl

theorem test_singleton_lap (x y : Word (Child TreeN.two)) : lapT singleT x y = 𝟘 :=
  lapT_singleton singleT rfl x y

theorem test_singleton_dtn (x y : Word (Child TreeN.two)) :
    FTree.dtnMat singleT (fun _ => true) x y = 𝟘 :=
  dtnMat_singleton singleT (Or.inl rfl) rfl (fun _ hx _ => hx.elim (fun e => e) (fun h => h.elim)) x y

/-- The unary path `[] — [c1] — [c1, c1]` (`b = 1`). -/
def path3 : FTree TreeN.one := ofCheck [] [[], [c1], [c1, c1]] rfl

/-- Exact Schur reduction of the path: eliminating the middle vertex leaves pivot `1/2`. -/
theorem test_path3_schur : inv (schurSeq (lapT path3) [[c1]] [] []) = two' := by decide +kernel

/-- The path resistance `2`, from the Schur value and `effR_preserved`. -/
theorem test_path3_resistance : effR path3 [] [c1, c1] = two' :=
  (effR_preserved path3 (q := [c1, c1]) (Or.inl rfl)
    (validSchedule_of_check path3 _ [[c1]] rfl rfl rfl)).symm.trans test_path3_schur

/-! ## (ii) A non-root anchored section -/

/-- The anchor of the star section at `[c2a]` is not the ambient root. -/
theorem test_section_nonroot : (starTree ([c2a] : Word (Child TreeN.two))).anchor ≠ [] :=
  fun h => nomatch h

/-- The incoming edge `[] → [c2a]` of the anchor is not an edge of the section. -/
theorem test_section_no_incoming :
    ¬ InL (Word.edgeTo [] c2a) (starTree ([c2a] : Word (Child TreeN.two))).edges :=
  fun h => anchor_no_parent_edge _ _ h rfl

/-- Center elimination in the non-root binary star: pair conductance `1/2`. -/
theorem test_section_center_elim :
    FTree.dtnMat (starTree ([c2a] : Word (Child TreeN.two))) (dropB [c2a]) [c2a, c2a] [c2b, c2a] =
      -inv (natCast TreeN.two) :=
  starTree_center_elim [c2a] lt02 (fun h => c2_ne h.symm)

/-! ## (iii) A pruned binary section with two elimination orders -/

/-- Root, both children, and only the grandchild `[c2a, c2a]` (the other three are pruned). -/
def pruned : FTree TreeN.two := ofCheck [] [[], [c2a], [c2b], [c2a, c2a]] rfl

/-- The two leaves are the terminals. -/
def prunedB : Word (Child TreeN.two) → Bool := pairB [c2a, c2a] [c2b]

theorem pruned_nonempty : FTree.BNonempty pruned prunedB := ⟨[c2b], (memB_iff _ _).mp rfl, pairB_q _ _⟩

/-- First order: root, then `[c2a]`. -/
theorem pruned_valid1 : ValidSchedule pruned prunedB [[], [c2a]] :=
  validSchedule_of_check _ _ _ rfl rfl rfl

/-- Second order: `[c2a]`, then the root. -/
theorem pruned_valid2 : ValidSchedule pruned prunedB [[c2a], []] :=
  validSchedule_of_check _ _ _ rfl rfl rfl

/-- The inherited edges are exactly the three present primitive edges. -/
theorem test_pruned_edges :
    pruned.edges = [Word.edgeTo [] c2a, Word.edgeTo [] c2b, Word.edgeTo [c2a] c2a] := rfl

/-- The pruned star at `[c2a]` does not acquire its missing child `[c2b, c2a]`. -/
theorem test_pruned_missing_child : present pruned [c2a] c2b = false ∧ present pruned [c2a] c2a = true :=
  ⟨rfl, rfl⟩

theorem test_pruned_missing_row (y : Word (Child TreeN.two)) : lapT pruned [c2b, c2a] y = 𝟘 :=
  lapT_out_left pruned (fun h => nomatch (memB_true h : memB [c2b, c2a] pruned.verts = true)) y

/-- **Order independence** (instance of the general theorem). -/
theorem test_pruned_order (x y : Word (Child TreeN.two)) :
    schurSeq (lapT pruned) [[], [c2a]] x y = schurSeq (lapT pruned) [[c2a], []] x y :=
  schur_order_independent pruned pruned_nonempty pruned_valid1 pruned_valid2 x y

/-- Both orders produce the directly defined DtN response (instances of `schur_eq_dtn`). -/
theorem test_pruned_dtn (x y : Word (Child TreeN.two)) :
    schurSeq (lapT pruned) [[], [c2a]] x y = FTree.dtnMat pruned prunedB x y ∧
      schurSeq (lapT pruned) [[c2a], []] x y = FTree.dtnMat pruned prunedB x y :=
  ⟨schur_eq_dtn pruned pruned_nonempty pruned_valid1 x y,
    schur_eq_dtn pruned pruned_nonempty pruned_valid2 x y⟩

/-- Pivots along the first order are positive (general theorem) … -/
theorem test_pruned_pivots_pos :
    𝟘 < schurSeq (lapT pruned) [] [] [] ∧ 𝟘 < schurSeq (lapT pruned) [[]] [c2a] [c2a] :=
  ⟨schur_pivots_pos pruned pruned_nonempty (p := []) pruned_valid1,
    schur_pivots_pos pruned pruned_nonempty (p := [[]]) pruned_valid1⟩

/-- … and their exact values: `2`, then `3/2`; along the second order: `2`, then `3/2`. -/
theorem test_pruned_pivot_values :
    schurSeq (lapT pruned) [] [] [] = two' ∧
      schurSeq (lapT pruned) [[]] [c2a] [c2a] = three' * inv two' ∧
      schurSeq (lapT pruned) [] [c2a] [c2a] = two' ∧
      schurSeq (lapT pruned) [[c2a]] [] [] = three' * inv two' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Exact final responses: both orders give `(1/3) [[1, −1], [−1, 1]]` on the two leaves. -/
theorem test_pruned_values :
    schurSeq (lapT pruned) [[], [c2a]] [c2a, c2a] [c2a, c2a] = inv three' ∧
      schurSeq (lapT pruned) [[], [c2a]] [c2a, c2a] [c2b] = -inv three' ∧
      schurSeq (lapT pruned) [[c2a], []] [c2b] [c2b] = inv three' ∧
      schurSeq (lapT pruned) [[c2a], []] [c2b] [c2a, c2a] = -inv three' := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- Independent kernel evaluation of the **direct** harmonic DtN definition. -/
theorem test_pruned_direct : FTree.dtnMat pruned prunedB [c2a, c2a] [c2a, c2a] = inv three' := by
  decide +kernel

/-! ## (v) Two-terminal resistance preserved under multiple eliminations -/

/-- The leaf-to-leaf resistance of `pruned` is `3`, through either two-step schedule. -/
theorem test_pruned_resistance : effR pruned [c2a, c2a] [c2b] = three' := by
  rw [← effR_preserved pruned (q := [c2b]) ((memB_iff _ _).mp rfl) pruned_valid1,
    (test_pruned_values).1]
  decide +kernel

theorem test_pruned_resistance' :
    inv (schurSeq (lapT pruned) [[c2a], []] [c2a, c2a] [c2a, c2a]) = three' := by
  rw [effR_preserved pruned (q := [c2b]) ((memB_iff _ _).mp rfl) pruned_valid2]
  exact test_pruned_resistance

/-- The unique leaf-to-leaf path of `pruned` has exactly three unit edges (series value `3`). -/
theorem test_pruned_path :
    Word.Walk ([c2a, c2a] : Word (Child TreeN.two)) [c2b]
      [Word.edgeTo [c2a] c2a, Word.edgeTo [] c2a, Word.edgeTo [] c2b] ∧
      ∀ e, InL e [Word.edgeTo [c2a] c2a, Word.edgeTo [] c2a, Word.edgeTo [] c2b] → InL e pruned.edges :=
  ⟨Word.Walk.down (Word.edgeTo [c2a] c2a) (Word.Walk.down (Word.edgeTo [] c2a)
    (Word.Walk.up (Word.edgeTo [] c2b) (Word.Walk.nil _))), fun e he => by
      rw [test_pruned_edges]
      cases he with
      | inl h => exact Or.inr (Or.inr (Or.inl h))
      | inr he =>
        cases he with
        | inl h => exact Or.inl h
        | inr he =>
          cases he with
          | inl h => exact Or.inr (Or.inl h)
          | inr he => exact he.elim⟩

/-- Item 12 path agreement on `pruned`: the effective resistance equals the number of edges of
the duplicate-free leaf-to-leaf walk (`effR_eq_path_length`). -/
theorem test_pruned_path_resistance :
    effR pruned [c2a, c2a] [c2b] =
      sumL [Word.edgeTo [c2a] c2a, Word.edgeTo [] c2a, Word.edgeTo [] c2b] (fun _ => (𝟙 : QStar)) :=
  effR_eq_path_length pruned ((memB_iff _ _).mp rfl) ((memB_iff _ _).mp rfl) (by decide)
    test_pruned_path.1 (nodupB_spec rfl) test_pruned_path.2

/-- The series resistance (number of separating edges) of the leaf pair is `3`. -/
theorem test_pruned_series : seriesR pruned [c2a, c2a] [c2b] = three' := by decide +kernel

/-! ## (iv) Shared-vertex elimination (`1/5`) versus isolated-star center elimination (`1/4`) -/

/-- The shared-vertex pivot of the two-star subtree at `b = 4` (non-root center `v4`) is `5`. -/
theorem test_twoStar_pivot4 :
    lapT (twoStarTree v4 c4b) (c4b :: v4) (c4b :: v4) = natCast (TreeN.succ four) :=
  twoStar_pivot v4 c4b

/-- Induced clique conductance `1/5` (parent `v4` and child `c4a :: c4b :: v4` of `w`). -/
theorem test_twoStar_clique4 :
    FTree.dtnMat (twoStarTree v4 c4b) (dropB (c4b :: v4)) v4 (c4a :: c4b :: v4) =
      -inv (natCast (TreeN.succ four)) :=
  twoStar_clique v4 c4b UV.left (UV.right c4a) trivial trivial (fun h => nomatch h)

/-- Isolated four-star center elimination: pair conductance `1/4`. -/
theorem test_isolated4 :
    FTree.dtnMat (starTree v4) (dropB v4) (c4a :: v4) (c4b :: v4) = -inv (natCast four) :=
  starTree_center_elim v4 lt04 (fun h => c4_ne h.symm)

/-- The two conductances differ. -/
theorem test_one_fifth_ne_one_fourth :
    -inv (natCast (K := QStar) (TreeN.succ four)) ≠ -inv (natCast four) := by
  decide +kernel

/-- Arity one and two: shared-vertex pivots `2` and `3`. -/
theorem test_twoStar_pivot1 :
    lapT (twoStarTree ([] : Word (Child TreeN.one)) c1) [c1] [c1] = natCast TreeN.two :=
  twoStar_pivot [] c1

theorem test_twoStar_pivot2 :
    lapT (twoStarTree ([] : Word (Child TreeN.two)) c2a) [c2a] [c2a] = natCast (TreeN.succ TreeN.two) :=
  twoStar_pivot [] c2a

/-! ## Block composition instance -/

/-- Block 1: the root star `{[], [c2a], [c2b]}`. -/
def block1 : FTree TreeN.two := ofCheck [] [[], [c2a], [c2b]] rfl

/-- Block 2: the edge `{[c2a], [c2a, c2a]}` (non-root anchor). -/
def block2 : FTree TreeN.two := ofCheck [c2a] [[c2a], [c2a, c2a]] rfl

theorem sameSet_of_check {α : Type} [DecidableEq α] {l m₁ m₂ : List α}
    (h1 : allL (fun x => memB x m₁ || memB x m₂) l = true)
    (h2 : allL (fun x => memB x l) m₁ = true) (h3 : allL (fun x => memB x l) m₂ = true) :
    ∀ x, InL x l ↔ InL x m₁ ∨ InL x m₂ := fun x =>
  ⟨fun hx => match orB (allL_mem h1 x hx) with
    | Or.inl e => Or.inl ((memB_iff _ _).mp e)
    | Or.inr e => Or.inr ((memB_iff _ _).mp e),
   fun hx => match hx with
    | Or.inl h => (memB_iff _ _).mp (allL_mem h2 x h)
    | Or.inr h => (memB_iff _ _).mp (allL_mem h3 x h)⟩

theorem glue_pruned : GlueData pruned block1 block2 where
  verts_iff := sameSet_of_check rfl rfl rfl
  edges_iff := sameSet_of_check rfl rfl rfl
  edges_disj := fun e h1 h2 => by
    have hd : allL (fun e => !memB e block2.edges) block1.edges = true := rfl
    have := allL_mem hd e h1
    rw [memB_true h2] at this
    exact nomatch this

/-- **Block composition instance**: reduce both blocks keeping the interface `[c2a]`, add, and
eliminate the interface; the result is the direct response of `pruned` on its two leaves. -/
theorem test_glue (x y : Word (Child TreeN.two)) :
    schurSeq (fun u w => FTree.dtnMat block1 (addL prunedB [[c2a]]) u w +
      FTree.dtnMat block2 (addL prunedB [[c2a]]) u w) [[c2a]] x y = FTree.dtnMat pruned prunedB x y :=
  glue_reduce glue_pruned pruned_nonempty ⟨[c2a], (memB_iff _ _).mp rfl, (memB_iff _ _).mp rfl⟩
    (nodupB_spec rfl) (fun x => ⟨fun hx => by
      cases hx with
      | inl e => rw [e]; exact ⟨(memB_iff _ _).mp rfl, (memB_iff _ _).mp rfl, rfl⟩
      | inr h => exact h.elim, fun ⟨h1, h2, h3⟩ => by
      cases h2 with
      | inl e => exact Or.inl e
      | inr h2 =>
        cases h2 with
        | inl e => rw [e] at h3; exact nomatch h3
        | inr h => exact h.elim⟩) x y

/-- Local edge energies add on the glued instance. -/
theorem test_glue_energy (U : Word (Child TreeN.two) → QStar) :
    energyT pruned U = energyT block1 U + energyT block2 U :=
  energyT_glue glue_pruned U

end LocalStar.FiniteTreeCertificatesAndExamples
end
