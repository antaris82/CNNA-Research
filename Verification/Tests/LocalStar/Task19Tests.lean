module

public import LocalStar.GlobalResistance

@[expose] public section

/-!
# Task 19 — control instances of the global resistance

Concrete instances (arities zero, one, two and four; root and nonroot vertices; ancestor pairs,
siblings, equal-depth pairs below a nontrivial common ancestor; two different finite subtrees
with different anchors; the diagonal; the ultrametric counterexample; ray prefixes) of the
universal statements of `GlobalResistance`.  They are regression evidence and do not replace the
universal theorems.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar.Task19Tests

open FTree

/-! ## Alphabets -/

/-- Arity one: the single child symbol. -/
def u1 : Child TreeN.one := Child.first (TreeN.zero_lt_succ TreeN.zero)

/-- Arity two: two distinct child symbols. -/
def d0 : Child TreeN.two := Child.first (TreeN.zero_lt_succ TreeN.one)
def d1 : Child TreeN.two := Child.second (TreeN.lt_succ_self TreeN.one)

theorem d0_ne_d1 : d0 ≠ d1 := Child.first_ne_second _ _

/-- Arity four. -/
abbrev four : TreeN := TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))

theorem one_lt_four : TreeN.PathLT TreeN.one four :=
  TreeN.lt_trans (TreeN.lt_succ_self TreeN.one)
    (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))

def f0 : Child four := Child.first (TreeN.zero_lt_succ _)
def f1 : Child four := Child.second one_lt_four

theorem f0_ne_f1 : f0 ≠ f1 := Child.first_ne_second _ _

/-! ## A finite subtree with a nonroot anchor -/

theorem inL_pair_cases {α : Type} {x a c : α} (h : InL x [a, c]) : x = a ∨ x = c :=
  match h with
  | Or.inl e => Or.inl e
  | Or.inr (Or.inl e) => Or.inr e
  | Or.inr (Or.inr h) => h.elim

/-- The one-edge subtree `{u, c :: u}` anchored at an arbitrary (possibly nonroot) vertex `u`. -/
def edgeTree {b : TreeN} (u : Word (Child b)) (c : Child b) : FTree b where
  anchor := u
  verts := [u, c :: u]
  nodup := ⟨fun h => match h with
    | Or.inl e => word_ne_child u c e
    | Or.inr h => h.elim, fun h => h.elim, trivial⟩
  anchor_mem := Or.inl rfl
  desc := fun _ hx => match inL_pair_cases hx with
    | Or.inl e => e ▸ Word.isDesc_refl u
    | Or.inr e => e ▸ Word.isDesc_cons c (Word.isDesc_refl u)
  closed := fun _ _ hx hne => match inL_pair_cases hx with
    | Or.inl e => absurd e hne
    | Or.inr e => (List.cons.inj e).2 ▸ Or.inl rfl

theorem edgeTree_left {b : TreeN} (u : Word (Child b)) (c : Child b) :
    InL u (edgeTree u c).verts := Or.inl rfl

theorem edgeTree_right {b : TreeN} (u : Word (Child b)) (c : Child b) :
    InL (c :: u) (edgeTree u c).verts := Or.inr (Or.inl rfl)

/-! ## C1/C8. Same vertex (diagonal) -/

theorem c1_root_b2 : globalR ([] : Word (Child TreeN.two)) [] = 𝟘 := globalR_self _

theorem c8_diag_b4 : globalR [f1, f0] [f1, f0] = 𝟘 := globalR_self _

/-- The raw finite `effR` also vanishes on the diagonal (in the nonroot-anchored subtree). -/
theorem c8_effR_diag_b4 : (edgeTree [f0] f1).effR [f0] [f0] = 𝟘 :=
  effR_self _ (edgeTree_left [f0] f1)

/-! ## C2. Primitive edge -/

theorem c2_edge_b1 : globalR [] [u1] = 𝟙 := globalR_root_child u1
theorem c2_edge_b2 : globalR [] [d1] = 𝟙 := globalR_root_child d1
theorem c2_edge_b4 : globalR [] [f1] = 𝟙 := globalR_root_child f1

/-! ## C3. Unary chain -/

theorem c3_chain_b1 : globalR [] [u1, u1] = 𝟙 + 𝟙 := globalR_root_chain u1

/-! ## C4. Two distinct children -/

theorem c4_children_b2 : globalR [d0] [d1] = 𝟙 + 𝟙 := globalR_siblings [] d0_ne_d1
theorem c4_children_b4 : globalR [f0] [f1] = 𝟙 + 𝟙 := globalR_siblings [] f0_ne_f1

/-! ## C5. Ancestor pair at a nonroot vertex -/

theorem c5_ancestor_b4 : globalR [f1, f0] [f0, f1, f0] = 𝟙 := globalR_parent_child _ _

/-! ## C6. Equal depth with a nontrivial common ancestor -/

theorem c6_equal_depth_b2 : globalR [d0, d1] [d1, d1] = 𝟙 + 𝟙 := globalR_siblings [d1] d0_ne_d1

/-- Equal depth three, LCA `[d0]` at depth one: `globalR = 2 + 2` (`= 3 + 3 − 2·1`). -/
theorem c6_depth_formula_b2 :
    globalR [d0, d1, d0] [d1, d0, d0] = (𝟙 + 𝟙) + (𝟙 + 𝟙) := by
  rw [globalR_lca (show DivergeAt [d0, d1, d0] [d1, d0, d0] [d0, d1] [d1, d0] [d0] from
    ⟨rfl, rfl, diverge_last (p := [d0]) (p' := [d1]) (fun e => d0_ne_d1 e.symm)⟩)]
  show (𝟙 + (𝟙 + 𝟘) : QStar) + (𝟙 + (𝟙 + 𝟘)) = (𝟙 + 𝟙) + (𝟙 + 𝟙)
  rw [add_zero]

/-! ## C7. Two different finite subtrees (different anchors) -/

/-- The nonroot-anchored one-edge subtree and the root-anchored pair hull give the same
resistance. -/
theorem c7_two_subtrees_b4 :
    (edgeTree [f0] f1).effR [f0] [f1, f0] = (pairHull [f0] [f1, f0]).effR [f0] [f1, f0] :=
  effR_independent _ _ (edgeTree_left _ _) (edgeTree_right _ _) (pairHull_left _ _)
    (pairHull_right _ _) (word_ne_child _ _)

theorem c7_value_b4 : (edgeTree [f0] f1).effR [f0] [f1, f0] = 𝟙 := by
  rw [← globalR_eq_effR _ (edgeTree_left _ _) (edgeTree_right _ _)]
  exact globalR_parent_child _ _

/-! ## C9. The three-vertex chain violating the ultrametric inequality -/

theorem c9_not_ultrametric_b1 :
    ¬ ∀ p q r : Word (Child TreeN.one), globalR p r ≤ globalR p q ∨ globalR p r ≤ globalR q r :=
  globalR_not_ultrametric u1

/-! ## Arity zero, rays, Cauchy -/

theorem b0_trivial (p q : Word (Child TreeN.zero)) : globalR p q = 𝟘 := globalR_arity_zero p q

/-- The constant ray of arity one: its prefixes are not Cauchy. -/
theorem ray_b1_not_cauchy : ¬ GCauchy (Ray.prefixAt (fun _ => u1)) := prefix_not_gcauchy _

/-- A constant vertex sequence converges to its value. -/
theorem const_converges_b2 : GConverges (fun _ => [d0]) [d0] :=
  eventuallyConst_converges ⟨TreeN.zero, fun _ _ => rfl⟩

end LocalStar.Task19Tests
end
