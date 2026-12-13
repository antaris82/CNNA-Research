module

public import LocalStar.TreeResistance

@[expose] public section

/-!
# Finite depth boundaries: resistance through the lowest common ancestor (Task 10, Part IX)

Words grow at the head (`v_c = c :: v`), so a common ancestor of `u` and `v` is a common
**tail** `m` with `u = a ++ m`, `v = a' ++ m`.  The tail `m` is the **lowest** common ancestor
exactly when `a` and `a'` have no common nonempty tail (`Diverge a a'`).

* `depthQ w = Σ_{symbols of w} 1` — the depth of `w`, counted in `QStar`
  (`depthQ_appL`: additive under concatenation).
* `effR_lca` — for every finite addressed subtree `T` containing `u = a ++ m` and
  `v = a' ++ m` with `m` their lowest common ancestor,
  `R_T(u, v) = depth(a) + depth(a')`.  The proof builds the explicit duplicate-free walk
  `u → m → v` and applies the established `effR_eq_path_length`; membership of the lowest
  common ancestor in `T` is derived (`lca_mem`), not assumed.
* `effR_depth_boundary` — **equal-depth formula**: if `depth u = depth v = n`, then
  `R_T(u, v) = 2 (n − depth(LCA(u, v)))`.
* `effR_ge_one` — distinct vertices are at resistance `≥ 1` (positive minimum distance).
* `effR_depth_step` — increasing the depth of both terminals by one level below the same
  LCA increases the resistance by `2`.

Electrical resistance here is the measured unit-current voltage drop of the ordinary finite
tree experiment (not the wired boundary).  Its interpretation as a squared Euclidean distance in
the resistance realization is a separate statement and is not used.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

/-- Depth of a word counted in `QStar`. -/
def depthQ (w : Word (Child b)) : QStar := sumL w (fun _ => 𝟙)

theorem depthQ_appL (a m : Word (Child b)) : depthQ (appL a m) = depthQ a + depthQ m :=
  sumL_appL a m _

theorem depthQ_cons (c : Child b) (a : Word (Child b)) : depthQ (c :: a) = 𝟙 + depthQ a := rfl

/-! ## List facts -/

theorem appL_cancel_right : (x y : Word (Child b)) → {m : Word (Child b)} → appL x m = appL y m →
    x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => absurd (appL_self_eq h.symm) (fun e => nomatch e)
  | _ :: _, [], _, h => absurd (appL_self_eq h) (fun e => nomatch e)
  | c :: x, d :: y, _, h => by
    have h' := List.cons.inj h
    rw [h'.1, appL_cancel_right x y h'.2]

theorem appL_split : (x y : Word (Child b)) → {p q : Word (Child b)} → appL x p = appL y q →
    (∃ k, p = appL k q) ∨ (∃ k, q = appL k p)
  | [], y, _, _, h => Or.inl ⟨y, h⟩
  | c :: x, [], _, _, h => Or.inr ⟨c :: x, h.symm⟩
  | _ :: x, _ :: y, _, _, h => appL_split x y (List.cons.inj h).2

/-- `m` is the **lowest** common ancestor of `a ++ m` and `a' ++ m`: no nonempty common tail. -/
def Diverge (a a' : Word (Child b)) : Prop :=
  ∀ x x' l : Word (Child b), a = appL x l → a' = appL x' l → l = []

/-! ## The explicit path through the lowest common ancestor -/

/-- Edges from `a ++ m` up to `m`. -/
def upE (m : Word (Child b)) : Word (Child b) → List (Word.Edge (Child b))
  | [] => []
  | c :: a => Word.edgeTo (appL a m) c :: upE m a

/-- Edges from `m` down to `a ++ m`. -/
def downE (m : Word (Child b)) : Word (Child b) → List (Word.Edge (Child b))
  | [] => []
  | c :: a => appL (downE m a) [Word.edgeTo (appL a m) c]

theorem walk_upE (m : Word (Child b)) : (a : Word (Child b)) → Word.Walk (appL a m) m (upE m a)
  | [] => Word.Walk.nil m
  | c :: a => Word.Walk.down (Word.edgeTo (appL a m) c) (walk_upE m a)

theorem walk_downE (m : Word (Child b)) : (a : Word (Child b)) → Word.Walk m (appL a m) (downE m a)
  | [] => Word.Walk.nil m
  | c :: a => Word.Walk.append (walk_downE m a)
      (Word.Walk.up (Word.edgeTo (appL a m) c) (Word.Walk.nil _))

theorem mem_upE (m : Word (Child b)) {e : Word.Edge (Child b)} : (a : Word (Child b)) →
    InL e (upE m a) → ∃ x c a2, a = appL x (c :: a2) ∧ e = Word.edgeTo (appL a2 m) c
  | [], h => h.elim
  | c :: a, h => by
    cases h with
    | inl he => exact ⟨[], c, a, rfl, he⟩
    | inr h =>
      obtain ⟨x, c', a2, ha, he⟩ := mem_upE m a h
      exact ⟨c :: x, c', a2, by rw [ha]; rfl, he⟩

theorem mem_downE (m : Word (Child b)) {e : Word.Edge (Child b)} : (a : Word (Child b)) →
    InL e (downE m a) → ∃ x c a2, a = appL x (c :: a2) ∧ e = Word.edgeTo (appL a2 m) c
  | [], h => h.elim
  | c :: a, h => by
    cases inL_appL_cases _ _ h with
    | inl h =>
      obtain ⟨x, c', a2, ha, he⟩ := mem_downE m a h
      exact ⟨c :: x, c', a2, by rw [ha]; rfl, he⟩
    | inr h =>
      cases h with
      | inl he => exact ⟨[], c, a, rfl, he⟩
      | inr h => exact h.elim

/-- An edge `edgeTo (a ++ m) c` never reappears on the path from `a ++ m` up to `m`. -/
theorem fresh_edge {m a a2 x : Word (Child b)} {c c' : Child b} (ha : a = appL x (c' :: a2))
    (he : Word.edgeTo (appL a m) c = Word.edgeTo (appL a2 m) c') : False := by
  have hp : appL a m = appL a2 m := congrArg Word.Edge.parent he
  have h2 := appL_cancel_right a a2 hp
  rw [h2] at ha
  exact appL_cons_ne x c' a2 ha.symm

theorem nodup_upE (m : Word (Child b)) : (a : Word (Child b)) → NodupL (upE m a)
  | [] => trivial
  | c :: a => ⟨fun h => by
      obtain ⟨x, c', a2, ha, he⟩ := mem_upE m a h
      exact fresh_edge ha he, nodup_upE m a⟩

theorem nodup_downE (m : Word (Child b)) : (a : Word (Child b)) → NodupL (downE m a)
  | [] => trivial
  | c :: a => nodup_appL_of_disj _ _ (nodup_downE m a) ⟨fun h => h.elim, trivial⟩
      (fun e h1 h2 => by
        obtain ⟨x, c', a2, ha, he⟩ := mem_downE m a h1
        cases h2 with
        | inl h2 => exact fresh_edge ha (h2.symm.trans he)
        | inr h2 => exact h2.elim)

theorem upE_downE_disjoint {m a a' : Word (Child b)} (hdiv : Diverge a a') (e : Word.Edge (Child b))
    (h1 : InL e (upE m a)) (h2 : InL e (downE m a')) : False := by
  obtain ⟨x, c, a2, ha, he⟩ := mem_upE m a h1
  obtain ⟨x', c', a2', ha', he'⟩ := mem_downE m a' h2
  have e2 := he.symm.trans he'
  have hs : c = c' := congrArg Word.Edge.sym e2
  have hp : a2 = a2' := appL_cancel_right a2 a2' (congrArg Word.Edge.parent e2)
  rw [← hs, ← hp] at ha'
  exact nomatch hdiv x x' (c :: a2) ha ha'

theorem sum_upE (m : Word (Child b)) : (a : Word (Child b)) → sumL (upE m a) (fun _ => 𝟙) = depthQ a
  | [] => rfl
  | c :: a => by
    show 𝟙 + sumL (upE m a) (fun _ => 𝟙) = 𝟙 + depthQ a
    rw [sum_upE m a]

theorem sum_downE (m : Word (Child b)) : (a : Word (Child b)) →
    sumL (downE m a) (fun _ => 𝟙) = depthQ a
  | [] => rfl
  | c :: a => by
    show sumL (appL (downE m a) [Word.edgeTo (appL a m) c]) (fun _ => 𝟙) = 𝟙 + depthQ a
    rw [sumL_appL, sum_downE m a, sumL_cons, sumL_nil, add_zero, add_comm]

/-! ## Membership of the path in the finite subtree -/

theorem suffix_mem (T : FTree b) {w : Word (Child b)} (hw : Word.IsDesc T.anchor w) :
    (l : Word (Child b)) → InL (appL l w) T.verts → InL w T.verts
  | [], h => h
  | c :: l, h => suffix_mem T hw l (T.closed c (appL l w) h (fun e => by
      obtain ⟨k, hk⟩ := hw
      have e2 : appL (c :: appL l k) T.anchor = T.anchor := by
        rw [show appL (c :: appL l k) T.anchor = c :: appL l (appL k T.anchor) from
          congrArg (List.cons c) (appL_assoc l k T.anchor), ← hk]
        exact e
      exact nomatch appL_self_eq e2))

/-- **The lowest common ancestor of two vertices of `T` is a vertex of `T`** (it lies below the
anchor). -/
theorem lca_below_anchor (T : FTree b) {a a' m : Word (Child b)} (hu : InL (appL a m) T.verts)
    (hv : InL (appL a' m) T.verts) (hdiv : Diverge a a') : Word.IsDesc T.anchor m := by
  obtain ⟨l1, h1⟩ := T.desc _ hu
  obtain ⟨l2, h2⟩ := T.desc _ hv
  cases appL_split a l1 h1 with
  | inl h => exact h
  | inr h =>
    obtain ⟨k, hk⟩ := h
    have e1 : appL a m = appL (appL l1 k) m := by rw [h1, hk, appL_assoc]
    have e2 : appL a' m = appL (appL l2 k) m := by rw [h2, hk, appL_assoc]
    have hk0 := hdiv l1 l2 k (appL_cancel_right _ _ e1) (appL_cancel_right _ _ e2)
    rw [hk0] at hk
    exact ⟨[], hk.symm⟩

theorem lca_mem (T : FTree b) {a a' m : Word (Child b)} (hu : InL (appL a m) T.verts)
    (hv : InL (appL a' m) T.verts) (hdiv : Diverge a a') : InL m T.verts :=
  suffix_mem T (lca_below_anchor T hu hv hdiv) a hu

theorem path_edges_mem (T : FTree b) {a m : Word (Child b)} (hm : Word.IsDesc T.anchor m)
    (hu : InL (appL a m) T.verts) {e : Word.Edge (Child b)} {x a2 : Word (Child b)} {c : Child b}
    (ha : a = appL x (c :: a2)) (he : e = Word.edgeTo (appL a2 m) c) : InL e T.edges := by
  obtain ⟨k, hk⟩ := hm
  have hchild : InL (c :: appL a2 m) T.verts := by
    refine suffix_mem T ⟨c :: appL a2 k, ?_⟩ x ?_
    · rw [hk, ← appL_assoc]
      rfl
    · rw [ha, appL_assoc] at hu
      exact hu
  have hpar : InL (appL a2 m) T.verts := by
    refine suffix_mem T ⟨appL a2 k, ?_⟩ [c] hchild
    rw [hk, appL_assoc]
  rw [he]
  exact (mem_edges_iff T _).mpr ⟨hpar, hchild⟩

/-! ## The resistance formula -/

/-- **Resistance through the lowest common ancestor**: for every finite addressed subtree `T`
containing `u = a ++ m` and `v = a' ++ m`, where `m` is their lowest common ancestor,
`R_T(u, v) = depth(a) + depth(a')`. -/
theorem effR_lca (T : FTree b) {a a' m : Word (Child b)} (hu : InL (appL a m) T.verts)
    (hv : InL (appL a' m) T.verts) (hpq : appL a m ≠ appL a' m) (hdiv : Diverge a a') :
    effR T (appL a m) (appL a' m) = depthQ a + depthQ a' := by
  have hm := lca_below_anchor T hu hv hdiv
  have hnd : NodupL (appL (upE m a) (downE m a')) :=
    nodup_appL_of_disj _ _ (nodup_upE m a) (nodup_downE m a') (upE_downE_disjoint hdiv)
  have hsub : ∀ e, InL e (appL (upE m a) (downE m a')) → InL e T.edges := fun e he => by
    cases inL_appL_cases _ _ he with
    | inl h =>
      obtain ⟨x, c, a2, ha, he⟩ := mem_upE m a h
      exact path_edges_mem T hm hu ha he
    | inr h =>
      obtain ⟨x, c, a2, ha, he⟩ := mem_downE m a' h
      exact path_edges_mem T hm hv ha he
  rw [effR_eq_path_length T hu hv hpq (Word.Walk.append (walk_upE m a) (walk_downE m a')) hnd hsub,
    sumL_appL, sum_upE, sum_downE]

/-- **Equal-depth boundary formula**: `R(u, v) = 2 (n − depth(LCA(u, v)))` for `depth u = depth v
= n`. -/
theorem effR_depth_boundary (T : FTree b) {a a' m : Word (Child b)} (hu : InL (appL a m) T.verts)
    (hv : InL (appL a' m) T.verts) (hpq : appL a m ≠ appL a' m) (hdiv : Diverge a a')
    (hdep : depthQ (appL a m) = depthQ (appL a' m)) :
    effR T (appL a m) (appL a' m) = (𝟙 + 𝟙) * (depthQ (appL a m) + -depthQ m) := by
  have ha : depthQ a = depthQ (appL a m) + -depthQ m := by
    rw [depthQ_appL, add_assoc, add_neg_cancel, add_zero]
  have ha' : depthQ a' = depthQ (appL a m) + -depthQ m := by
    rw [hdep, depthQ_appL, add_assoc, add_neg_cancel, add_zero]
  rw [effR_lca T hu hv hpq hdiv, ha, ha', two_mul']

/-- Divergence of two single-step extensions by distinct children. -/
theorem diverge_last {p p' : Word (Child b)} {c c' : Child b} (hcc : c ≠ c') :
    Diverge (appL p [c]) (appL p' [c']) := by
  have tail_form : ∀ (q x l : Word (Child b)) (d : Child b), appL q [d] = appL x l → l ≠ [] →
      ∃ k, l = appL k [d] := by
    intro q x l d h hl
    cases appL_split q x h with
    | inl h =>
      obtain ⟨k, hk⟩ := h
      cases k with
      | nil => exact ⟨[], hk.symm⟩
      | cons d' k' =>
        exact absurd (appL_eq_nil (List.cons.inj hk).2.symm) hl
    | inr h => exact h
  intro x x' l h1 h2
  cases l with
  | nil => rfl
  | cons d l =>
    obtain ⟨k1, hk1⟩ := tail_form p x _ c h1 (fun e => nomatch e)
    obtain ⟨k2, hk2⟩ := tail_form p' x' _ c' h2 (fun e => nomatch e)
    have e3 : appL k1 [c] = appL k2 [c'] := hk1.symm.trans hk2
    exfalso
    cases appL_split k1 k2 e3 with
    | inl h =>
      obtain ⟨j, hj⟩ := h
      cases j with
      | nil => exact hcc (List.cons.inj hj).1
      | cons _ j' => exact nomatch (appL_eq_nil (List.cons.inj hj).2.symm)
    | inr h =>
      obtain ⟨j, hj⟩ := h
      cases j with
      | nil => exact hcc (List.cons.inj hj).1.symm
      | cons _ j' => exact nomatch (appL_eq_nil (List.cons.inj hj).2.symm)

/-- `Diverge [] a'`: the ancestor relation (one endpoint is the LCA itself). -/
theorem diverge_nil_left (a' : Word (Child b)) : Diverge [] a' := by
  intro x x' l h _
  exact appL_eq_nil h.symm

/-- **Depth increase**: extending both terminals by one further level (below the same LCA)
increases the resistance by exactly `2`. -/
theorem effR_depth_step (T : FTree b) {a a' m : Word (Child b)} {c c' : Child b}
    (hu : InL (c :: appL a m) T.verts) (hv : InL (c' :: appL a' m) T.verts)
    (hu0 : InL (appL a m) T.verts) (hv0 : InL (appL a' m) T.verts)
    (hpq : appL a m ≠ appL a' m) (hdiv' : Diverge (c :: a) (c' :: a')) :
    effR T (c :: appL a m) (c' :: appL a' m) = effR T (appL a m) (appL a' m) + (𝟙 + 𝟙) := by
  have hpq' : appL (c :: a) m ≠ appL (c' :: a') m := fun e => hpq (List.cons.inj e).2
  have hdiv : Diverge a a' := fun x x' l h1 h2 =>
    hdiv' (c :: x) (c' :: x') l (by rw [h1]; rfl) (by rw [h2]; rfl)
  rw [show (c :: appL a m) = appL (c :: a) m from rfl, show (c' :: appL a' m) = appL (c' :: a') m from rfl,
    effR_lca T (show InL (appL (c :: a) m) T.verts from hu) (show InL (appL (c' :: a') m) T.verts from hv)
      hpq' hdiv', effR_lca T hu0 hv0 hpq hdiv, depthQ_cons, depthQ_cons]
  rw [add_assoc, add_comm (depthQ a) (𝟙 + depthQ a'), add_assoc, add_comm (depthQ a'), ← add_assoc 𝟙,
    add_comm (𝟙 + 𝟙), ← add_assoc]

/-- **Positive minimum distance**: distinct vertices of a finite addressed subtree are at
resistance at least `1` (the unique path has at least one unit edge). -/
theorem effR_ge_one (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts) (hq : InL q T.verts)
    (hpq : p ≠ q) : 𝟙 ≤ effR T p q := by
  obtain ⟨es, hw, hnd, hsub⟩ := nodup_walk_exists T hp hq
  rw [effR_eq_path_length T hp hq hpq hw hnd hsub]
  cases es with
  | nil =>
    cases hw with
    | nil => exact absurd rfl hpq
  | cons e rest =>
    rw [sumL_cons]
    exact le_add_of_nonneg_right (sumL_nonneg fun _ _ => zero_le_one)

end FTree

end LocalStar
end
