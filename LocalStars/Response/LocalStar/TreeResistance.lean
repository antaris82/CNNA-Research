module

public import LocalStar.TreeSchur

@[expose] public section

/-!
# Task 03 — D12. Effective resistance equals the unique-path unit-edge series resistance

For two distinct vertices `p, q` of a finite addressed subtree `T`:

* `belowB a x` — Boolean "`x` lies in the ambient subtree below `a`" (`belowB_iff`);
  an edge `e` **separates** `p` and `q` when exactly one of them lies below `e.child`.
* `seriesR T p q = Σ_{e ∈ E(T)} (σ_p(e) − σ_q(e))²` — the number of separating edges, each of
  unit resistance (`seriesR_eq_count`).
* `phi T p` — an explicit potential with `d_e φ_p = σ_p(e)` (`dE_phi`) and
  `L_T φ_p = δ_p − δ_anchor` (`actT_phi`, telescoping along the anchor path of `p`).
* `effR_eq_seriesR` — **the effective resistance (unit-current experiment) equals `seriesR`**.
* Path characterization: every walk from `p` to `q` along `T` traverses every separating edge
  (`walk_crosses_sep`); every walk with pairwise distinct edges traverses only separating edges
  (`nodup_walk_sep`); such a walk exists (`nodup_walk_exists`).  Hence
  `effR_eq_path_length`: for **every** duplicate-free walk from `p` to `q` in `T` (the unique
  path), `effR = Σ_{e ∈ path} 1`.

This is the ordinary (unshorted) finite-tree experiment; it is unrelated to the depth-wired
network of Task 02, whose terminals are identified.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

/-! ## Being below a word -/

/-- `x` lies in the ambient subtree below `a` (`a` is a suffix of `x`). -/
def belowB (a : Word (Child b)) : Word (Child b) → Bool
  | [] => decide ([] = a)
  | c :: x => decide (c :: x = a) || belowB a x

theorem belowB_spec (a : Word (Child b)) : (x : Word (Child b)) → belowB a x = true → Word.IsDesc a x
  | [], h => by rw [of_decide_eq_true h]; exact Word.isDesc_refl a
  | c :: x, h => by
    cases hd : decide (c :: x = a) with
    | true => rw [of_decide_eq_true hd]; exact Word.isDesc_refl a
    | false =>
      have h' : belowB a x = true := by
        have e : belowB a (c :: x) = (decide (c :: x = a) || belowB a x) := rfl
        rw [e, hd] at h
        exact h
      exact Word.isDesc_cons c (belowB_spec a x h')

theorem belowB_self (a : Word (Child b)) : belowB a a = true := by
  cases a with
  | nil => exact decide_eq_true rfl
  | cons c x =>
    show (decide (c :: x = c :: x) || belowB (c :: x) x) = true
    rw [decide_eq_true rfl]
    rfl

theorem belowB_of_desc (a : Word (Child b)) : (l : List (Child b)) → belowB a (appL l a) = true
  | [] => belowB_self a
  | c :: l => by
    show (decide (c :: appL l a = a) || belowB a (appL l a)) = true
    rw [belowB_of_desc a l]
    cases decide (c :: appL l a = a) <;> rfl

theorem belowB_iff (a x : Word (Child b)) : belowB a x = true ↔ Word.IsDesc a x :=
  ⟨belowB_spec a x, fun ⟨l, hl⟩ => by rw [hl]; exact belowB_of_desc a l⟩

theorem appL_self_eq {M y : Word (Child b)} (h : appL M y = y) : M = [] := by
  cases M with
  | nil => rfl
  | cons d M' =>
    cases y with
    | nil => exact nomatch h
    | cons c y' => exact absurd (List.cons.inj h).2 (appL_cons_ne M' c y')

theorem desc_antisymm {x y : Word (Child b)} (h1 : Word.IsDesc x y) (h2 : Word.IsDesc y x) : x = y := by
  obtain ⟨l1, hl1⟩ := h1
  obtain ⟨l2, hl2⟩ := h2
  have e : appL (appL l2 l1) x = x := by rw [appL_assoc, ← hl1, ← hl2]
  have h0 := appL_self_eq e
  have hl : l1 = [] := by
    cases l2 with
    | nil => exact h0
    | cons _ _ => exact nomatch h0
  rw [hl1, hl]
  rfl

/-- Indicator that `x` lies below the child end of `e`. -/
def sep (x : Word (Child b)) (e : Word.Edge (Child b)) : QStar := ind (belowB e.child x)

theorem ind_or {A B : Bool} (h : ¬ (A = true ∧ B = true)) : ind (K := QStar) (A || B) = ind A + ind B := by
  cases A with
  | false => exact (zero_add _).symm
  | true =>
    cases B with
    | false => exact (add_zero _).symm
    | true => exact absurd ⟨rfl, rfl⟩ h

/-- Moving one step down: `σ_{s :: p}(e) = [e.child = s :: p] + σ_p(e)`. -/
theorem sep_cons (s : Child b) (p : Word (Child b)) (e : Word.Edge (Child b)) :
    sep (s :: p) e = ind (decide (s :: p = e.child)) + sep p e := by
  unfold sep
  show ind (decide (s :: p = e.child) || belowB e.child p) = _
  refine ind_or fun ⟨h1, h2⟩ => ?_
  have e1 := of_decide_eq_true h1
  obtain ⟨l, hl⟩ := (belowB_iff _ _).mp h2
  rw [← e1] at hl
  exact appL_cons_ne l s p hl.symm

theorem ind_child_eq {e f : Word.Edge (Child b)} :
    ind (K := QStar) (decide (f.child = e.child)) = pt f e := by
  match decEq e f with
  | isTrue h => rw [h, decide_eq_true rfl, pt_self]; rfl
  | isFalse h =>
    rw [decide_eq_false (fun hc => h (Word.Edge.eq_of_child hc.symm)), pt_ne h]
    rfl

/-! ## The explicit potential `φ_p` -/

/-- `φ_p(x) = Σ_e σ_p(e) σ_x(e)`: the number of anchor-path edges shared by `p` and `x`. -/
def phi (T : FTree b) (p x : Word (Child b)) : QStar := sumL T.edges (fun e => sep p e * sep x e)

/-- The voltage of `φ_p` across an edge of `T` is `σ_p` of that edge. -/
theorem dE_phi (T : FTree b) (p : Word (Child b)) {f : Word.Edge (Child b)} (hf : InL f T.edges) :
    dE f (phi T p) = sep p f := by
  unfold dE phi
  rw [← sumL_sub, f.incid]
  rw [sumL_congr (g := fun e => pt f e * sep p e) (fun e _ => by
    show sep p e * sep (f.sym :: f.parent) e + -(sep p e * sep f.parent e) = pt f e * sep p e
    rw [sep_cons, ← f.incid, ind_child_eq, left_distrib, add_assoc, add_neg_cancel, add_zero,
      mul_comm])]
  exact sumL_pt_mem (edges_nodup T) hf _

theorem sep_anchor (T : FTree b) {e : Word.Edge (Child b)} (he : InL e T.edges) : sep T.anchor e = 𝟘 := by
  unfold sep
  cases hb : belowB e.child T.anchor with
  | false => rfl
  | true =>
    have h1 := (belowB_iff _ _).mp hb
    have h2 := T.desc e.child (edge_child_mem he)
    exact absurd (desc_antisymm h1 h2) (anchor_no_parent_edge T e he)

/-- **Telescoping along the anchor path**: `Σ_e inc_e(x) σ_p(e) = δ_p(x) − δ_anchor(x)`. -/
theorem inc_sep_sum (T : FTree b) : ∀ p, InL p T.verts → ∀ x : Word (Child b),
    sumL T.edges (fun e => inc e x * sep p e) = pt p x + -pt T.anchor x := by
  intro p
  induction p with
  | nil =>
    intro hp x
    obtain ⟨l, hl⟩ := T.desc [] hp
    have ha : T.anchor = [] := appL_eq_nil hl.symm
    rw [← ha, add_neg_cancel]
    exact sumL_eq_zero fun e he => by rw [sep_anchor T he, mul_zero]
  | cons c p ih =>
    intro hp x
    match decEq (c :: p) T.anchor with
    | isTrue ea =>
      rw [ea, add_neg_cancel]
      exact sumL_eq_zero fun e he => by rw [sep_anchor T he, mul_zero]
    | isFalse ne =>
      have hp' := T.closed c p hp ne
      have hf : InL (Word.edgeTo p c) T.edges := (mem_edges_iff T _).mpr ⟨hp', hp⟩
      rw [sumL_congr (g := fun e => pt (Word.edgeTo p c) e * inc e x + inc e x * sep p e)
        (fun e _ => by
          show inc e x * sep (c :: p) e = _
          rw [sep_cons]
          show inc e x * (ind (decide ((Word.edgeTo p c).child = e.child)) + sep p e) =
            pt (Word.edgeTo p c) e * inc e x + inc e x * sep p e
          rw [ind_child_eq, left_distrib, mul_comm (inc e x)]),
        sumL_add, sumL_pt_mem (edges_nodup T) hf, ih hp' x]
      show pt (c :: p) x + -pt p x + (pt p x + -pt T.anchor x) = _
      rw [sub_add_sub]

/-- **`L_T φ_p = δ_p − δ_anchor`.** -/
theorem actT_phi (T : FTree b) {p : Word (Child b)} (hp : InL p T.verts) (x : Word (Child b)) :
    actT T (phi T p) x = pt p x + -pt T.anchor x := by
  rw [actT_eq, sumL_congr (fun e he => by rw [dE_phi T p he]), inc_sep_sum T p hp x]

/-! ## Series resistance and the main identity -/

/-- **Series resistance of the unique path**: each separating edge contributes `1`. -/
def seriesR (T : FTree b) (p q : Word (Child b)) : QStar :=
  sumL T.edges (fun e => (sep p e + -sep q e) * (sep p e + -sep q e))

/-- Boolean: `e` separates `p` and `q`. -/
def sepB (p q : Word (Child b)) (e : Word.Edge (Child b)) : Bool :=
  (belowB e.child p && !belowB e.child q) || (!belowB e.child p && belowB e.child q)

theorem seriesR_eq_count (T : FTree b) (p q : Word (Child b)) :
    seriesR T p q = sumL T.edges (fun e => ind (sepB p q e)) := by
  refine sumL_congr fun e _ => ?_
  unfold sep sepB
  cases belowB e.child p <;> cases belowB e.child q
  · show (𝟘 + -𝟘) * (𝟘 + -𝟘) = (𝟘 : QStar)
    rw [neg_zero, add_zero, zero_mul]
  · show (𝟘 + -𝟙) * (𝟘 + -𝟙) = (𝟙 : QStar)
    rw [zero_add, neg_mul_neg, one_mul]
  · show (𝟙 + -𝟘) * (𝟙 + -𝟘) = (𝟙 : QStar)
    rw [neg_zero, add_zero, one_mul]
  · show (𝟙 + -𝟙) * (𝟙 + -𝟙) = (𝟘 : QStar)
    rw [add_neg_cancel, zero_mul]

theorem sq_diff (a c : QStar) : a * a + -(c * a) + -(a * c + -(c * c)) = (a + -c) * (a + -c) := by
  rw [right_distrib, left_distrib, left_distrib, neg_mul_neg, mul_neg, neg_mul, neg_add, neg_neg,
    mul_comm c a]

/-- **Effective resistance = series resistance of the unique path** (unit edges). -/
theorem effR_eq_seriesR (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts)
    (hq : InL q T.verts) (hpq : p ≠ q) : effR T p q = seriesR T p q := by
  let U : Word (Child b) → QStar := fun x => phi T p x + -phi T q x + -(phi T p q + -phi T q q)
  have hJ : ∀ x, InL x T.verts → actT T U x = pt p x + -pt q x := fun x _ => by
    rw [actT_add T (fun y => phi T p y + -phi T q y) (fun _ => -(phi T p q + -phi T q q)),
      actT_const, add_zero, actT_sub, actT_phi T hp, actT_phi T hq, sub_sub_sub_cancel]
  have hU : U q = 𝟘 := add_neg_cancel _
  rw [← effR_measured T hp hq hpq hJ hU, hU, neg_zero, add_zero]
  show phi T p p + -phi T q p + -(phi T p q + -phi T q q) = seriesR T p q
  unfold phi seriesR
  rw [← sumL_sub, ← sumL_sub, ← sumL_sub]
  exact sumL_congr fun e _ => sq_diff (sep p e) (sep q e)

/-! ## The unique path -/

theorem walk_split {u w : Word (Child b)} {es : List (Word.Edge (Child b))} (h : Word.Walk u w es)
    (e : Word.Edge (Child b)) (he : InL e es) :
    ∃ es1 es2 y y', Word.Walk u y es1 ∧ ¬ InL e es1 ∧
      ((y = e.parent ∧ y' = e.child) ∨ (y = e.child ∧ y' = e.parent)) ∧
      Word.Walk y' w es2 ∧ es = appL es1 (e :: es2) := by
  induction h with
  | nil => exact he.elim
  | up f rest ih =>
    match decEq e f with
    | isTrue ef =>
      rw [ef]
      exact ⟨[], _, f.parent, f.child, Word.Walk.nil _, fun h => h.elim, Or.inl ⟨rfl, rfl⟩, rest, rfl⟩
    | isFalse nf =>
      have he' : InL e _ := he.elim (fun h => absurd h nf) (fun h => h)
      obtain ⟨es1, es2, y, y', h1, h2, h3, h4, h5⟩ := ih he'
      exact ⟨f :: es1, es2, y, y', Word.Walk.up f h1,
        fun h => h.elim (fun h' => nf h') h2, h3, h4, by rw [h5]; rfl⟩
  | down f rest ih =>
    match decEq e f with
    | isTrue ef =>
      rw [ef]
      exact ⟨[], _, f.child, f.parent, Word.Walk.nil _, fun h => h.elim, Or.inr ⟨rfl, rfl⟩, rest, rfl⟩
    | isFalse nf =>
      have he' : InL e _ := he.elim (fun h => absurd h nf) (fun h => h)
      obtain ⟨es1, es2, y, y', h1, h2, h3, h4, h5⟩ := ih he'
      exact ⟨f :: es1, es2, y, y', Word.Walk.down f h1,
        fun h => h.elim (fun h' => nf h') h2, h3, h4, by rw [h5]; rfl⟩

/-- Along a walk avoiding `e`, being below `e.child` is preserved. -/
theorem below_iff_of_avoid {v w : Word (Child b)} {es : List (Word.Edge (Child b))}
    (h : Word.Walk v w es) {e : Word.Edge (Child b)} (he : ¬ InL e es) :
    Word.IsDesc e.child v ↔ Word.IsDesc e.child w :=
  ⟨fun hv => (Word.bridge_out e h hv).elim (fun x => x) (fun x => absurd x he),
   fun hw => (Word.bridge_in e h hw).elim (fun x => x) (fun x => absurd x he)⟩

theorem inL_appL_cons {α : Type} (l m : List α) (a : α) : InL a (appL l (a :: m)) :=
  inL_appL_right l (Or.inl rfl)

/-- **Every walk from `p` to `q` traverses every separating edge.** -/
theorem walk_crosses_sep {p q : Word (Child b)} {es : List (Word.Edge (Child b))}
    (h : Word.Walk p q es) {e : Word.Edge (Child b)} (hs : sepB p q e = true) : InL e es := by
  unfold sepB at hs
  cases orB' hs with
  | inl h1 =>
    have hp := (belowB_iff _ _).mp (andB' h1).1
    have hq : belowB e.child q = false := by
      cases e' : belowB e.child q with
      | false => rfl
      | true => have := (andB' h1).2; rw [e'] at this; exact nomatch this
    exact (Word.bridge_out e h hp).elim (fun x => by
      rw [(belowB_iff _ _).mpr x] at hq; exact nomatch hq) (fun x => x)
  | inr h2 =>
    have hq := (belowB_iff _ _).mp (andB' h2).2
    have hp : belowB e.child p = false := by
      cases e' : belowB e.child p with
      | false => rfl
      | true => have := (andB' h2).1; rw [e'] at this; exact nomatch this
    exact (Word.bridge_in e h hq).elim (fun x => by
      rw [(belowB_iff _ _).mpr x] at hp; exact nomatch hp) (fun x => x)
where
  andB' {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true := by
    cases x with
    | false => exact nomatch h
    | true => exact ⟨rfl, h⟩
  orB' {x y : Bool} (h : (x || y) = true) : x = true ∨ y = true := by
    cases x with
    | false => exact Or.inr h
    | true => exact Or.inl rfl

theorem sepB_of_xor {p q : Word (Child b)} {e : Word.Edge (Child b)}
    (h : Word.IsDesc e.child p ↔ ¬ Word.IsDesc e.child q) : sepB p q e = true := by
  unfold sepB
  cases hp : belowB e.child p with
  | true =>
    have hq : belowB e.child q = false := by
      cases e' : belowB e.child q with
      | false => rfl
      | true => exact absurd ((belowB_iff _ _).mp e') (h.mp ((belowB_iff _ _).mp hp))
    rw [hq]; rfl
  | false =>
    have hq : belowB e.child q = true := by
      cases e' : belowB e.child q with
      | true => rfl
      | false =>
        exact absurd (h.mpr (fun hd => by rw [(belowB_iff _ _).mpr hd] at e'; exact nomatch e'))
          (fun hd => by rw [(belowB_iff _ _).mpr hd] at hp; exact nomatch hp)
    rw [hq]; rfl

/-- **A walk with pairwise distinct edges traverses only separating edges.** -/
theorem nodup_walk_sep {p q : Word (Child b)} {es : List (Word.Edge (Child b))}
    (h : Word.Walk p q es) (hnd : NodupL es) {e : Word.Edge (Child b)} (he : InL e es) :
    sepB p q e = true := by
  obtain ⟨es1, es2, y, y', h1, h2, h3, h4, h5⟩ := walk_split h e he
  rw [h5] at hnd
  obtain ⟨_, hnd2, _⟩ := nodup_appL_parts es1 (e :: es2) hnd
  have i1 := below_iff_of_avoid h1 h2
  have i2 := below_iff_of_avoid h4 hnd2.1
  apply sepB_of_xor
  cases h3 with
  | inl hy =>
    rw [hy.1] at i1
    rw [hy.2] at i2
    exact ⟨fun hp => absurd (i1.mp hp) (Word.not_isDesc_parent e),
      fun hq => absurd (i2.mp (Word.isDesc_refl _)) hq⟩
  | inr hy =>
    rw [hy.1] at i1
    rw [hy.2] at i2
    exact ⟨fun _ hq => Word.not_isDesc_parent e (i2.mpr hq),
      fun _ => i1.mpr (Word.isDesc_refl _)⟩

/-- **Existence of a duplicate-free walk** between any two vertices, along edges of `T`. -/
theorem walk_nodup_sub {u w : Word (Child b)} {es : List (Word.Edge (Child b))} (h : Word.Walk u w es) :
    ∃ fs, Word.Walk u w fs ∧ NodupL fs ∧ ∀ e, InL e fs → InL e es := by
  induction h with
  | nil u => exact ⟨[], Word.Walk.nil u, trivial, fun _ h => h.elim⟩
  | up e rest ih =>
    obtain ⟨fs, hw, hnd, hsub⟩ := ih
    cases hm : memB e fs with
    | false =>
      exact ⟨e :: fs, Word.Walk.up e hw, ⟨(memB_false_iff _ _).mp hm, hnd⟩,
        fun f hf => hf.elim (fun x => Or.inl x) (fun x => Or.inr (hsub f x))⟩
    | true =>
      obtain ⟨fs1, fs2, y, y', h1, h2, h3, h4, h5⟩ := walk_split hw e ((memB_iff _ _).mp hm)
      have hy : y = e.child := by
        have hd := (below_iff_of_avoid h1 h2).mp (Word.isDesc_refl _)
        cases h3 with
        | inl hp => rw [hp.1] at hd; exact absurd hd (Word.not_isDesc_parent e)
        | inr hc => exact hc.1
      have hy' : y' = e.parent := by
        cases h3 with
        | inl hp => rw [hp.1] at hy; exact absurd hy (fun h => edge_child_ne_parent e h.symm)
        | inr hc => exact hc.2
      rw [h5] at hnd hsub
      rw [hy'] at h4
      obtain ⟨_, hnd2, _⟩ := nodup_appL_parts fs1 (e :: fs2) hnd
      exact ⟨fs2, h4, hnd2.2, fun f hf => Or.inr (hsub f (inL_appL_right fs1 (Or.inr hf)))⟩
  | down e rest ih =>
    obtain ⟨fs, hw, hnd, hsub⟩ := ih
    cases hm : memB e fs with
    | false =>
      exact ⟨e :: fs, Word.Walk.down e hw, ⟨(memB_false_iff _ _).mp hm, hnd⟩,
        fun f hf => hf.elim (fun x => Or.inl x) (fun x => Or.inr (hsub f x))⟩
    | true =>
      obtain ⟨fs1, fs2, y, y', h1, h2, h3, h4, h5⟩ := walk_split hw e ((memB_iff _ _).mp hm)
      have hy : y = e.parent := by
        cases h3 with
        | inl hp => exact hp.1
        | inr hc =>
          have hd := (below_iff_of_avoid h1 h2).mpr (by rw [hc.1]; exact Word.isDesc_refl _)
          exact absurd hd (Word.not_isDesc_parent e)
      have hy' : y' = e.child := by
        cases h3 with
        | inl hp => exact hp.2
        | inr hc => rw [hc.1] at hy; exact absurd hy (edge_child_ne_parent e)
      rw [h5] at hnd hsub
      rw [hy'] at h4
      obtain ⟨_, hnd2, _⟩ := nodup_appL_parts fs1 (e :: fs2) hnd
      exact ⟨fs2, h4, hnd2.2, fun f hf => Or.inr (hsub f (inL_appL_right fs1 (Or.inr hf)))⟩

theorem nodup_walk_exists (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts)
    (hq : InL q T.verts) :
    ∃ es, Word.Walk p q es ∧ NodupL es ∧ ∀ e, InL e es → InL e T.edges := by
  obtain ⟨es, hw, hsub⟩ := connected T hp hq
  obtain ⟨fs, hw', hnd, hsub'⟩ := walk_nodup_sub hw
  exact ⟨fs, hw', hnd, fun e he => hsub e (hsub' e he)⟩

/-- **Agreement with the unique-path unit-edge series resistance**: for every duplicate-free walk
from `p` to `q` along the edges of `T` (such a walk exists, `nodup_walk_exists`, and its edges
are exactly the separating edges), the effective resistance equals the number of its edges. -/
theorem effR_eq_path_length (T : FTree b) {p q : Word (Child b)} (hp : InL p T.verts)
    (hq : InL q T.verts) (hpq : p ≠ q) {es : List (Word.Edge (Child b))} (hw : Word.Walk p q es)
    (hnd : NodupL es) (hsub : ∀ e, InL e es → InL e T.edges) :
    effR T p q = sumL es (fun _ => 𝟙) := by
  rw [effR_eq_seriesR T hp hq hpq, seriesR_eq_count]
  rw [sumL_congr (l := es) (g := fun e => ind (sepB p q e)) (fun e he => by
    show 𝟙 = ind (sepB p q e)
    rw [nodup_walk_sep hw hnd he]; rfl)]
  refine (sumL_sub_carrier hnd (edges_nodup T) hsub (fun e _ hn => ?_)).symm
  cases hs : sepB p q e with
  | false => rfl
  | true => exact absurd (walk_crosses_sep hw hs) hn

end FTree

end LocalStar
end
