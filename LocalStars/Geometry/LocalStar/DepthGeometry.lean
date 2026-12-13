module

public import LocalStar.DepthBoundary
public import LocalStar.GreenKernel

@[expose] public section

/-!
# Part IV — finite depth-boundary geometry: LCA structure, ultrametric, Gram forms, affine rank

Words grow at the head (`v_c = c :: v`); ancestors are **tails**.  For words `u, v` an *LCA
decomposition* is `u = a ++ m`, `v = a' ++ m` with `Diverge a a'` (`DivergeAt`); `m` is the lowest
common ancestor.

**LCA structure (uniform).**
* `lca_exists` — every pair of finite words has an LCA decomposition (root and equal vertices
  included: `lca_self`, `lca_root`);
* `lca_unique` — the decomposition is unique;
* `lca_greatest` — every common ancestor is an ancestor of the LCA;
* `lca_three` — for three words, `depth LCA(u,w) ≥ min(depth LCA(u,v), depth LCA(v,w))`
  (stated as a disjunction).

**Ultrametric** (`bdR`: measured effective resistance in a finite addressed subtree `T`, with
`bdR(u,u) = 0`).  For terminals of `T` at one common depth `n`:
`bdR(u,v) = 2(n − depth LCA(u,v))` uniformly, including `u = v` (`bdR_formula`); nonnegativity,
symmetry, separation (`bdR_nonneg`, `bdR_symm`, `bdR_eq_zero_iff`), and the **ultrametric
inequality** `bdR(u,w) ≤ max(bdR(u,v), bdR(v,w))` (`bdR_ultrametric`).  No claim is made for
terminals of different depths.

**Gram forms.**
* Root-referenced polarization `G(u,v) = (R(o,u) + R(o,v) − R(u,v))/2` (`gramRoot`):
  `G(u,v) = depth LCA(u,v)` (`gramRoot_lca`); diagonal `n`, off-diagonal `≤ n − 1`
  (`gramRoot_diag`, `gramRoot_offdiag_lt`).
* Polarization relative to a selected terminal `w₀` (`gramRef`): an explicitly different matrix
  (`gramRef_formula`).
* Edge-coordinate realization `x_u = 1_{nonroot ancestors of u}` (`ecoord`): its Gram is again
  `depth LCA` (`gcoord_lca`), so it realizes the root-referenced Gram; the resistance is the squared
  coordinate distance.

**Rank and affine dimension.**  For a duplicate-free list `B` of `N` terminals of common depth
`n ≥ 1`: the edge coordinates are linearly independent (`ecoord_indep`, via the distinct
terminal edges), the root Gram is positive definite with zero kernel, hence rank `N`
(`gram_quad_eq`, `gram_pos_def`), and the points are affinely independent, so the affine
dimension is `N − 1` (`affine_indep`).  For `n = 0` (the root alone) affine independence holds
trivially (`affine_indep` covers it).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

/-! ## LCA decompositions -/

/-- An LCA decomposition `u = a ++ m`, `v = a' ++ m`, `Diverge a a'`. -/
structure DivergeAt (u v a a' m : Word (Child b)) : Prop where
  left : u = appL a m
  right : v = appL a' m
  div : Diverge a a'

theorem diverge_cons {a a' : Word (Child b)} (c : Child b) (hd : Diverge a a') (ha : a ≠ []) :
    Diverge (c :: a) a' := by
  intro x x' l h1 h2
  cases x with
  | nil =>
    exfalso
    have e1 : c :: a = l := h1
    have e2 : a' = appL (appL x' [c]) a := by rw [h2, ← e1, appL_assoc]; rfl
    exact ha (hd [] (appL x' [c]) a rfl e2)
  | cons y x0 =>
    exact hd x0 x' l (List.cons.inj h1).2 h2

theorem diverge_sym {a a' : Word (Child b)} (hd : Diverge a a') : Diverge a' a :=
  fun x x' l h1 h2 => hd x' x l h2 h1

theorem diverge_tail {c : Child b} {a a' : Word (Child b)} (hd : Diverge (c :: a) a') :
    Diverge a a' := fun x x' l h1 h2 => hd (c :: x) x' l (by rw [h1]; rfl) h2

/-- Decision whether a word ends with the symbol `c`. -/
theorem ends_dec (c : Child b) : (a : Word (Child b)) →
    (∃ x, a = appL x [c]) ∨ (∀ x, a ≠ appL x [c])
  | [] => Or.inr fun x h => nomatch appL_eq_nil h.symm
  | d :: a => by
    cases ends_dec c a with
    | inl h =>
      obtain ⟨x, hx⟩ := h
      exact Or.inl ⟨d :: x, by rw [hx]; rfl⟩
    | inr h =>
      cases a with
      | nil =>
        cases Child.decEq d c with
        | isTrue e => exact Or.inl ⟨[], by rw [e]; rfl⟩
        | isFalse n =>
          refine Or.inr fun x hx => ?_
          cases x with
          | nil => exact n (List.cons.inj hx).1
          | cons y x0 => exact nomatch appL_eq_nil (List.cons.inj hx).2.symm
      | cons d' a0 =>
        refine Or.inr fun x hx => ?_
        cases x with
        | nil => exact nomatch (List.cons.inj hx).2
        | cons y x0 => exact h x0 (List.cons.inj hx).2

/-- **Existence of the lowest common ancestor** for arbitrary finite words. -/
theorem lca_exists : (u v : Word (Child b)) → ∃ a a' m, DivergeAt u v a a' m
  | [], v => ⟨[], v, [], ⟨rfl, (appL_nil v).symm, diverge_nil_left v⟩⟩
  | c :: u, v => by
    obtain ⟨a, a', m, hu, hv, hd⟩ := lca_exists u v
    cases a with
    | cons d a0 =>
      exact ⟨c :: d :: a0, a', m, ⟨by rw [hu]; rfl, hv, diverge_cons c hd (fun e => nomatch e)⟩⟩
    | nil =>
      have hum : u = m := hu
      cases ends_dec c a' with
      | inl h =>
        obtain ⟨x, hx⟩ := h
        refine ⟨[], x, c :: u, ⟨rfl, ?_, diverge_nil_left x⟩⟩
        rw [hv, hx, appL_assoc, hum]
        rfl
      | inr h =>
        refine ⟨[c], a', u, ⟨rfl, by rw [hv, hum], ?_⟩⟩
        intro x x' l h1 h2
        cases x with
        | nil =>
          have e : l = [c] := h1.symm
          rw [e] at h2
          exact absurd h2 (h x')
        | cons y x0 => exact appL_eq_nil (List.cons.inj h1).2.symm

/-- **Uniqueness** of the LCA decomposition. -/
theorem lca_unique {u v a a' m a2 a2' m2 : Word (Child b)} (h1 : DivergeAt u v a a' m)
    (h2 : DivergeAt u v a2 a2' m2) : m = m2 ∧ a = a2 ∧ a' = a2' := by
  have eu : appL a m = appL a2 m2 := h1.left.symm.trans h2.left
  have ev : appL a' m = appL a2' m2 := h1.right.symm.trans h2.right
  cases appL_split a a2 eu with
  | inl h =>
    obtain ⟨k, hk⟩ := h
    have ea : a2 = appL a k := appL_cancel_right _ _ (by rw [← eu, hk, appL_assoc])
    have ea' : a2' = appL a' k := appL_cancel_right _ _ (by rw [← ev, hk, appL_assoc])
    have hk0 := h2.div a a' k ea ea'
    rw [hk0] at hk ea ea'
    rw [appL_nil] at ea ea'
    exact ⟨hk, ea.symm, ea'.symm⟩
  | inr h =>
    obtain ⟨k, hk⟩ := h
    have ea : a = appL a2 k := appL_cancel_right _ _ (by rw [eu, hk, appL_assoc])
    have ea' : a' = appL a2' k := appL_cancel_right _ _ (by rw [ev, hk, appL_assoc])
    have hk0 := h1.div a2 a2' k ea ea'
    rw [hk0] at hk ea ea'
    rw [appL_nil] at ea ea'
    exact ⟨hk.symm, ea, ea'⟩

/-- **Greatest common ancestor**: every common tail of `u` and `v` is a tail of the LCA. -/
theorem lca_greatest {u v a a' m x x' l : Word (Child b)} (h : DivergeAt u v a a' m)
    (hxu : u = appL x l) (hxv : v = appL x' l) : ∃ k, m = appL k l := by
  cases appL_split a x (h.left.symm.trans hxu) with
  | inl hk => exact hk
  | inr hk =>
    obtain ⟨k, hk⟩ := hk
    have ea : a = appL x k := appL_cancel_right _ _ (by rw [← h.left, hxu, hk, appL_assoc])
    have ea' : a' = appL x' k := appL_cancel_right _ _ (by rw [← h.right, hxv, hk, appL_assoc])
    have hk0 := h.div x x' k ea ea'
    rw [hk0] at hk
    exact ⟨[], hk.symm⟩

/-- Equal vertices: `LCA(u, u) = u`. -/
theorem lca_self (u : Word (Child b)) : DivergeAt u u [] [] u := ⟨rfl, rfl, diverge_nil_left []⟩

/-- The root: `LCA(root, u) = root`. -/
theorem lca_root (u : Word (Child b)) : DivergeAt [] u [] u [] :=
  ⟨rfl, (appL_nil u).symm, diverge_nil_left u⟩

theorem lca_symm {u v a a' m : Word (Child b)} (h : DivergeAt u v a a' m) : DivergeAt v u a' a m :=
  ⟨h.right, h.left, diverge_sym h.div⟩

theorem depthQ_nonneg (w : Word (Child b)) : 𝟘 ≤ depthQ w :=
  sumL_nonneg fun _ _ => zero_le_one

theorem depthQ_le_appL (k l : Word (Child b)) : depthQ l ≤ depthQ (appL k l) := by
  rw [depthQ_appL]
  have h := add_le_add_right (depthQ l) (depthQ_nonneg k)
  rw [zero_add] at h
  exact h

theorem depthQ_eq_zero {w : Word (Child b)} (h : depthQ w = 𝟘) : w = [] := by
  cases w with
  | nil => rfl
  | cons c w =>
    exfalso
    rw [depthQ_cons] at h
    have h1 := add_le_add_left 𝟙 (depthQ_nonneg w)
    rw [h, add_zero] at h1
    exact not_lt_of_le h1 zero_lt_one

/-- **Three-word comparability**: `depth LCA(u,w) ≥ min(depth LCA(u,v), depth LCA(v,w))`. -/
theorem lca_three {u v w a1 a1' m1 a2 a2' m2 a3 a3' m3 : Word (Child b)}
    (h1 : DivergeAt u v a1 a1' m1) (h2 : DivergeAt v w a2 a2' m2) (h3 : DivergeAt u w a3 a3' m3) :
    depthQ m1 ≤ depthQ m3 ∨ depthQ m2 ≤ depthQ m3 := by
  cases appL_split a1' a2 (h1.right.symm.trans h2.left) with
  | inl hk =>
    obtain ⟨k, hk⟩ := hk
    -- `m1 = k ++ m2`: `m2` is a common ancestor of `u` and `w`
    obtain ⟨k3, hk3⟩ := lca_greatest h3 (x := appL a1 k) (x' := a2') (l := m2)
      (by rw [h1.left, hk, appL_assoc]) h2.right
    refine Or.inr ?_
    rw [hk3]
    exact depthQ_le_appL k3 m2
  | inr hk =>
    obtain ⟨k, hk⟩ := hk
    obtain ⟨k3, hk3⟩ := lca_greatest h3 (x := a1) (x' := appL a2' k) (l := m1) h1.left
      (by rw [h2.right, hk, appL_assoc])
    refine Or.inl ?_
    rw [hk3]
    exact depthQ_le_appL k3 m1

/-- For equal-depth words with distinct values, the LCA is strictly higher. -/
theorem lca_depth_lt {u v a a' m : Word (Child b)} (h : DivergeAt u v a a' m)
    (hdep : depthQ u = depthQ v) (huv : u ≠ v) : depthQ m + 𝟙 ≤ depthQ u := by
  cases a with
  | nil =>
    exfalso
    have hu : u = m := h.left
    have e := hdep
    rw [hu, h.right, depthQ_appL] at e
    have e2 : depthQ a' = 𝟘 := by
      have e3 : 𝟘 + depthQ m = depthQ a' + depthQ m := by rw [zero_add]; exact e
      exact (add_right_cancel e3).symm
    rw [depthQ_eq_zero e2] at h
    exact huv (h.left.trans h.right.symm)
  | cons c a0 =>
    have e : depthQ m + 𝟙 + depthQ a0 = 𝟙 + depthQ a0 + depthQ m := by
      rw [add_comm (depthQ m) 𝟙, add_assoc, add_comm (depthQ m), ← add_assoc]
    rw [h.left, depthQ_appL, depthQ_cons, ← e]
    exact le_add_of_nonneg_right (depthQ_nonneg a0)

/-! ## The depth-boundary resistance and the ultrametric -/

/-- Measured effective resistance on terminals of `T`, with `bdR(u, u) = 0`. -/
def bdR (T : FTree b) (u v : Word (Child b)) : QStar :=
  match decEq u v with
  | isTrue _ => 𝟘
  | isFalse _ => effR T u v

theorem bdR_self (T : FTree b) (u : Word (Child b)) : bdR T u u = 𝟘 := by
  unfold bdR
  cases decEq u u with
  | isTrue _ => rfl
  | isFalse n => exact absurd rfl n

theorem bdR_ne (T : FTree b) {u v : Word (Child b)} (h : u ≠ v) : bdR T u v = effR T u v := by
  unfold bdR
  cases decEq u v with
  | isTrue e => exact absurd e h
  | isFalse _ => rfl

/-- **Uniform equal-depth formula**: `bdR(u, v) = 2 (n − depth LCA(u, v))`, `u = v` included. -/
theorem bdR_formula (T : FTree b) {u v a a' m : Word (Child b)} (hu : InL u T.verts)
    (hv : InL v T.verts) (hdep : depthQ u = depthQ v) (h : DivergeAt u v a a' m) :
    bdR T u v = (𝟙 + 𝟙) * (depthQ u + -depthQ m) := by
  cases decEq u v with
  | isTrue e =>
    rw [e, bdR_self]
    rw [e] at h
    have hm := (lca_unique h (lca_self v)).1
    rw [hm, add_neg_cancel, mul_zero]
  | isFalse n =>
    rw [bdR_ne T n]
    have hu' : InL (appL a m) T.verts := h.left ▸ hu
    have hv' : InL (appL a' m) T.verts := h.right ▸ hv
    have hne : appL a m ≠ appL a' m := fun e => n (h.left.trans (e.trans h.right.symm))
    have hd' : depthQ (appL a m) = depthQ (appL a' m) := by rw [← h.left, ← h.right]; exact hdep
    have e := effR_depth_boundary T hu' hv' hne h.div hd'
    rw [← h.left, ← h.right] at e
    exact e

theorem two_pos : (𝟘 : QStar) ≤ 𝟙 + 𝟙 := by
  have h := add_le_add (zero_le_one (K := QStar)) (zero_le_one (K := QStar))
  rw [add_zero] at h
  exact h

theorem bdR_nonneg (T : FTree b) {u v : Word (Child b)} (hu : InL u T.verts) (hv : InL v T.verts) :
    𝟘 ≤ bdR T u v := by
  cases decEq u v with
  | isTrue e => rw [e, bdR_self]; exact TOField.le_refl _
  | isFalse n => rw [bdR_ne T n]; exact le_of_lt (effR_pos T hu hv n)

theorem bdR_eq_zero_iff (T : FTree b) {u v : Word (Child b)} (hu : InL u T.verts)
    (hv : InL v T.verts) : bdR T u v = 𝟘 ↔ u = v := by
  constructor
  · intro h
    cases decEq u v with
    | isTrue e => exact e
    | isFalse n =>
      rw [bdR_ne T n] at h
      exact absurd h (ne_zero_of_pos (effR_pos T hu hv n))
  · intro e
    rw [e, bdR_self]

theorem bdR_symm (T : FTree b) {u v : Word (Child b)} (hu : InL u T.verts) (hv : InL v T.verts)
    (hdep : depthQ u = depthQ v) : bdR T u v = bdR T v u := by
  obtain ⟨a, a', m, h⟩ := lca_exists u v
  rw [bdR_formula T hu hv hdep h, bdR_formula T hv hu hdep.symm (lca_symm h), hdep]

theorem two_mul_sub_le {n d d' : QStar} (h : d ≤ d') :
    (𝟙 + 𝟙) * (n + -d') ≤ (𝟙 + 𝟙) * (n + -d) :=
  mul_le_mul_of_nonneg_left two_pos (add_le_add_left n (neg_le_neg h))

/-- **Ultrametric inequality** on a fixed-depth terminal set:
`bdR(u, w) ≤ max(bdR(u, v), bdR(v, w))` (as a disjunction). -/
theorem bdR_ultrametric (T : FTree b) {u v w : Word (Child b)} (hu : InL u T.verts)
    (hv : InL v T.verts) (hw : InL w T.verts) (huv : depthQ u = depthQ v)
    (hvw : depthQ v = depthQ w) :
    bdR T u w ≤ bdR T u v ∨ bdR T u w ≤ bdR T v w := by
  obtain ⟨a1, a1', m1, h1⟩ := lca_exists u v
  obtain ⟨a2, a2', m2, h2⟩ := lca_exists v w
  obtain ⟨a3, a3', m3, h3⟩ := lca_exists u w
  rw [bdR_formula T hu hw (huv.trans hvw) h3, bdR_formula T hu hv huv h1,
    bdR_formula T hv hw hvw h2, ← huv]
  cases lca_three h1 h2 h3 with
  | inl h => exact Or.inl (two_mul_sub_le h)
  | inr h => exact Or.inr (two_mul_sub_le h)

/-! ## Root-referenced and terminal-referenced Gram matrices -/

theorem bdR_root (T : FTree b) (hr : InL [] T.verts) {u : Word (Child b)} (hu : InL u T.verts) :
    bdR T [] u = depthQ u := by
  cases decEq ([] : Word (Child b)) u with
  | isTrue e => rw [← e, bdR_self]; rfl
  | isFalse n =>
    rw [bdR_ne T n]
    have hu' : InL (appL u []) T.verts := by rw [appL_nil u]; exact hu
    have e : effR T [] u = depthQ ([] : Word (Child b)) + depthQ u := by
      have e0 := effR_lca T (a := []) (a' := u) (m := []) hr hu' (by rw [appL_nil u]; exact n)
        (diverge_nil_left u)
      rw [appL_nil u] at e0
      exact e0
    rw [e]
    exact zero_add _

/-- Root-referenced resistance polarization `G(u, v) = (R(o,u) + R(o,v) − R(u,v)) / 2`. -/
def gramRoot (T : FTree b) (u v : Word (Child b)) : QStar :=
  inv (𝟙 + 𝟙) * (bdR T [] u + bdR T [] v + -bdR T u v)

theorem half_double (d : QStar) : inv (𝟙 + 𝟙) * (d + d) = d := by
  rw [← two_mul' d, ← mul_assoc, inv_mul_self two_ne_zero', one_mul]

theorem polar_alg (n m : QStar) : n + n + -((𝟙 + 𝟙) * (n + -m)) = m + m := by
  rw [two_mul', neg_add, add_add_add_comm, neg_sub_eq, add_comm n (m + -n), sub_add_cancel']

/-- **Root-referenced Gram = depth of the LCA** (equal-depth terminals). -/
theorem gramRoot_lca (T : FTree b) (hr : InL [] T.verts) {u v a a' m : Word (Child b)}
    (hu : InL u T.verts) (hv : InL v T.verts) (hdep : depthQ u = depthQ v)
    (h : DivergeAt u v a a' m) : gramRoot T u v = depthQ m := by
  unfold gramRoot
  rw [bdR_root T hr hu, bdR_root T hr hv, bdR_formula T hu hv hdep h, ← hdep, polar_alg,
    half_double]

/-- Diagonal entries: `G(u, u) = n`. -/
theorem gramRoot_diag (T : FTree b) (hr : InL [] T.verts) {u : Word (Child b)} (hu : InL u T.verts) :
    gramRoot T u u = depthQ u :=
  gramRoot_lca T hr hu hu rfl (lca_self u)

/-- Off-diagonal entries: `G(u, v) = depth LCA ≤ n − 1` for distinct equal-depth terminals. -/
theorem gramRoot_offdiag_lt (T : FTree b) (hr : InL [] T.verts) {u v a a' m : Word (Child b)}
    (hu : InL u T.verts) (hv : InL v T.verts) (hdep : depthQ u = depthQ v)
    (h : DivergeAt u v a a' m) (huv : u ≠ v) : gramRoot T u v + 𝟙 ≤ depthQ u := by
  rw [gramRoot_lca T hr hu hv hdep h]
  exact lca_depth_lt h hdep huv

/-- Polarization relative to a selected terminal `w₀` (a different construction). -/
def gramRef (T : FTree b) (w0 u v : Word (Child b)) : QStar :=
  inv (𝟙 + 𝟙) * (bdR T w0 u + bdR T w0 v + -bdR T u v)

theorem half_two_mul (x : QStar) : inv (𝟙 + 𝟙) * ((𝟙 + 𝟙) * x) = x := by
  rw [← mul_assoc, inv_mul_self two_ne_zero', one_mul]

/-- **Terminal-referenced Gram**: `G_{w₀}(u,v) = (n − d(w₀,u)) + (n − d(w₀,v)) − (n − d(u,v))`,
with `d = depth LCA`; in particular `G_{w₀}(w₀, ·) = 0`, so it is singular on any boundary
containing `w₀`, unlike the root Gram. -/
theorem gramRef_formula (T : FTree b) {w0 u v a1 a1' m1 a2 a2' m2 a3 a3' m3 : Word (Child b)}
    (h0 : InL w0 T.verts) (hu : InL u T.verts) (hv : InL v T.verts) (h0u : depthQ w0 = depthQ u)
    (h0v : depthQ w0 = depthQ v) (h1 : DivergeAt w0 u a1 a1' m1) (h2 : DivergeAt w0 v a2 a2' m2)
    (h3 : DivergeAt u v a3 a3' m3) :
    gramRef T w0 u v = depthQ w0 + -depthQ m1 + (depthQ w0 + -depthQ m2) + -(depthQ w0 + -depthQ m3) := by
  unfold gramRef
  rw [bdR_formula T h0 hu h0u h1, bdR_formula T h0 hv h0v h2,
    bdR_formula T hu hv (h0u.symm.trans h0v) h3, ← h0u, ← mul_neg, ← left_distrib, ← left_distrib,
    half_two_mul]

theorem gramRef_base_zero (T : FTree b) (w0 v : Word (Child b)) : gramRef T w0 w0 v = 𝟘 := by
  unfold gramRef
  rw [bdR_self, zero_add, add_neg_cancel, mul_zero]


/-! ## Edge-coordinate realization -/

/-- The nonroot ancestors-or-self of `u` (the root path, each edge named by its child endpoint). -/
def sufs : Word (Child b) → List (Word (Child b))
  | [] => []
  | c :: u => (c :: u) :: sufs u

theorem mem_sufs (e : Word (Child b)) : (u : Word (Child b)) →
    (InL e (sufs u) ↔ e ≠ [] ∧ ∃ k, u = appL k e)
  | [] => ⟨fun h => h.elim, fun ⟨hne, k, hk⟩ => hne (appL_eq_nil hk.symm)⟩
  | c :: u => by
    have ih := mem_sufs e u
    constructor
    · intro h
      cases h with
      | inl he => exact ⟨by rw [he]; exact (fun h' => nomatch h'), [], he.symm⟩
      | inr h =>
        obtain ⟨hne, k, hk⟩ := ih.mp h
        exact ⟨hne, c :: k, by rw [hk]; rfl⟩
    · intro ⟨hne, k, hk⟩
      cases k with
      | nil => exact Or.inl hk.symm
      | cons y k0 => exact Or.inr (ih.mpr ⟨hne, k0, (List.cons.inj hk).2⟩)

theorem nodup_sufs : (u : Word (Child b)) → NodupL (sufs u)
  | [] => trivial
  | c :: u => ⟨fun h => by
      obtain ⟨_, k, hk⟩ := (mem_sufs (c :: u) u).mp h
      exact appL_cons_ne k c u hk.symm, nodup_sufs u⟩

theorem sum_sufs_one : (u : Word (Child b)) → sumL (sufs u) (fun _ => (𝟙 : QStar)) = depthQ u
  | [] => rfl
  | c :: u => by
    show 𝟙 + sumL (sufs u) (fun _ => (𝟙 : QStar)) = 𝟙 + depthQ u
    rw [sum_sufs_one u]

/-- Edge coordinates: `x_u(e) = 1` iff `e` is a nonroot ancestor-or-self of `u`. -/
def ecoord (u e : Word (Child b)) : QStar := ind (memB e (sufs u))

theorem ecoord_mem {u e : Word (Child b)} (h : InL e (sufs u)) : ecoord u e = 𝟙 := by
  unfold ecoord
  rw [memB_true h]
  rfl

theorem ecoord_not_mem {u e : Word (Child b)} (h : ¬ InL e (sufs u)) : ecoord u e = 𝟘 := by
  unfold ecoord
  rw [memB_false h]
  rfl

/-- The coordinate Gram `⟨x_u, x_v⟩ = Σ_{e ∈ root path of u} x_v(e)`. -/
def gcoord (u v : Word (Child b)) : QStar := sumL (sufs u) (fun e => ecoord v e)

theorem gcoord_aux (a' m : Word (Child b)) : (a : Word (Child b)) → Diverge a a' →
    sumL (sufs (appL a m)) (fun e => ecoord (appL a' m) e) = depthQ m
  | [], _ => by
    show sumL (sufs m) (fun e => ecoord (appL a' m) e) = depthQ m
    rw [← sum_sufs_one m]
    refine sumL_congr fun e he => ecoord_mem ?_
    obtain ⟨hne, k, hk⟩ := (mem_sufs e m).mp he
    exact (mem_sufs e _).mpr ⟨hne, appL a' k, by rw [hk, appL_assoc]⟩
  | c :: a0, hd => by
    show ecoord (appL a' m) (c :: appL a0 m) + sumL (sufs (appL a0 m)) (fun e => ecoord (appL a' m) e) =
      depthQ m
    rw [gcoord_aux a' m a0 (diverge_tail hd), ecoord_not_mem, zero_add]
    intro h
    obtain ⟨_, k, hk⟩ := (mem_sufs _ _).mp h
    have e : a' = appL k (c :: a0) := appL_cancel_right _ _ (by
      rw [hk, appL_assoc]
      rfl)
    exact nomatch hd [] k (c :: a0) rfl e

/-- **The edge-coordinate Gram is the depth of the LCA.** -/
theorem gcoord_lca {u v a a' m : Word (Child b)} (h : DivergeAt u v a a' m) :
    gcoord u v = depthQ m := by
  unfold gcoord
  rw [h.left, h.right]
  exact gcoord_aux a' m a h.div

/-- **The edge-coordinate realization realizes the root-referenced resistance Gram.** -/
theorem gramRoot_eq_gcoord (T : FTree b) (hr : InL [] T.verts) {u v : Word (Child b)}
    (hu : InL u T.verts) (hv : InL v T.verts) (hdep : depthQ u = depthQ v) :
    gramRoot T u v = gcoord u v := by
  obtain ⟨a, a', m, h⟩ := lca_exists u v
  rw [gramRoot_lca T hr hu hv hdep h, gcoord_lca h]

/-- **The resistance is the squared distance of the edge coordinates**:
`bdR(u, v) = ⟨x_u,x_u⟩ + ⟨x_v,x_v⟩ − 2⟨x_u,x_v⟩` for equal-depth terminals of `T`. -/
theorem bdR_eq_coord_dist (T : FTree b) {u v : Word (Child b)} (hu : InL u T.verts)
    (hv : InL v T.verts) (hdep : depthQ u = depthQ v) :
    bdR T u v = gcoord u u + gcoord v v + -((𝟙 + 𝟙) * gcoord u v) := by
  obtain ⟨a, a', m, h⟩ := lca_exists u v
  rw [bdR_formula T hu hv hdep h, gcoord_lca (lca_self u), gcoord_lca (lca_self v), gcoord_lca h,
    ← hdep, two_mul', two_mul', neg_add, add_add_add_comm]

/-! ## Linear independence via the distinct terminal edges -/

theorem ecoord_self {u w : Word (Child b)} (hdep : depthQ u = depthQ w) (hw : w ≠ []) :
    ecoord u w = pt w u := by
  cases decEq u w with
  | isTrue e => rw [e, pt_self]; exact ecoord_mem ((mem_sufs w w).mpr ⟨hw, [], rfl⟩)
  | isFalse n =>
    rw [pt_ne n]
    refine ecoord_not_mem fun h => n ?_
    obtain ⟨_, k, hk⟩ := (mem_sufs w u).mp h
    have e : depthQ k + depthQ w = 𝟘 + depthQ w := by
      rw [zero_add, ← depthQ_appL, ← hk, hdep]
    rw [hk, depthQ_eq_zero (add_right_cancel e)]
    rfl

/-- **Linear independence of the edge coordinates** of distinct nonroot terminals of one depth:
the terminal edge of `u` belongs to the root path of `u` only. -/
theorem ecoord_indep {B : List (Word (Child b))} (hB : NodupL B) {n : QStar}
    (hdep : ∀ u, InL u B → depthQ u = n) (hne : ∀ u, InL u B → u ≠ [])
    (lam : Word (Child b) → QStar) (h : ∀ e, sumL B (fun u => lam u * ecoord u e) = 𝟘) :
    ∀ u, InL u B → lam u = 𝟘 := by
  intro u0 h0
  have e := h u0
  rw [sumL_congr (fun u hu => by
    rw [ecoord_self ((hdep u hu).trans (hdep u0 h0).symm) (hne u0 h0)])] at e
  rw [← e]
  exact (sumL_mul_pt hB h0 lam).symm

/-! ## Positive definiteness and rank of the root Gram -/

/-- The finite edge carrier spanned by the root paths of `B`. -/
def edgeCarrier (B : List (Word (Child b))) : List (Word (Child b)) := Green.nubL (bindL sufs B)

theorem mem_edgeCarrier {B : List (Word (Child b))} {u e : Word (Child b)} (hu : InL u B)
    (he : InL e (sufs u)) : InL e (edgeCarrier B) :=
  (Green.mem_nubL e _).mpr ((inL_bindL_iff sufs B e).mpr ⟨u, hu, he⟩)

theorem gcoord_eq_carrier {B : List (Word (Child b))} {u : Word (Child b)} (hu : InL u B)
    (v : Word (Child b)) :
    gcoord u v = sumL (edgeCarrier B) (fun e => ecoord u e * ecoord v e) := by
  unfold gcoord
  rw [sumL_congr (g := fun e => ecoord u e * ecoord v e) (fun e he => by
    show ecoord v e = ecoord u e * ecoord v e
    rw [ecoord_mem he, one_mul])]
  exact sumL_sub_carrier (nodup_sufs u) (Green.nodup_nubL _) (fun e he => mem_edgeCarrier hu he)
    (fun e _ hn => by rw [ecoord_not_mem hn, zero_mul])

/-- The quadratic form of a Gram kernel on the list `B`. -/
def quadForm (B : List (Word (Child b))) (G : Word (Child b) → Word (Child b) → QStar)
    (lam : Word (Child b) → QStar) : QStar :=
  sumL B (fun u => sumL B (fun v => lam u * lam v * G u v))

/-- `Σ_e (Σ_u λ_u x_u(e))`. -/
def ecomb (B : List (Word (Child b))) (lam : Word (Child b) → QStar) (e : Word (Child b)) : QStar :=
  sumL B (fun u => lam u * ecoord u e)

/-- **Sum-of-squares identity**: `Σ_{u,v} λ_u λ_v ⟨x_u, x_v⟩ = Σ_e (Σ_u λ_u x_u(e))²`. -/
theorem gram_quad_eq (B : List (Word (Child b))) (lam : Word (Child b) → QStar) :
    quadForm B gcoord lam = sumL (edgeCarrier B) (fun e => ecomb B lam e * ecomb B lam e) := by
  unfold quadForm ecomb
  have step : ∀ u, InL u B → sumL B (fun v => lam u * lam v * gcoord u v) =
      sumL (edgeCarrier B) (fun e => lam u * ecoord u e * sumL B (fun v => lam v * ecoord v e)) := by
    intro u hu
    rw [sumL_congr (fun v _ => by rw [gcoord_eq_carrier hu v, ← sumL_mul_left]), sumL_swap]
    refine sumL_congr fun e _ => ?_
    rw [← sumL_mul_left]
    refine sumL_congr fun v _ => ?_
    rw [mul_mul_mul_comm]
  rw [sumL_congr step, sumL_swap]
  exact sumL_congr fun e _ => by rw [sumL_mul_right]

theorem ecomb_outside {B : List (Word (Child b))} {e : Word (Child b)} (he : ¬ InL e (edgeCarrier B))
    (lam : Word (Child b) → QStar) : ecomb B lam e = 𝟘 :=
  sumL_eq_zero fun u hu => by
    rw [ecoord_not_mem (fun h => he (mem_edgeCarrier hu h)), mul_zero]

/-- **Positive definiteness of the edge-coordinate (= root) Gram** on `N` distinct nonroot terminals
of one depth: the form is nonnegative and vanishes only at `λ = 0`.  Hence the `N × N` Gram is
nondegenerate, its kernel is zero and its rank is `N`. -/
theorem gram_pos_def {B : List (Word (Child b))} (hB : NodupL B) {n : QStar}
    (hdep : ∀ u, InL u B → depthQ u = n) (hne : ∀ u, InL u B → u ≠ []) (lam : Word (Child b) → QStar) :
    𝟘 ≤ quadForm B gcoord lam ∧ (quadForm B gcoord lam = 𝟘 → ∀ u, InL u B → lam u = 𝟘) := by
  rw [gram_quad_eq]
  refine ⟨sumL_nonneg fun e _ => mul_self_nonneg _, fun h => ?_⟩
  have hz := sumL_eq_zero_nonneg (fun e _ => mul_self_nonneg (ecomb B lam e)) h
  refine ecoord_indep hB hdep hne lam fun e => ?_
  show ecomb B lam e = 𝟘
  cases hm : memB e (edgeCarrier B) with
  | true => exact eq_zero_of_mul_self_eq_zero (hz e ((memB_iff _ _).mp hm))
  | false => exact ecomb_outside ((memB_false_iff _ _).mp hm) lam

/-- **Trivial kernel** of the root Gram matrix on such a boundary. -/
theorem gram_kernel_trivial {B : List (Word (Child b))} (hB : NodupL B) {n : QStar}
    (hdep : ∀ u, InL u B → depthQ u = n) (hne : ∀ u, InL u B → u ≠ []) (lam : Word (Child b) → QStar)
    (hk : ∀ u, InL u B → sumL B (fun v => gcoord u v * lam v) = 𝟘) : ∀ u, InL u B → lam u = 𝟘 := by
  refine (gram_pos_def hB hdep hne lam).2 ?_
  unfold quadForm
  refine sumL_eq_zero fun u hu => ?_
  rw [sumL_congr (g := fun v => lam u * (gcoord u v * lam v)) (fun v _ => by
    rw [mul_right_comm, mul_assoc]), sumL_mul_left, hk u hu, mul_zero]

/-- The same statements for the measured root-referenced resistance Gram `gramRoot` in any finite
addressed subtree containing the root and the terminals. -/
theorem gramRoot_pos_def (T : FTree b) (hr : InL [] T.verts) {B : List (Word (Child b))}
    (hB : NodupL B) (hT : ∀ u, InL u B → InL u T.verts) {n : QStar}
    (hdep : ∀ u, InL u B → depthQ u = n) (hne : ∀ u, InL u B → u ≠ []) (lam : Word (Child b) → QStar) :
    𝟘 ≤ quadForm B (gramRoot T) lam ∧
      (quadForm B (gramRoot T) lam = 𝟘 → ∀ u, InL u B → lam u = 𝟘) := by
  have e : quadForm B (gramRoot T) lam = quadForm B gcoord lam :=
    sumL_congr fun u hu => sumL_congr fun v hv => by
      rw [gramRoot_eq_gcoord T hr (hT u hu) (hT v hv) ((hdep u hu).trans (hdep v hv).symm)]
  rw [e]
  exact gram_pos_def hB hdep hne lam

/-! ## Affine dimension -/

/-- **Affine independence** of the edge-coordinate points of a duplicate-free equal-depth terminal
list (`N` points ⇒ affine dimension `N − 1`); the root-only boundary (`n = 0`) is included. -/
theorem affine_indep {B : List (Word (Child b))} (hB : NodupL B) {n : QStar}
    (hdep : ∀ u, InL u B → depthQ u = n) (lam : Word (Child b) → QStar)
    (hsum : sumL B lam = 𝟘) (h : ∀ e, sumL B (fun u => lam u * ecoord u e) = 𝟘) :
    ∀ u, InL u B → lam u = 𝟘 := by
  cases hm : memB [] B with
  | false =>
    refine ecoord_indep hB hdep (fun u hu e => ?_) lam h
    rw [e] at hu
    exact (memB_false_iff _ _).mp hm hu
  | true =>
    have h0 : InL [] B := (memB_iff _ _).mp hm
    have hall : ∀ u, InL u B → u = [] := fun u hu =>
      depthQ_eq_zero ((hdep u hu).trans (hdep [] h0).symm)
    have e : sumL B lam = lam [] := by
      rw [← sumL_pt_mem hB h0 lam]
      exact sumL_congr fun u hu => by rw [hall u hu, pt_self, one_mul]
    intro u hu
    rw [hall u hu, ← e, hsum]

/-- The difference vectors `x_u − x_{u₀}` (`u ≠ u₀`) are linearly independent: a relation
`Σ_{u ≠ u₀} μ_u (x_u − x_{u₀}) = 0` is an affine relation with coefficients `μ_u` and
`−Σ μ_u` at `u₀`. -/
theorem affine_diff_indep {B : List (Word (Child b))} (hB : NodupL B) {n : QStar}
    (hdep : ∀ u, InL u B → depthQ u = n) {u0 : Word (Child b)} (h0 : InL u0 B)
    (mu : Word (Child b) → QStar) (hmu0 : mu u0 = 𝟘)
    (h : ∀ e, sumL B (fun u => mu u * (ecoord u e + -ecoord u0 e)) = 𝟘) :
    ∀ u, InL u B → mu u = 𝟘 := by
  let lam : Word (Child b) → QStar := fun u => mu u + -(pt u0 u * sumL B mu)
  have hsum : sumL B lam = 𝟘 := by
    show sumL B (fun u => mu u + -(pt u0 u * sumL B mu)) = 𝟘
    rw [sumL_sub, sumL_congr (g := fun u => pt u0 u * sumL B (fun v => mu v)) (fun _ _ => rfl),
      sumL_pt_mem hB h0 (fun _ => sumL B mu), add_neg_cancel]
  have hrel : ∀ e, sumL B (fun u => lam u * ecoord u e) = 𝟘 := by
    intro e
    have e1 := h e
    rw [sumL_congr (fun u _ => mul_sub (mu u) (ecoord u e) (ecoord u0 e)), sumL_sub,
      sumL_mul_right] at e1
    show sumL B (fun u => (mu u + -(pt u0 u * sumL B mu)) * ecoord u e) = 𝟘
    rw [sumL_congr (fun u _ => sub_mul (mu u) (pt u0 u * sumL B mu) (ecoord u e)), sumL_sub]
    rw [sumL_congr (g := fun u => pt u0 u * (sumL B mu * ecoord u e)) (fun u _ => mul_assoc _ _ _),
      sumL_pt_mem hB h0 (fun u => sumL B mu * ecoord u e)]
    exact e1
  have hl := affine_indep hB hdep lam hsum hrel
  have hS : sumL B mu = 𝟘 := by
    have e2 := hl u0 h0
    show sumL B mu = 𝟘
    have e3 : mu u0 + -(pt u0 u0 * sumL B mu) = 𝟘 := e2
    rw [hmu0, zero_add, pt_self, one_mul] at e3
    rw [← neg_neg (sumL B mu), e3, neg_zero]
  intro u hu
  have e4 := hl u hu
  have e5 : mu u + -(pt u0 u * sumL B mu) = 𝟘 := e4
  rw [hS, mul_zero, neg_zero, add_zero] at e5
  exact e5

/-! ## Depth in `QStar` and the complete depth boundary -/

theorem depthQ_eq_natCast : (w : Word (Child b)) → depthQ w = natCast (Word.depth w)
  | [] => rfl
  | c :: w => by
    rw [depthQ_cons, depthQ_eq_natCast w]
    rfl

/-- **The complete depth-`n` boundary** `B_n = levelL b n`: its edge-coordinate points are affinely
independent, so its affine dimension is `|B_n| − 1`. -/
theorem levelL_affine_indep (n : TreeN) (lam : Word (Child b) → QStar)
    (hsum : sumL (Ground.levelL b n) lam = 𝟘)
    (h : ∀ e, sumL (Ground.levelL b n) (fun u => lam u * ecoord u e) = 𝟘) :
    ∀ u, InL u (Ground.levelL b n) → lam u = 𝟘 :=
  affine_indep (Ground.nodup_levelL n) (n := natCast n) (fun u hu => by
    rw [depthQ_eq_natCast, (Ground.mem_levelL n u).mp hu]) lam hsum h

end FTree

end LocalStar
end
