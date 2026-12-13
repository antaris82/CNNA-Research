module

public import LocalStar.Geometry
public import LocalStar.ResponseCoordGeometry
public import LocalStar.TwoStarSchur

@[expose] public section

/-!
# Task 20 — the two-star five-neighbour simplex and the induced clique

Two adjacent outward stars at `v` and `w = c :: v` (`TwoStar`, union carrier `UV b`, ambient
addresses `uembed v c`).  Eliminating the shared vertex `w` (`TwoStarSchur`, pivot `b + 1`) couples
its `b + 1` neighbours — the parent `v` (`UV.left`) and the children `d :: c :: v`
(`UV.right d`) — with induced pair conductance `1/(b+1)` (`clique_conductance`).  The induced
clique is an effective operator structure, not a set of primitive edges.

**Resistance geometry of the actual neighbour configuration** (S1–S8):
* `nbr_addr_distinct` — the `b + 1` neighbour addresses are distinct ambient words;
* `nbr_globalR` — every distinct pair has global resistance `2` (primitive distance two);
* `nbr_gram` — relative to the reference `v`, the Gram matrix on the `b` other neighbours is
  `G(d,e) = δ_de + 1`, i.e. `I_b + J_b`;
* `nbr_gram_pos` — `I_b + J_b` is positive definite;
* `nbr_dcoord_indep` — the `b` reference-relative edge-coordinate directions are linearly
  independent, so the `b + 1` neighbours are affinely independent with affine dimension `b`
  (four for `b = 4`: a regular four-simplex in the squared-distance / Gram sense).

**Induced clique versus complete terminal response** (§15):
* `K2_left_left`/`K2_block_ne_K3` — the principal block of `K₂` on the neighbours is **not** the
  free response: the parent row still carries the `b − 1` other leaves `UV.mid e` (`e ≠ c`) of `v`;
* `K3` — the further Schur reduction eliminating those pendant leaves; the eliminated block of
  `K₂` is the identity (`K2_block_identity`), so its inverse is itself;
* `pext_harmonic`, `pext_response` — harmonic extension across the pendant leaves, and the
  response of `K₂` to it is `K3` (validity of the reduction);
* `K3_eq_isolated` — on the neighbours, `K3` **equals** the center-eliminated response
  `I − J/(b+1)` of the isolated outward `(b+1)`-star (the effective `K_{b+1}` response), via the
  explicit relabelling `nbrLabel`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

open FTree

variable {b : TreeN}


/-! ## The neighbour configuration and its resistances -/

/-- **S1.** Distinct union vertices (in particular distinct neighbours of `w`) have distinct
ambient addresses. -/
theorem nbr_addr_distinct (v : Word (Child b)) (c : Child b) {x y : UV b} (h : x ≠ y) :
    uembed v c x ≠ uembed v c y := fun e => h (uembed_injective v c e)

/-- The parent `v` and a grandchild `d :: c :: v` are at resistance `2`. -/
theorem globalR_parent_grandchild (v : Word (Child b)) (c d : Child b) :
    globalR v (d :: c :: v) = 𝟙 + 𝟙 := by
  rw [globalR_lca (show DivergeAt v (d :: c :: v) [] [d, c] v from
    ⟨rfl, rfl, diverge_nil_left _⟩)]
  show (𝟘 : QStar) + (𝟙 + (𝟙 + 𝟘)) = 𝟙 + 𝟙
  rw [zero_add, add_zero]

/-- **S2.** Every two distinct neighbours of the shared vertex `w` have global resistance `2`. -/
theorem nbr_globalR (v : Word (Child b)) (c : Child b) {x y : UV b} (hx : IsNbr x) (hy : IsNbr y)
    (hxy : x ≠ y) : globalR (uembed v c x) (uembed v c y) = 𝟙 + 𝟙 := by
  cases x with
  | left =>
    cases y with
    | left => exact absurd rfl hxy
    | mid _ => exact hy.elim
    | right e => exact globalR_parent_grandchild v c e
  | mid _ => exact hx.elim
  | right d =>
    cases y with
    | left => rw [globalR_symm]; exact globalR_parent_grandchild v c d
    | mid _ => exact hy.elim
    | right e => exact globalR_siblings (c :: v) (fun h => hxy (by rw [h]))

/-- **S3.** Relative to the reference neighbour `v`, the Gram matrix of the other `b` neighbours
`d :: c :: v` is `G(d, e) = δ_de + 1`, i.e. `I_b + J_b` (diagonal `2`, off-diagonal `1`). -/
theorem nbr_gram (v : Word (Child b)) (c d e : Child b) :
    gramG v (d :: c :: v) (e :: c :: v) = delta e 𝟙 d + 𝟙 := by
  cases Child.decEq d e with
  | isTrue h => rw [h, gramG_diag, globalR_parent_grandchild, delta_self]
  | isFalse h =>
    unfold gramG
    rw [globalR_parent_grandchild, globalR_parent_grandchild, globalR_siblings (c :: v) h,
      add_sub_cancel_right, inv_mul_self two_ne_zero', delta_ne 𝟙 h, zero_add]

/-- The reference row and column vanish: `G_v(v, ·) = G_v(·, v) = 0`. -/
theorem nbr_gram_ref (v : Word (Child b)) (y : Word (Child b)) : gramG v v y = 𝟘 ∧ gramG v y v = 𝟘 :=
  ⟨gramG_ref_left v y, gramG_ref_right v y⟩

/-- **S4.** The neighbour reference Gram is positive definite on `Child b`-indexed coefficient
vectors: `Σ_{d,e} a_d G(d,e) a_e > 0` whenever some `a_{j₀} ≠ 0`. -/
theorem nbr_gram_pos (v : Word (Child b)) (c : Child b) (a : Child b → QStar) {j0 : Child b}
    (ha : a j0 ≠ 𝟘) :
    𝟘 < sumC b (fun d => a d * sumC b (fun e => gramG v (d :: c :: v) (e :: c :: v) * a e)) := by
  have h := quad_IJ_pos (fun _ => true) a (j0 := j0) rfl ha
  have e : sumC b (fun j => ind true * a j * sumC b (fun l => (delta j 𝟙 l + 𝟙) * (ind true * a l))) =
      sumC b (fun d => a d * sumC b (fun e => gramG v (d :: c :: v) (e :: c :: v) * a e)) :=
    sumC_congr fun d => by
      rw [ind_true, one_mul]
      refine congrArg (HMul.hMul _) (sumC_congr fun e => ?_)
      rw [one_mul, nbr_gram, delta_comm]
  rw [e] at h
  exact h

theorem ecoord_grandchild (v : Word (Child b)) (c d d0 : Child b) :
    ecoord (d :: c :: v) (d0 :: c :: v) = delta d0 𝟙 d := by
  cases Child.decEq d d0 with
  | isTrue h =>
    rw [h, delta_self]
    exact ecoord_mem ((mem_sufs _ _).mpr ⟨(fun h' => nomatch h'), [], rfl⟩)
  | isFalse h =>
    rw [delta_ne 𝟙 h]
    refine ecoord_not_mem fun hm => ?_
    obtain ⟨_, k, hk⟩ := (mem_sufs _ _).mp hm
    cases k with
    | nil => exact h (List.cons.inj hk).1
    | cons y k0 => exact appL_cons_ne k0 d0 (c :: v) (List.cons.inj hk).2.symm

theorem ecoord_parent_grandchild (v : Word (Child b)) (c d0 : Child b) :
    ecoord v (d0 :: c :: v) = 𝟘 := by
  refine ecoord_not_mem fun hm => ?_
  obtain ⟨_, k, hk⟩ := (mem_sufs _ _).mp hm
  exact appL_cons_ne (appL k [d0]) c v (by rw [appL_snoc]; exact hk.symm)

/-- **S5/S6.** The `b` edge-coordinate directions `x_{d::c::v} − x_v` relative to the reference
neighbour `v` are linearly independent: the `b + 1` neighbours of `w` are affinely independent,
and (with `dcoord_span`) their affine span has dimension exactly `b`. -/
theorem nbr_dcoord_indep (v : Word (Child b)) (c : Child b) (mu : Child b → QStar)
    (h : ∀ e, sumC b (fun d => mu d * dcoord v (d :: c :: v) e) = 𝟘) : ∀ d, mu d = 𝟘 := by
  intro d0
  have h1 := h (d0 :: c :: v)
  rw [sumC_congr (g := fun d => mu d * delta d0 𝟙 d) (fun d => by
    show mu d * (ecoord (d :: c :: v) (d0 :: c :: v) + -ecoord v (d0 :: c :: v)) = _
    rw [ecoord_grandchild, ecoord_parent_grandchild, neg_zero, add_zero]), sumC_mul_delta] at h1
  exact h1

/-! ## The induced clique is not yet the complete terminal response -/

/-- **The principal block of `K₂` on the neighbours differs from the free response** (for
`b ≠ 1`): the parent's diagonal entry is `b − 1/(b+1)`, because the other `b − 1` children
`UV.mid e` (`e ≠ c`) of `v` are still retained; the free `(b+1)`-terminal response has
`1 − 1/(b+1)` there (`K3_left_left`). -/
theorem K2_parent_diag (c : Child b) :
    K2 c UV.left UV.left = natCast b + -inv (natCast (K := QStar) (TreeN.succ b)) := by
  rw [K2_left_left, pivot_eq]

/-- The second-stage reduction: Schur elimination of the pendant leaves `UV.mid e` (`e ≠ c`)
from `K₂`; the eliminated block is the identity (`K2_block_identity`), so `K_MM⁻¹ = K_MM`.  The
mask `𝟙 − δ_ce` selects exactly `e ≠ c` (the shared vertex is already eliminated). -/
def K3 (c : Child b) (x y : UV b) : QStar :=
  K2 c x y + -sumC b (fun e => (𝟙 + -delta c 𝟙 e) * (K2 c x (UV.mid e) * K2 c (UV.mid e) y))

/-- The eliminated block of `K₂` (pendant leaves `UV.mid d`, `d ≠ c`) is the identity matrix. -/
theorem K2_block_identity {c d e : Child b} (hd : d ≠ c) :
    K2 c (UV.mid d) (UV.mid e) = delta e 𝟙 d := K2_mid_mid hd e

theorem K2_left_mid_all (c e : Child b) : K2 c UV.left (UV.mid e) = -(𝟙 + -delta c 𝟙 e) := by
  cases Child.decEq e c with
  | isTrue h =>
    rw [h, delta_self, add_neg_cancel, neg_zero]
    exact K2_col_shared c UV.left
  | isFalse h => rw [delta_ne 𝟙 h, neg_zero, add_zero]; exact K2_left_mid h

theorem K3_right_row (c d : Child b) (y : UV b) : K3 c (UV.right d) y = K2 c (UV.right d) y := by
  unfold K3
  rw [sumC_eq_zero (fun e => by rw [K2_right_mid, zero_mul, mul_zero]), neg_zero, add_zero]

theorem K3_right_col (c : Child b) (x : UV b) (d : Child b) :
    K3 c x (UV.right d) = K2 c x (UV.right d) := by
  unfold K3
  rw [sumC_eq_zero (fun e => by rw [K2_mid_right, mul_zero, mul_zero]), neg_zero, add_zero]

theorem sum_mask (c : Child b) :
    sumC b (fun e => (𝟙 : QStar) + -delta c 𝟙 e) = natCast (K := QStar) b + -𝟙 := by
  rw [sumC_sub, sumC_one]
  exact congrArg (fun z => natCast b + -z) (sumC_delta b c 𝟙)

theorem K3_left_left_eq (c : Child b) :
    K3 c UV.left UV.left = K2 c UV.left UV.left + -(natCast b + -𝟙) := by
  unfold K3
  rw [← sum_mask c]
  refine congrArg (fun z => K2 c UV.left UV.left + -z) (sumC_congr fun e => ?_)
  rw [K2_left_mid_all, K2_symm c (UV.mid e), K2_left_mid_all, neg_mul_neg']
  cases Child.decEq e c with
  | isTrue h => rw [h, delta_self, add_neg_cancel, zero_mul]
  | isFalse h => rw [delta_ne 𝟙 h, neg_zero, add_zero, one_mul, one_mul]

/-- After the pendant leaves are eliminated, the parent's diagonal entry is `1 − 1/(b+1)`. -/
theorem K3_left_left (c : Child b) :
    K3 c UV.left UV.left = 𝟙 + -inv (natCast (K := QStar) (TreeN.succ b)) := by
  rw [K3_left_left_eq, K2_parent_diag, neg_sub_eq]
  rw [add_comm (natCast (K := QStar) b) (-inv (natCast (K := QStar) (TreeN.succ b))), add_assoc,
    add_left_comm (natCast (K := QStar) b) 𝟙, add_neg_cancel, add_zero, add_comm]

/-- **Equality of induced off-diagonal clique coefficients does not give equality of the response
operators** (for `b ≠ 1`): the parent diagonal of `K₂` differs from that of the fully reduced `K3`,
although all off-diagonal neighbour entries agree (`K3_right_col`, `K3_right_row`). -/
theorem K2_block_ne_K3 (c : Child b) (hb : natCast (K := QStar) b ≠ 𝟙) :
    K2 c UV.left UV.left ≠ K3 c UV.left UV.left := by
  rw [K2_parent_diag, K3_left_left]
  exact fun h => hb (add_right_cancel h)

/-! ## Validity of the second-stage reduction: harmonic extension across the pendant leaves -/

/-- Extension of data on the retained vertices across the pendant leaves (value of the parent). -/
def pext (U : UV b → QStar) : UV b → QStar
  | UV.left => U UV.left
  | UV.mid _ => U UV.left
  | UV.right d => U (UV.right d)

/-- The extension is harmonic for `K₂` at every pendant leaf `UV.mid e`, `e ≠ c`. -/
theorem pext_harmonic (c : Child b) (U : UV b → QStar) {e : Child b} (he : e ≠ c) :
    uact (K2 c) (pext U) (UV.mid e) = 𝟘 := by
  show K2 c (UV.mid e) UV.left * U UV.left + sumC b (fun d => K2 c (UV.mid e) (UV.mid d) * U UV.left) +
    sumC b (fun d => K2 c (UV.mid e) (UV.right d) * U (UV.right d)) = 𝟘
  rw [K2_mid_left he, sumC_congr (fun d => by rw [K2_mid_mid he d]), sumC_delta_mul',
    sumC_eq_zero (fun d => by rw [K2_mid_right, zero_mul]), add_zero, neg_mul, one_mul,
    neg_add_cancel]

/-- **The response of `K₂` to the harmonic extension is `K3`** on the `b + 1` neighbours. -/
theorem pext_response (c : Child b) (U : UV b → QStar) {x : UV b} (hx : IsNbr x) :
    uact (K2 c) (pext U) x =
      K3 c x UV.left * U UV.left + sumC b (fun d => K3 c x (UV.right d) * U (UV.right d)) := by
  show K2 c x UV.left * U UV.left + sumC b (fun d => K2 c x (UV.mid d) * U UV.left) +
    sumC b (fun d => K2 c x (UV.right d) * U (UV.right d)) = _
  cases x with
  | left =>
    have h1 : sumC b (fun d => K2 c UV.left (UV.mid d) * U UV.left) = -(natCast b + -𝟙) * U UV.left := by
      rw [sumC_congr (g := fun d => -(𝟙 + -delta c 𝟙 d) * U UV.left) (fun d => by
        rw [K2_left_mid_all]), sumC_mul_right, sumC_neg, sum_mask]
    have h2 : sumC b (fun d => K3 c UV.left (UV.right d) * U (UV.right d)) =
        sumC b (fun d => K2 c UV.left (UV.right d) * U (UV.right d)) :=
      sumC_congr fun d => by rw [K3_right_col]
    rw [h1, h2, K3_left_left_eq, right_distrib]
  | mid _ => exact hx.elim
  | right d0 =>
    have h1 : sumC b (fun d => K2 c (UV.right d0) (UV.mid d) * U UV.left) = 𝟘 :=
      sumC_eq_zero fun d => by rw [K2_right_mid, zero_mul]
    have h2 : sumC b (fun d => K3 c (UV.right d0) (UV.right d) * U (UV.right d)) =
        sumC b (fun d => K2 c (UV.right d0) (UV.right d) * U (UV.right d)) :=
      sumC_congr fun d => by rw [K3_right_row]
    rw [h1, add_zero, h2, K3_right_row]

/-! ## Comparison with the isolated `(b+1)`-star response -/

/-- Relabelling of the neighbours of `w` by the children of an isolated outward `(b+1)`-star:
the parent goes to the new last child, `d :: c :: v` to the old child `d`. -/
def nbrLabel : UV b → Child (TreeN.succ b)
  | UV.left => Child.last UnitChild.only b
  | UV.mid _ => Child.last UnitChild.only b
  | UV.right d => Child.inclSucc d

theorem nbrLabel_injective {x y : UV b} (hx : IsNbr x) (hy : IsNbr y) (h : nbrLabel x = nbrLabel y) :
    x = y := by
  cases x with
  | left =>
    cases y with
    | left => rfl
    | mid _ => exact hy.elim
    | right e => exact (Child.last_ne_incl UnitChild.only e h).elim
  | mid _ => exact hx.elim
  | right d =>
    cases y with
    | left => exact (Child.last_ne_incl UnitChild.only d h.symm).elim
    | mid _ => exact hy.elim
    | right e => rw [Child.incl_injective h]

theorem card_all_succ :
    card (K := QStar) (TreeN.succ b) (fun _ => true) = natCast (TreeN.succ b) := by
  rw [card_eq_sum]
  exact sumC_one _

/-- **The fully reduced five-terminal (`b + 1`-terminal) response equals the isolated `K_{b+1}`
response**: on the neighbours of `w`, `K3 = I − J/(b+1)`, the center-eliminated response of the
isolated outward `(b+1)`-star with all leaves retained, under the explicit relabelling
`nbrLabel`. -/
theorem K3_eq_isolated (c : Child b) {x y : UV b} (hx : IsNbr x) (hy : IsNbr y) :
    K3 c x y = respP (fun _ => true) (LV.leaf (nbrLabel x)) (LV.leaf (nbrLabel y)) := by
  rw [respP_leaf_leaf, ind_true, one_mul, one_mul, card_all_succ]
  cases x with
  | left =>
    cases y with
    | left => rw [K3_left_left]; exact congrArg (· + _) (delta_self _ 𝟙).symm
    | mid _ => exact hy.elim
    | right e =>
      rw [K3_right_col, K2_left_right, pivot_eq]
      have hdelta : delta (Child.incl UnitChild.only e) (𝟙 : QStar)
          (Child.last UnitChild.only b) = 𝟘 :=
        delta_ne 𝟙 (Child.last_ne_incl UnitChild.only e)
      change -inv (natCast b.succ) =
        delta (Child.incl UnitChild.only e) 𝟙 (Child.last UnitChild.only b) + -inv (natCast b.succ)
      rw [hdelta, zero_add]
  | mid _ => exact hx.elim
  | right d =>
    cases y with
    | left =>
      rw [K3_right_row, K2_right_left, pivot_eq]
      have hdelta : delta (Child.last UnitChild.only b) (𝟙 : QStar)
          (Child.incl UnitChild.only d) = 𝟘 :=
        delta_ne 𝟙 (fun h => Child.last_ne_incl UnitChild.only d h.symm)
      change -inv (natCast b.succ) =
        delta (Child.last UnitChild.only b) 𝟙 (Child.incl UnitChild.only d) + -inv (natCast b.succ)
      rw [hdelta, zero_add]
    | mid _ => exact hy.elim
    | right e =>
      rw [K3_right_row, K2_right_right, pivot_eq]
      show _ = delta (Child.inclSucc e) 𝟙 (Child.inclSucc d) + _
      cases Child.decEq d e with
      | isTrue h => rw [h, delta_self, delta_self]
      | isFalse h =>
        rw [delta_ne 𝟙 h, delta_ne (K := QStar) 𝟙 (show Child.inclSucc d ≠ Child.inclSucc e from
          fun h' => h (Child.incl_injective h'))]

/-! ## The isolated outward star at word level: the regular `(b−1)`-simplex of its children -/

/-- Distinct children of `v` are at global resistance `2`. -/
theorem child_globalR (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    globalR (i :: v) (j :: v) = 𝟙 + 𝟙 := globalR_siblings v hij

/-- Relative to a reference child `i₀`, the Gram matrix of the other children of `v` is
`G(i,j) = δ_ij + 1` (`I + J`). -/
theorem child_gram (v : Word (Child b)) {i0 i j : Child b} (hi : i ≠ i0) (hj : j ≠ i0) :
    gramG (i0 :: v) (i :: v) (j :: v) = delta j 𝟙 i + 𝟙 := by
  cases Child.decEq i j with
  | isTrue h => rw [h, gramG_diag, globalR_siblings v (fun e => hj e.symm), delta_self]
  | isFalse h =>
    unfold gramG
    rw [globalR_siblings v (fun e => hi e.symm), globalR_siblings v (fun e => hj e.symm),
      globalR_siblings v h, add_sub_cancel_right, inv_mul_self two_ne_zero', delta_ne 𝟙 h, zero_add]

/-- The child Gram relative to `i₀` is positive definite on the nonreference children. -/
theorem child_gram_pos (v : Word (Child b)) (i0 : Child b) (a : Child b → QStar) {j0 : Child b}
    (hj0 : j0 ≠ i0) (ha : a j0 ≠ 𝟘) :
    𝟘 < sumC b (fun i => ind (!decide (i = i0)) * a i * sumC b (fun j =>
      gramG (i0 :: v) (i :: v) (j :: v) * (ind (!decide (j = i0)) * a j))) := by
  have h := quad_IJ_pos (fun i => !decide (i = i0)) a (j0 := j0)
    (by show (!decide (j0 = i0)) = true; rw [decide_eq_false hj0]; rfl) ha
  have e : ∀ i j, ind (K := QStar) (!decide (i = i0)) * a i *
      (gramG (i0 :: v) (i :: v) (j :: v) * (ind (!decide (j = i0)) * a j)) =
      ind (!decide (i = i0)) * a i * ((delta i 𝟙 j + 𝟙) * (ind (!decide (j = i0)) * a j)) := by
    intro i j
    cases Child.decEq i i0 with
    | isTrue hi => rw [hi, decide_eq_true rfl]; show 𝟘 * a i0 * _ = 𝟘 * a i0 * _; rw [zero_mul, zero_mul, zero_mul]
    | isFalse hi =>
      cases Child.decEq j i0 with
      | isTrue hj =>
        rw [hj, decide_eq_true rfl]
        show _ * (_ * (𝟘 * a i0)) = _ * (_ * (𝟘 * a i0))
        rw [zero_mul]
        repeat rw [mul_zero]
      | isFalse hj => rw [child_gram v hi hj, delta_comm]
  rw [sumC_congr (fun i => by rw [← sumC_mul_left, sumC_congr (fun j => e i j), sumC_mul_left])]
  exact h

theorem ecoord_child (v : Word (Child b)) (i j : Child b) : ecoord (i :: v) (j :: v) = delta j 𝟙 i := by
  cases Child.decEq i j with
  | isTrue h =>
    rw [h, delta_self]
    exact ecoord_mem ((mem_sufs _ _).mpr ⟨(fun h' => nomatch h'), [], rfl⟩)
  | isFalse h =>
    rw [delta_ne 𝟙 h]
    refine ecoord_not_mem fun hm => ?_
    obtain ⟨_, k, hk⟩ := (mem_sufs _ _).mp hm
    cases k with
    | nil => exact h (List.cons.inj hk).1
    | cons y k0 => exact appL_cons_ne k0 j v (List.cons.inj hk).2.symm

/-- **Affine independence of the children of `v`**: the `b − 1` directions `x_{i::v} − x_{i₀::v}`
(`i ≠ i₀`) are linearly independent; the `b` children span affine dimension `b − 1` (three for
`b = 4`: the regular tetrahedron). -/
theorem child_dcoord_indep (v : Word (Child b)) (i0 : Child b) (mu : Child b → QStar)
    (hmu0 : mu i0 = 𝟘) (h : ∀ e, sumC b (fun i => mu i * dcoord (i0 :: v) (i :: v) e) = 𝟘) :
    ∀ i, mu i = 𝟘 := by
  intro j
  cases Child.decEq j i0 with
  | isTrue hj => rw [hj]; exact hmu0
  | isFalse hj =>
    have h1 := h (j :: v)
    rw [sumC_congr (g := fun i => mu i * delta j 𝟙 i) (fun i => by
      show mu i * (ecoord (i :: v) (j :: v) + -ecoord (i0 :: v) (j :: v)) = _
      rw [ecoord_child, ecoord_child, delta_ne 𝟙 (fun e => hj e.symm), neg_zero, add_zero]),
      sumC_mul_delta] at h1
    exact h1

end LocalStar
end
