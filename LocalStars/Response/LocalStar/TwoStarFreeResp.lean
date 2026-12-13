module

public import LocalStar.TreeStars
public import LocalStar.TwoStarSimplex
public import LocalStar.TerminalFaces

@[expose] public section

/-!
# Task 21 — the fully reduced two-star response `K3` is the canonical free response

Two adjacent outward stars at `v` and `w = c :: v` (union carrier `UV b`, ambient addresses
`uembed v c`).  The shared vertex `w` has the `b + 1` neighbours `v` and `d :: c :: v`.

* `nbrTerminals v c` — the addressed neighbour family `B(v,c) = {v} ∪ {d :: c :: v}` as an
  existing `Ground.Terminals` record, enumerated by `Child.enum b`; `mem_nbrTerminals` (exact
  membership), `nbrTerminals_nodup`, `nbrTerminals_nonempty`; on union addresses the members are
  exactly the neighbours `IsNbr` (`uembed_mem_nbrTerminals`), so no intermediate vertex `UV.mid d`
  (in particular not the shared vertex `UV.mid c`) is a terminal (`mid_not_terminal`).
* `actT_twoStar` — the Kirchhoff action of the addressed two-star subtree `twoStarTree v c`, read
  on union addresses, is the action of `K₁`.
* `twoStar_harm` — the harmonic extension of neighbour data in the addressed subtree: it is the
  two-stage extension `hext c (pext g)` (first across the pendant leaves `UV.mid e`, `e ≠ c`, then
  across the shared vertex `w`), transported to ambient words.  Harmonicity at `w` is
  `hext_harmonic` (pivot `b + 1 ≠ 0`); harmonicity at the pendant leaves is `schur_response`
  followed by `pext_harmonic` (eliminated block of `K₂` is the identity).
* `twoStar_dtn_nbr` — the DtN response of `twoStarTree v c` with terminal set `B(v,c)` equals `K3`
  on the neighbour addresses (through `schur_response` and `pext_response`).
* **`K3_eq_freeResp`** — `K3 c x y = FTree.freeResp (nbrTerminals v c) (uembed v c x) (uembed v c y)`
  for every `b`, `v`, `c` and neighbours `x, y`; `K3_eq_freeResp_all` drops the neighbour
  hypotheses (both sides vanish on the rows/columns of the intermediate vertices).  The root-anchored hull of `B(v,c)` may contain
  the vertices above `v`; the identification passes through the anchor-free trace theorem
  `dtnMat_eq_freeResp`, so these terminal-free attached branches are handled, not assumed away.
* Corollaries: address independence (`freeResp_nbr_address_indep`), the isolated `(b+1)`-star
  normal form of the free response (`freeResp_nbr_isolated`, entries `δ − 1/(b+1)`), resistance
  agreement (`freeResp_nbr_resistance`), Gram agreement (`freeResp_nbr_gram`), and the `b + 1`
  neighbours' affine independence (`freeResp_nbr_affine_indep`).
* Dimension obstruction: the chain words `chainW c n` give, for every `n`, a duplicate-free list of
  `n + 1` distinct words (`chainL_nodup`, `mem_chainL`, `chainW_injective`) whose reference-relative
  edge-coordinate directions are linearly independent (`chain_dcoord_indep`): the family of all
  finite terminal simplices has unbounded finite dimension.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

open FTree Ground

variable {b : TreeN}

/-! ## The addressed neighbour terminals -/

theorem nbr_head_not_mem (v : Word (Child b)) (c : Child b) :
    ¬ InL v (mapL (fun d => d :: c :: v) (Child.enum b)) := fun h => by
  obtain ⟨d, hd⟩ := (inL_children (c :: v) v).mp h
  exact word_ne_grandchild v d c hd

/-- **The addressed neighbour family** `B(v,c) = {v} ∪ {d :: c :: v | d : Child b}` of the shared
vertex `w = c :: v`, enumerated by `Child.enum b`. -/
def nbrTerminals (v : Word (Child b)) (c : Child b) : Terminals b where
  list := v :: mapL (fun d => d :: c :: v) (Child.enum b)
  nodup := ⟨nbr_head_not_mem v c, nodup_children (c :: v)⟩
  nonempty := ⟨v, Or.inl rfl⟩

/-- **Exact membership** of the neighbour terminals. -/
theorem mem_nbrTerminals (v : Word (Child b)) (c : Child b) (z : Word (Child b)) :
    InL z (nbrTerminals v c).list ↔ (z = v ∨ ∃ d : Child b, z = d :: c :: v) := by
  constructor
  · intro h
    cases h with
    | inl e => exact Or.inl e
    | inr h => exact Or.inr ((inL_children (c :: v) z).mp h)
  · intro h
    cases h with
    | inl e => exact Or.inl e
    | inr h => exact Or.inr ((inL_children (c :: v) z).mpr h)

theorem nbrTerminals_nodup (v : Word (Child b)) (c : Child b) : NodupL (nbrTerminals v c).list :=
  (nbrTerminals v c).nodup

theorem nbrTerminals_nonempty (v : Word (Child b)) (c : Child b) :
    ∃ z, InL z (nbrTerminals v c).list :=
  (nbrTerminals v c).nonempty

/-- On union addresses, the terminals are **exactly the neighbours** of the shared vertex. -/
theorem uembed_mem_nbrTerminals (v : Word (Child b)) (c : Child b) (u : UV b) :
    InL (uembed v c u) (nbrTerminals v c).list ↔ IsNbr u := by
  rw [mem_nbrTerminals]
  constructor
  · intro h
    cases h with
    | inl e =>
      have hu : u = UV.left := uembed_injective v c (x := u) (y := UV.left) e
      rw [hu]; exact trivial
    | inr h =>
      obtain ⟨d, hd⟩ := h
      have hu : u = UV.right d := uembed_injective v c (x := u) (y := UV.right d) hd
      rw [hu]; exact trivial
  · intro h
    cases u with
    | left => exact Or.inl rfl
    | mid _ => exact h.elim
    | right d => exact Or.inr ⟨d, rfl⟩

/-- No intermediate vertex `d :: v` — in particular not the shared vertex `w = c :: v` — is a
neighbour terminal. -/
theorem mid_not_terminal (v : Word (Child b)) (c d : Child b) :
    ¬ InL (d :: v) (nbrTerminals v c).list :=
  fun h => ((uembed_mem_nbrTerminals v c (UV.mid d)).mp h).elim

/-- The neighbour terminals lie in the addressed two-star subtree. -/
theorem nbrTerminals_sub_twoStar (v : Word (Child b)) (c : Child b) :
    ∀ z, InL z (nbrTerminals v c).list → InL z (twoStarTree v c).verts := fun z h => by
  cases (mem_nbrTerminals v c z).mp h with
  | inl e => rw [e]; exact twoStar_uembed_mem v c UV.left
  | inr h' =>
    obtain ⟨d, hd⟩ := h'
    rw [hd]; exact twoStar_uembed_mem v c (UV.right d)

/-! ## The two-star subtree action on union addresses -/

/-- **Bridge**: the Kirchhoff action of `twoStarTree v c` at a union address is the action of
`K₁` on the potential read on union addresses. -/
theorem actT_twoStar (v : Word (Child b)) (c : Child b) (U : Word (Child b) → QStar) (x : UV b) :
    actT (twoStarTree v c) U (uembed v c x) = uact (K1 c) (fun u => U (uembed v c u)) x := by
  unfold actT
  show sumL (v :: appL (mapL (fun d => d :: v) (Child.enum b))
      (mapL (fun e => e :: c :: v) (Child.enum b))) _ = _
  rw [sumL_cons, sumL_appL, FTree.sumL_mapL, FTree.sumL_mapL, ← sumC_eq_sumL, ← sumC_eq_sumL, ← add_assoc]
  show lapT (twoStarTree v c) (uembed v c x) (uembed v c UV.left) * U (uembed v c UV.left) +
      sumC b (fun d => lapT (twoStarTree v c) (uembed v c x) (uembed v c (UV.mid d)) *
        U (uembed v c (UV.mid d))) +
      sumC b (fun d => lapT (twoStarTree v c) (uembed v c x) (uembed v c (UV.right d)) *
        U (uembed v c (UV.right d))) = _
  have hm : sumC b (fun d => lapT (twoStarTree v c) (uembed v c x) (uembed v c (UV.mid d)) *
      U (uembed v c (UV.mid d))) = sumC b (fun d => K1 c x (UV.mid d) * U (uembed v c (UV.mid d))) :=
    sumC_congr fun d => congrArg (· * U (uembed v c (UV.mid d))) (lapT_twoStar_eq_K1 v c x (UV.mid d))
  have hr : sumC b (fun d => lapT (twoStarTree v c) (uembed v c x) (uembed v c (UV.right d)) *
      U (uembed v c (UV.right d))) =
      sumC b (fun d => K1 c x (UV.right d) * U (uembed v c (UV.right d))) :=
    sumC_congr fun d =>
      congrArg (· * U (uembed v c (UV.right d))) (lapT_twoStar_eq_K1 v c x (UV.right d))
  rw [lapT_twoStar_eq_K1, hm, hr]
  rfl

/-! ## Point indicators on union addresses -/

theorem pt_uembed (v : Word (Child b)) (c : Child b) (y u : UV b) :
    pt (uembed v c y) (uembed v c u) = pt y u := by
  match decEq u y with
  | isTrue h => rw [h, pt_self, pt_self]
  | isFalse h => rw [pt_ne (fun e => h (uembed_injective v c e)), pt_ne h]

theorem pt_mid_mid (d e : Child b) : pt (UV.mid d) (UV.mid e) = pt d e := by
  match Child.decEq e d with
  | isTrue h => rw [h, pt_self, pt_self]
  | isFalse h => rw [pt_ne (fun e' => h (by injection e')), pt_ne h]

theorem pt_right_right (d e : Child b) : pt (UV.right d) (UV.right e) = pt d e := by
  match Child.decEq e d with
  | isTrue h => rw [h, pt_self, pt_self]
  | isFalse h => rw [pt_ne (fun e' => h (by injection e')), pt_ne h]

theorem pt_uv_ne {x y : UV b} (h : y ≠ x) : pt x y = 𝟘 := pt_ne h

/-- Sifting over the union carrier. -/
theorem sumU_pt (V : UV b → QStar) (x : UV b) : sumU b (fun u => pt u x * V u) = V x := by
  show pt UV.left x * V UV.left + sumC b (fun d => pt (UV.mid d) x * V (UV.mid d)) +
    sumC b (fun d => pt (UV.right d) x * V (UV.right d)) = V x
  cases x with
  | left =>
    have h1 : sumC b (fun d => pt (UV.mid d) UV.left * V (UV.mid d)) = 𝟘 :=
      sumC_eq_zero (fun d => by
        rw [pt_uv_ne (x := UV.mid d) (y := UV.left) (fun e => nomatch e), zero_mul])
    have h2 : sumC b (fun d => pt (UV.right d) UV.left * V (UV.right d)) = 𝟘 :=
      sumC_eq_zero (fun d => by
        rw [pt_uv_ne (x := UV.right d) (y := UV.left) (fun e => nomatch e), zero_mul])
    rw [pt_self, one_mul, h1, h2, add_zero, add_zero]
  | mid d0 =>
    have h2 : sumC b (fun d => pt (UV.right d) (UV.mid d0) * V (UV.right d)) = 𝟘 :=
      sumC_eq_zero (fun d => by
        rw [pt_uv_ne (x := UV.right d) (y := UV.mid d0) (fun e => nomatch e), zero_mul])
    rw [pt_uv_ne (x := UV.left) (y := UV.mid d0) (fun e => nomatch e), zero_mul, zero_add, h2,
      add_zero, sumC_congr (g := fun d => delta d 𝟙 d0 * V (UV.mid d))
        (fun d => by rw [pt_mid_mid, pt_eq_delta])]
    exact sumC_delta_mul' d0 (fun d => V (UV.mid d))
  | right d0 =>
    have h1 : sumC b (fun d => pt (UV.mid d) (UV.right d0) * V (UV.mid d)) = 𝟘 :=
      sumC_eq_zero (fun d => by
        rw [pt_uv_ne (x := UV.mid d) (y := UV.right d0) (fun e => nomatch e), zero_mul])
    rw [pt_uv_ne (x := UV.left) (y := UV.right d0) (fun e => nomatch e), zero_mul, zero_add, h1,
      zero_add, sumC_congr (g := fun d => delta d 𝟙 d0 * V (UV.right d))
        (fun d => by rw [pt_right_right, pt_eq_delta])]
    exact sumC_delta_mul' d0 (fun d => V (UV.right d))

/-- Transport of a union potential to ambient words (zero off the union addresses). -/
def liftU (v : Word (Child b)) (c : Child b) (V : UV b → QStar) (z : Word (Child b)) : QStar :=
  sumU b (fun u => pt (uembed v c u) z * V u)

theorem liftU_uembed (v : Word (Child b)) (c : Child b) (V : UV b → QStar) (x : UV b) :
    liftU v c V (uembed v c x) = V x := by
  unfold liftU
  rw [sumU_congr (fun u => by rw [pt_uembed])]
  exact sumU_pt V x

/-! ## The harmonic extension of neighbour data in the addressed two-star subtree -/

/-- The two-stage extension of union data `g`: across the pendant leaves (`pext`), then across
the shared vertex (`hext`). -/
def nbrExt (c : Child b) (g : UV b → QStar) : UV b → QStar := hext c (pext g)

/-- The two-stage extension carries zero `K₁`-current at every intermediate vertex `UV.mid d`
(the shared vertex `d = c` and the pendant leaves `d ≠ c`). -/
theorem nbrExt_harmonic (c : Child b) (g : UV b → QStar) (d : Child b) :
    uact (K1 c) (nbrExt c g) (UV.mid d) = 𝟘 := by
  match Child.decEq d c with
  | isTrue h => rw [h]; exact hext_harmonic c (pext g)
  | isFalse h =>
    unfold nbrExt
    rw [schur_response]
    exact pext_harmonic c g h

theorem nbrExt_nbr (c : Child b) (g : UV b → QStar) {u : UV b} (hu : IsNbr u) :
    nbrExt c g u = g u := by
  unfold nbrExt
  cases u with
  | left => exact hext_retained c (pext g) (fun e => nomatch e)
  | mid _ => exact hu.elim
  | right d => exact hext_retained c (pext g) (fun e => nomatch e)

/-- **The harmonic extension in the addressed two-star subtree** of point data at a terminal,
with terminal set `B(v,c)`. -/
theorem twoStar_harm (v : Word (Child b)) (c : Child b) (y : UV b) :
    FTree.IsHarm (twoStarTree v c) (nbrTerminals v c).memB (pt (uembed v c y))
      (liftU v c (nbrExt c (pt y))) := by
  refine ⟨fun z hz hb => ?_, fun z hz hb => ?_⟩
  · obtain ⟨u, rfl⟩ := twoStar_mem_uembed v c hz
    have hu : IsNbr u := (uembed_mem_nbrTerminals v c u).mp (Terminals.mem_of_memB hb)
    rw [liftU_uembed, nbrExt_nbr c _ hu, pt_uembed]
  · obtain ⟨u, rfl⟩ := twoStar_mem_uembed v c hz
    rw [actT_twoStar, funext (liftU_uembed v c (nbrExt c (pt y)))]
    cases u with
    | left => exact absurd (Terminals.memB_true ((uembed_mem_nbrTerminals v c UV.left).mpr trivial)) (by
        rw [hb]; exact fun e => nomatch e)
    | mid d => exact nbrExt_harmonic c (pt y) d
    | right d => exact absurd (Terminals.memB_true ((uembed_mem_nbrTerminals v c (UV.right d)).mpr trivial)) (by
        rw [hb]; exact fun e => nomatch e)

theorem twoStar_nbr_bnonempty (v : Word (Child b)) (c : Child b) :
    FTree.BNonempty (twoStarTree v c) (nbrTerminals v c).memB :=
  ⟨v, Or.inl rfl, Terminals.memB_true (Or.inl rfl)⟩

/-- Sifting of neighbour point data against a row of `K3`. -/
theorem K3_sift (c : Child b) (x : UV b) {y : UV b} (hy : IsNbr y) :
    K3 c x UV.left * pt y UV.left + sumC b (fun d => K3 c x (UV.right d) * pt y (UV.right d)) =
      K3 c x y := by
  cases y with
  | left =>
    rw [pt_self, mul_one, sumC_eq_zero (fun d => by
      rw [pt_uv_ne (x := UV.left) (y := UV.right d) (fun e => nomatch e), mul_zero]), add_zero]
  | mid _ => exact hy.elim
  | right d0 =>
    rw [pt_uv_ne (x := UV.right d0) (y := UV.left) (fun e => nomatch e), mul_zero, zero_add,
      sumC_congr (fun d => by rw [pt_right_right, pt_eq_delta])]
    exact sumC_mul_delta d0 (fun d => K3 c x (UV.right d))

/-- **The addressed two-star DtN response on `B(v,c)` is `K3`** on the neighbour addresses. -/
theorem twoStar_dtn_nbr (v : Word (Child b)) (c : Child b) {x y : UV b} (hx : IsNbr x)
    (hy : IsNbr y) :
    FTree.dtnMat (twoStarTree v c) (nbrTerminals v c).memB (uembed v c x) (uembed v c y) =
      K3 c x y := by
  unfold FTree.dtnMat
  rw [FTree.dtn_eq_of_harm _ (twoStar_nbr_bnonempty v c) (twoStar_harm v c y), actT_twoStar,
    funext (liftU_uembed v c (nbrExt c (pt y)))]
  unfold nbrExt
  rw [schur_response, pext_response c (pt y) hx]
  exact K3_sift c x hy

/-! ## The principal identification -/

/-- **Principal theorem (Q-GEO-K3-FTREE).**  For every arity `b`, every address `v`, every child
symbol `c` and every two neighbours `x, y` of the shared vertex `w = c :: v`, the fully reduced
two-star operator `K3` equals the canonical free DtN response of the addressed neighbour family
`B(v,c)` at the ambient word addresses. -/
theorem K3_eq_freeResp {b : TreeN} (v : Word (Child b)) (c : Child b) {x y : UV b}
    (hx : IsNbr x) (hy : IsNbr y) :
    K3 c x y = FTree.freeResp (nbrTerminals v c) (uembed v c x) (uembed v c y) := by
  rw [← dtnMat_eq_freeResp (nbrTerminals v c) (nbrTerminals_sub_twoStar v c)]
  exact (twoStar_dtn_nbr v c hx hy).symm

/-! ## Necessity check: the neighbour hypotheses can be dropped -/

/-- `K3` vanishes on every intermediate row `UV.mid e` (the shared vertex `e = c` was eliminated
in the first stage, the pendant leaves `e ≠ c` in the second). -/
theorem K3_mid_row (c e : Child b) (y : UV b) : K3 c (UV.mid e) y = 𝟘 := by
  unfold K3
  match Child.decEq e c with
  | isTrue h =>
    rw [h, show UV.mid c = shared c from rfl, K2_row_shared,
      sumC_eq_zero (fun f => by rw [K2_row_shared, zero_mul, mul_zero]), neg_zero, add_zero]
  | isFalse h =>
    rw [sumC_congr (g := fun f => delta f 𝟙 e * ((𝟙 + -delta c 𝟙 f) * K2 c (UV.mid f) y))
      (fun f => by rw [K2_mid_mid h f, mul_left_comm]),
      sumC_delta_mul' e (fun f => (𝟙 + -delta c 𝟙 f) * K2 c (UV.mid f) y),
      delta_ne 𝟙 h, neg_zero, add_zero, one_mul, add_neg_cancel]

theorem K3_symm (c : Child b) (x y : UV b) : K3 c x y = K3 c y x := by
  unfold K3
  rw [K2_symm c x y, sumC_congr (fun f => by
    rw [K2_symm c x (UV.mid f), K2_symm c (UV.mid f) y, mul_comm (K2 c (UV.mid f) x)])]

theorem K3_mid_col (c : Child b) (x : UV b) (e : Child b) : K3 c x (UV.mid e) = 𝟘 := by
  rw [K3_symm]; exact K3_mid_row c e x

/-- **Strengthened principal theorem**: the identification holds on the **whole** union carrier,
not only on the neighbours: both sides vanish on the rows and columns of the intermediate vertices
`UV.mid d` (`K3_mid_row`; non-terminal rows of a DtN response vanish). -/
theorem K3_eq_freeResp_all {b : TreeN} (v : Word (Child b)) (c : Child b) (x y : UV b) :
    K3 c x y = FTree.freeResp (nbrTerminals v c) (uembed v c x) (uembed v c y) := by
  rw [← dtnMat_eq_freeResp (nbrTerminals v c) (nbrTerminals_sub_twoStar v c)]
  cases x with
  | mid e =>
    rw [K3_mid_row]
    exact (FTree.dtnMat_row_zero _ (twoStar_nbr_bnonempty v c) (x := uembed v c (UV.mid e))
      (fun _ => Terminals.memB_false (mid_not_terminal v c e)) _).symm
  | left =>
    cases y with
    | mid e =>
      rw [K3_mid_col]
      exact (FTree.dtnMat_col_zero _ (twoStar_nbr_bnonempty v c) (y := uembed v c (UV.mid e))
        (fun _ => Terminals.memB_false (mid_not_terminal v c e)) _).symm
    | left => exact (twoStar_dtn_nbr v c (x := UV.left) (y := UV.left) trivial trivial).symm
    | right e => exact (twoStar_dtn_nbr v c (x := UV.left) (y := UV.right e) trivial trivial).symm
  | right d =>
    cases y with
    | mid e =>
      rw [K3_mid_col]
      exact (FTree.dtnMat_col_zero _ (twoStar_nbr_bnonempty v c) (y := uembed v c (UV.mid e))
        (fun _ => Terminals.memB_false (mid_not_terminal v c e)) _).symm
    | left => exact (twoStar_dtn_nbr v c (x := UV.right d) (y := UV.left) trivial trivial).symm
    | right e =>
      exact (twoStar_dtn_nbr v c (x := UV.right d) (y := UV.right e) trivial trivial).symm

/-- Both reduction paths: the shared-vertex elimination of the addressed subtree (`K₂`,
`twoStar_shared_elim`) followed by the pendant-leaf elimination (`K3`), and the canonical free
response on `B(v,c)`, give the same neighbour entries. -/
theorem twoStar_two_paths (v : Word (Child b)) (c : Child b) {x y : UV b} (hx : IsNbr x)
    (hy : IsNbr y) :
    FTree.dtnMat (twoStarTree v c) (dropB (c :: v)) (uembed v c x) (uembed v c y) +
        -sumC b (fun e => (𝟙 + -delta c 𝟙 e) *
          (FTree.dtnMat (twoStarTree v c) (dropB (c :: v)) (uembed v c x) (e :: v) *
            FTree.dtnMat (twoStarTree v c) (dropB (c :: v)) (e :: v) (uembed v c y))) =
      FTree.freeResp (nbrTerminals v c) (uembed v c x) (uembed v c y) := by
  rw [← K3_eq_freeResp v c hx hy, twoStar_shared_elim,
    sumC_congr (g := fun e => (𝟙 + -delta c 𝟙 e) * (K2 c x (UV.mid e) * K2 c (UV.mid e) y))
      (fun e => by
        show (𝟙 + -delta c 𝟙 e) *
          (FTree.dtnMat (twoStarTree v c) (dropB (c :: v)) (uembed v c x) (uembed v c (UV.mid e)) *
            FTree.dtnMat (twoStarTree v c) (dropB (c :: v)) (uembed v c (UV.mid e)) (uembed v c y)) = _
        rw [twoStar_shared_elim, twoStar_shared_elim])]
  rfl

/-! ## Direct corollaries -/

/-- **C1. Address independence**: the free response of the neighbour family, read on union
labels, does not depend on the ambient parent address `v`. -/
theorem freeResp_nbr_address_indep (v v' : Word (Child b)) (c : Child b) {x y : UV b}
    (hx : IsNbr x) (hy : IsNbr y) :
    FTree.freeResp (nbrTerminals v c) (uembed v c x) (uembed v c y) =
      FTree.freeResp (nbrTerminals v' c) (uembed v' c x) (uembed v' c y) := by
  rw [← K3_eq_freeResp v c hx hy, ← K3_eq_freeResp v' c hx hy]

/-- **C2. Normal form**: the free response of `B(v,c)` is the center-eliminated response
`I − J/(b+1)` of the isolated outward `(b+1)`-star under the relabelling `nbrLabel`. -/
theorem freeResp_nbr_isolated (v : Word (Child b)) (c : Child b) {x y : UV b} (hx : IsNbr x)
    (hy : IsNbr y) :
    FTree.freeResp (nbrTerminals v c) (uembed v c x) (uembed v c y) =
      respP (fun _ => true) (LV.leaf (nbrLabel x)) (LV.leaf (nbrLabel y)) := by
  rw [← K3_eq_freeResp v c hx hy]
  exact K3_eq_isolated c hx hy

/-- Explicit entries of the free response: the parent diagonal is `1 − 1/(b+1)`. -/
theorem freeResp_nbr_parent_diag (v : Word (Child b)) (c : Child b) :
    FTree.freeResp (nbrTerminals v c) v v = 𝟙 + -inv (natCast (K := QStar) (TreeN.succ b)) := by
  have h := K3_eq_freeResp v c (x := UV.left) (y := UV.left) trivial trivial
  rw [K3_left_left] at h
  exact h.symm

/-- Explicit entries of the free response: distinct neighbours are coupled by `−1/(b+1)`. -/
theorem freeResp_nbr_offdiag (v : Word (Child b)) (c : Child b) {x y : UV b} (hx : IsNbr x)
    (hy : IsNbr y) (hxy : x ≠ y) :
    FTree.freeResp (nbrTerminals v c) (uembed v c x) (uembed v c y) =
      -inv (natCast (K := QStar) (TreeN.succ b)) := by
  rw [← K3_eq_freeResp v c hx hy]
  cases x with
  | left =>
    cases y with
    | left => exact absurd rfl hxy
    | mid _ => exact hy.elim
    | right e => rw [K3_right_col]; exact clique_conductance c _ _ hx hy hxy
  | mid _ => exact hx.elim
  | right d => rw [K3_right_row]; exact clique_conductance c _ _ hx hy hxy

/-- **C3. Resistance agreement**: the pairwise effective resistance measured from the free
response of `B(v,c)` (Schur-reducing to the two terminals `p = uembed x`, `q = uembed y`) is
`globalR p q`, which is `2` for distinct neighbours. -/
theorem freeResp_nbr_resistance (v : Word (Child b)) (c : Child b) {x y : UV b} (hx : IsNbr x)
    (hy : IsNbr y) (hxy : x ≠ y) {l : List (Word (Child b))}
    (hl : PairSchedule (nbrTerminals v c) (uembed v c x) (uembed v c y) l) :
    inv (schurSeq (FTree.freeResp (nbrTerminals v c)) l (uembed v c x) (uembed v c x)) =
        globalR (uembed v c x) (uembed v c y) ∧
      globalR (uembed v c x) (uembed v c y) = 𝟙 + 𝟙 :=
  ⟨recover_resistance ((uembed_mem_nbrTerminals v c x).mpr hx)
      ((uembed_mem_nbrTerminals v c y).mpr hy) hl,
    nbr_globalR v c hx hy hxy⟩

/-- **C4. Gram agreement**: the reference Gram form recovered from the free response of `B(v,c)`
(reference `v`) is the two-star simplex Gram `I_b + J_b`. -/
theorem freeResp_nbr_gram (v : Word (Child b)) (c d e : Child b)
    {l₁ l₂ l₃ : List (Word (Child b))}
    (h₁ : PairSchedule (nbrTerminals v c) v (d :: c :: v) l₁)
    (h₂ : PairSchedule (nbrTerminals v c) v (e :: c :: v) l₂)
    (h₃ : PairSchedule (nbrTerminals v c) (d :: c :: v) (e :: c :: v) l₃) :
    inv (𝟙 + 𝟙) * (inv (schurSeq (FTree.freeResp (nbrTerminals v c)) l₁ v v) +
        inv (schurSeq (FTree.freeResp (nbrTerminals v c)) l₂ v v) +
        -inv (schurSeq (FTree.freeResp (nbrTerminals v c)) l₃ (d :: c :: v) (d :: c :: v))) =
      delta e 𝟙 d + 𝟙 := by
  rw [recover_gram (B := nbrTerminals v c) (o := v) (u := d :: c :: v) (v := e :: c :: v)
    ((mem_nbrTerminals v c v).mpr (Or.inl rfl)) ((mem_nbrTerminals v c _).mpr (Or.inr ⟨d, rfl⟩))
    ((mem_nbrTerminals v c _).mpr (Or.inr ⟨e, rfl⟩)) h₁ h₂ h₃]
  exact nbr_gram v c d e

/-- **C5. Dimension**: the `b + 1` terminals of `B(v,c)` are affinely independent: the `b`
directions relative to the reference terminal `v` are linearly independent (affine dimension `b`;
four for `b = 4`). -/
theorem freeResp_nbr_affine_indep (v : Word (Child b)) (c : Child b) (mu : Child b → QStar)
    (h : ∀ e, sumC b (fun d => mu d * dcoord v (d :: c :: v) e) = 𝟘) : ∀ d, mu d = 𝟘 :=
  nbr_dcoord_indep v c mu h

end LocalStar
end
