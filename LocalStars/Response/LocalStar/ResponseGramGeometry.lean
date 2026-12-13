module

public import LocalStar.GlobalResistance

@[expose] public section

/-!
# Task 20 — resistance Gram geometry of finite terminal responses

Everything is built on the canonical global resistance `globalR` of Task 19 (unit conductance on
every primitive edge of the fixed word tree `Word (Child b)`); no second resistance, metric, number
system or coordinate carrier is introduced.

**Gram form (R1, R2, G1–G7).**  `gramG o u v = inv (𝟙 + 𝟙) * (globalR o u + globalR o v −
globalR u v)` — the polarization of global resistances relative to a reference vertex `o`.
`gramG_symm`, `gramG_ref_left`, `gramG_ref_right`, `gramG_diag`, `globalR_gram` (squared-distance
reconstruction, R3).  It depends only on global resistances and on `o` (definitional, G6), and
agrees with the finite polarization `gramRef T` of **every** finite subtree `T` containing the
three words (`gramG_eq_gramRef`), so `gramRef_independent` (R4) holds for arbitrary subtrees `S`,
`T` (no inclusion, no common anchor, no common Schur schedule).

**Terminal carriers (R11).**  `TermPt B` — the addressed terminal points of a finite terminal
family `B`; `termR`, `termGram` — the resistance and reference Gram on exactly those points;
`inclPt` — the explicit address-preserving inclusion for `C ⊆ B`; restriction compatibility
(`termR_restrict`, `termGram_restrict`, G7) and overlap compatibility on common addressed terminals
(`termR_overlap`, `termGram_overlap`, R9).

**Response → resistance (§6–8, A1).**  `RefSchedule B C l`: `l` enumerates `B ∖ C` without
repetition.  `freeResp_refine`: Schur-eliminating `B ∖ C` from the free response on `B` (in any
such order) gives the free response on `C` (operator-level terminal refinement, on the common
ambient word carrier).  `freeResp_overlap`: two free responses reduce to the same response on a
common nonempty terminal subfamily.  `recover_resistance`: the reduced two-terminal pivot of the
free response on `B` recovers `globalR p q` (an operator-only reconstruction from the
`B`-response, no pseudoinverse).  `recover_gram`: the Gram assembled from these measurements is
`gramG`.

**Reference change (A2).**  `gramG_change_ref`: `G_{o'}(u,v) = G_o(u,v) − G_o(u,o') − G_o(o',v) +
G_o(o',o')`; `gram_same_distances`: all references encode the same squared distances.

**Common edge-coordinate realization (A3) and affine independence (A4).**  For arbitrary words
(no equal-depth hypothesis): `globalR_coord` — `globalR` is the squared distance of the existing
root-path edge coordinates `ecoord`; `gramG_coord` — `gramG o` is the inner product of the
difference vectors `dcoord o u = x_u − x_o` on the finite edge carrier of any list containing
`o, u, v`; `ecoord_split` — the child-sum identity of edge indicators; `ecoord_lin_indep`,
`affine_indep_general`, `dcoord_lin_indep` — the edge-coordinate points of **any** finite family of
distinct words are affinely independent, so `m` distinct terminals span affine dimension `m − 1`;
`gramG_quad_eq`, `gramG_pos_def` — the reference Gram of any duplicate-free terminal list is
positive semidefinite, and positive definite on the nonreference coordinates.
-/

open CSR CRing TField TOField FinSum ListOps
open LocalStar.Ground (Terminals)

namespace LocalStar

namespace FTree

variable {b : TreeN}

/-- The additive rearrangement behind the change-of-reference identity. -/
theorem change_ref_alg (A B C D U V : QStar) :
    A + B + -C + (-A + -D + U) + (-D + -B + V) + (D + D) = U + V + -C := by
  rw [add_assoc A B (-C), add_assoc (-A) (-D) U, add_add_add_comm A (B + -C) (-A) (-D + U),
    add_neg_cancel, zero_add, add_assoc B (-C) (-D + U), add_comm (-D) (-B), add_assoc (-B) (-D) V,
    add_add_add_comm B (-C + (-D + U)) (-B) (-D + V), add_neg_cancel, zero_add,
    add_left_comm (-C) (-D) U, add_add_add_comm (-D) (-C + U) (-D) V,
    add_right_comm (-D + -D) (-C + U + V) (D + D), add_add_add_comm (-D) (-D) D D, neg_add_cancel,
    zero_add, zero_add, add_comm (-C) U, add_right_comm U (-C) V]

/-! ## The reference Gram form of the global resistance -/

/-- **The reference Gram form**: polarization of the global resistance relative to the
reference vertex `o`, `G_o(u,v) = (R(o,u) + R(o,v) − R(u,v)) / 2`. -/
def gramG (o u v : Word (Child b)) : QStar :=
  inv (𝟙 + 𝟙) * (globalR o u + globalR o v + -globalR u v)

/-- **G1. Symmetry.** -/
theorem gramG_symm (o u v : Word (Child b)) : gramG o u v = gramG o v u := by
  unfold gramG
  rw [add_comm (globalR o u), globalR_symm u v]

/-- **G2.** `G_o(o, v) = 0`. -/
theorem gramG_ref_left (o v : Word (Child b)) : gramG o o v = 𝟘 := by
  unfold gramG
  rw [globalR_self, zero_add, add_neg_cancel, mul_zero]

/-- **G3.** `G_o(u, o) = 0`. -/
theorem gramG_ref_right (o u : Word (Child b)) : gramG o u o = 𝟘 := by
  rw [gramG_symm]
  exact gramG_ref_left o u

/-- **G4.** `G_o(u, u) = R(o, u)`. -/
theorem gramG_diag (o u : Word (Child b)) : gramG o u u = globalR o u := by
  unfold gramG
  rw [globalR_self, neg_zero, add_zero, half_double]

theorem two_mul_half (x : QStar) : (𝟙 + 𝟙) * (inv (𝟙 + 𝟙) * x) = x := by
  rw [← mul_assoc, mul_inv_self two_ne_zero', one_mul]

/-- **G5 / R3. Squared-distance reconstruction**:
`R(u,v) = G_o(u,u) + G_o(v,v) − 2 G_o(u,v)`, for every reference `o`. -/
theorem globalR_gram (o u v : Word (Child b)) :
    globalR u v = gramG o u u + gramG o v v + -((𝟙 + 𝟙) * gramG o u v) := by
  rw [gramG_diag, gramG_diag]
  unfold gramG
  rw [two_mul_half, neg_sub_eq, add_comm (globalR u v), ← add_assoc, add_neg_cancel, zero_add]

/-- **G6 / R2. Agreement with every finite subtree**: in every finite subtree `T` containing
`o, u, v` (arbitrary anchor) the finite polarization `gramRef T` of the measured resistances
`bdR T` equals `gramG`. -/
theorem gramG_eq_gramRef (T : FTree b) {o u v : Word (Child b)} (ho : InL o T.verts)
    (hu : InL u T.verts) (hv : InL v T.verts) : gramG o u v = gramRef T o u v := by
  unfold gramG gramRef
  rw [globalR_eq_bdR T ho hu, globalR_eq_bdR T ho hv, globalR_eq_bdR T hu hv]

/-- **R4. Finite-subtree independence of the Gram data**: two arbitrary finite subtrees `S`,
`T` (no inclusion, no common anchor, no common interior or Schur schedule) containing the
reference `o` and the terminals `u, v` give the same polarized Gram entry. -/
theorem gramRef_independent (S T : FTree b) {o u v : Word (Child b)} (hoS : InL o S.verts)
    (huS : InL u S.verts) (hvS : InL v S.verts) (hoT : InL o T.verts) (huT : InL u T.verts)
    (hvT : InL v T.verts) : gramRef S o u v = gramRef T o u v := by
  rw [← gramG_eq_gramRef S hoS huS hvS, gramG_eq_gramRef T hoT huT hvT]

/-- The same Gram entry computed from the raw finite `effR` of any finite subtree. -/
theorem gramG_eq_effR (T : FTree b) {o u v : Word (Child b)} (ho : InL o T.verts)
    (hu : InL u T.verts) (hv : InL v T.verts) :
    gramG o u v = inv (𝟙 + 𝟙) * (T.effR o u + T.effR o v + -T.effR u v) := by
  unfold gramG
  rw [globalR_eq_effR T ho hu, globalR_eq_effR T ho hv, globalR_eq_effR T hu hv]

/-! ## Reference change -/

/-- **A2. Change of reference**: `G_{o'}(u,v) = G_o(u,v) − G_o(u,o') − G_o(o',v) + G_o(o',o')`
(the expansion of `⟨x_u − x_{o'}, x_v − x_{o'}⟩` around `x_o`).  The two reference matrices are
different; they are related by this explicit affine change of origin. -/
theorem gramG_change_ref (o o' u v : Word (Child b)) :
    gramG o' u v = gramG o u v + -gramG o u o' + -gramG o o' v + gramG o o' o' := by
  unfold gramG
  rw [← mul_neg, ← mul_neg, ← left_distrib, ← left_distrib, ← left_distrib]
  refine congrArg (HMul.hMul _) ?_
  rw [globalR_self, neg_zero, add_zero, globalR_symm u o', neg_add, neg_add, neg_add, neg_add,
    neg_neg, neg_neg]
  exact (change_ref_alg _ _ _ _ _ _).symm

/-- **Same squared distances for every reference**: the Gram descriptions relative to `o` and to
`o'` encode the same pairwise squared distances (both equal `globalR`). -/
theorem gram_same_distances (o o' u v : Word (Child b)) :
    gramG o u u + gramG o v v + -((𝟙 + 𝟙) * gramG o u v) =
      gramG o' u u + gramG o' v v + -((𝟙 + 𝟙) * gramG o' u v) := by
  rw [← globalR_gram, ← globalR_gram]

/-! ## Terminal carriers -/

/-- The addressed points of a finite terminal family `B`. -/
def TermPt (B : Terminals b) : Type := {u : Word (Child b) // InL u B.list}

/-- **Finite-terminal restriction of `globalR`**: the resistance on exactly the terminals. -/
def termR (B : Terminals b) (u v : TermPt B) : QStar := globalR u.1 v.1

/-- The reference Gram form on exactly the terminals of `B`, relative to a terminal `o`. -/
def termGram (B : Terminals b) (o u v : TermPt B) : QStar := gramG o.1 u.1 v.1

/-- Inclusion of terminal families. -/
def TermIncl (C B : Terminals b) : Prop := ∀ x, InL x C.list → InL x B.list

/-- The explicit address-preserving inclusion of terminal points. -/
def inclPt {C B : Terminals b} (h : TermIncl C B) (u : TermPt C) : TermPt B := ⟨u.1, h u.1 u.2⟩

theorem inclPt_addr {C B : Terminals b} (h : TermIncl C B) (u : TermPt C) : (inclPt h u).1 = u.1 :=
  rfl

theorem inclPt_injective {C B : Terminals b} (h : TermIncl C B) {u v : TermPt C}
    (e : inclPt h u = inclPt h v) : u = v := by
  have e1 : u.1 = v.1 := congrArg (fun z : TermPt B => z.1) e
  cases u
  cases v
  cases e1
  rfl

/-- Restriction of the resistance from `B` to `C ⊆ B` (Operation 1). -/
theorem termR_restrict {C B : Terminals b} (h : TermIncl C B) (u v : TermPt C) :
    termR B (inclPt h u) (inclPt h v) = termR C u v := rfl

/-- **G7.** The Gram form restricted from `B` to `C ⊆ B` (reference in `C`) is the Gram form
computed directly on `C`. -/
theorem termGram_restrict {C B : Terminals b} (h : TermIncl C B) (o u v : TermPt C) :
    termGram B (inclPt h o) (inclPt h u) (inclPt h v) = termGram C o u v := rfl

/-- The terminal resistance is the measured resistance of every finite subtree containing `B`. -/
theorem termR_eq_bdR (B : Terminals b) {T : FTree b} (hB : ∀ x, InL x B.list → InL x T.verts)
    (u v : TermPt B) : termR B u v = T.bdR u.1 v.1 :=
  globalR_eq_bdR T (hB _ u.2) (hB _ v.2)

/-- The terminal Gram is the finite polarization `gramRef T` of every finite subtree `T ⊇ B`. -/
theorem termGram_eq_gramRef (B : Terminals b) {T : FTree b}
    (hB : ∀ x, InL x B.list → InL x T.verts) (o u v : TermPt B) :
    termGram B o u v = gramRef T o.1 u.1 v.1 :=
  gramG_eq_gramRef T (hB _ o.2) (hB _ u.2) (hB _ v.2)

/-- **Subtree independence on a terminal family**: `G^S_o = G^T_o` on `B` for arbitrary finite
subtrees `S, T ⊇ B`.  (This is equality of Gram data on the common addressed terminals, **not**
equality of the full DtN matrices of `S` and `T` on their different carriers.) -/
theorem termGram_subtree_independent (B : Terminals b) {S T : FTree b}
    (hS : ∀ x, InL x B.list → InL x S.verts) (hT : ∀ x, InL x B.list → InL x T.verts)
    (o u v : TermPt B) : gramRef S o.1 u.1 v.1 = gramRef T o.1 u.1 v.1 := by
  rw [← termGram_eq_gramRef B hS, termGram_eq_gramRef B hT]

/-- **R9. Metric compatibility on overlaps**: for two terminal families `B₁, B₂` and addressed
points `u, v` lying in both, the two terminal resistances agree (both are `globalR u v`). -/
theorem termR_overlap (B₁ B₂ : Terminals b) {u v : Word (Child b)} (hu₁ : InL u B₁.list)
    (hv₁ : InL v B₁.list) (hu₂ : InL u B₂.list) (hv₂ : InL v B₂.list) :
    termR B₁ ⟨u, hu₁⟩ ⟨v, hv₁⟩ = termR B₂ ⟨u, hu₂⟩ ⟨v, hv₂⟩ := rfl

/-- **R9. Gram compatibility on overlaps** for a common reference terminal `o`. -/
theorem termGram_overlap (B₁ B₂ : Terminals b) {o u v : Word (Child b)} (ho₁ : InL o B₁.list)
    (hu₁ : InL u B₁.list) (hv₁ : InL v B₁.list) (ho₂ : InL o B₂.list) (hu₂ : InL u B₂.list)
    (hv₂ : InL v B₂.list) :
    termGram B₁ ⟨o, ho₁⟩ ⟨u, hu₁⟩ ⟨v, hv₁⟩ = termGram B₂ ⟨o, ho₂⟩ ⟨u, hu₂⟩ ⟨v, hv₂⟩ := rfl

/-- Overlap compatibility of the measured resistances of two arbitrary finite subtrees `S ⊇ B₁`,
`T ⊇ B₂` on common addressed terminals. -/
theorem bdR_overlap (B₁ B₂ : Terminals b) {S T : FTree b} (hS : ∀ x, InL x B₁.list → InL x S.verts)
    (hT : ∀ x, InL x B₂.list → InL x T.verts) {u v : Word (Child b)} (hu₁ : InL u B₁.list)
    (hv₁ : InL v B₁.list) (hu₂ : InL u B₂.list) (hv₂ : InL v B₂.list) :
    S.bdR u v = T.bdR u v := by
  rw [← globalR_eq_bdR S (hS u hu₁) (hS v hv₁), globalR_eq_bdR T (hT u hu₂) (hT v hv₂)]

/-- Overlap compatibility of the finite Gram forms of two arbitrary finite subtrees `S ⊇ B₁`,
`T ⊇ B₂` on common addressed terminals, for a common reference terminal. -/
theorem gramRef_overlap (B₁ B₂ : Terminals b) {S T : FTree b}
    (hS : ∀ x, InL x B₁.list → InL x S.verts) (hT : ∀ x, InL x B₂.list → InL x T.verts)
    {o u v : Word (Child b)} (ho₁ : InL o B₁.list) (hu₁ : InL u B₁.list) (hv₁ : InL v B₁.list)
    (ho₂ : InL o B₂.list) (hu₂ : InL u B₂.list) (hv₂ : InL v B₂.list) :
    gramRef S o u v = gramRef T o u v :=
  gramRef_independent S T (hS o ho₁) (hS u hu₁) (hS v hv₁) (hT o ho₂) (hT u hu₂) (hT v hv₂)

/-! ## Terminal refinement of free responses by valid Schur reduction -/

/-- `l` enumerates, without repetition, exactly the terminals of `B` that are not in `C`. -/
def RefSchedule (B C : Terminals b) (l : List (Word (Child b))) : Prop :=
  NodupL l ∧ ∀ x, InL x l ↔ (InL x B.list ∧ ¬ InL x C.list)

theorem memB_refine {B C : Terminals b} (hCB : TermIncl C B) {l : List (Word (Child b))}
    (hl : RefSchedule B C l) (x : Word (Child b)) : B.memB x = addL C.memB l x := by
  show memB x B.list = (memB x C.list || memB x l)
  cases hC : memB x C.list with
  | true => exact memB_true (hCB x ((memB_iff _ _).mp hC))
  | false =>
    cases hlx : memB x l with
    | true => exact memB_true ((hl.2 x).mp ((memB_iff _ _).mp hlx)).1
    | false =>
      refine memB_false fun hB => ?_
      exact (memB_false_iff _ _).mp hlx ((hl.2 x).mpr ⟨hB, (memB_false_iff _ _).mp hC⟩)

theorem bnonempty_terminals (B : Terminals b) {T : FTree b} (hB : ∀ x, InL x B.list → InL x T.verts) :
    BNonempty T B.memB :=
  match B.nonempty with
  | ⟨z, hz⟩ => ⟨z, hB z hz, memB_true hz⟩

/-- **Operator-level terminal refinement in a finite subtree**: in every finite subtree `T`
containing `B`, Schur-eliminating the terminals of `B ∖ C` (in any duplicate-free order `l`) from
the DtN response of `B` gives the DtN response of `C`, entrywise on the ambient word carrier. -/
theorem dtnMat_refine (T : FTree b) {B C : Terminals b} (hBT : ∀ x, InL x B.list → InL x T.verts)
    (hCB : TermIncl C B) {l : List (Word (Child b))} (hl : RefSchedule B C l)
    (x y : Word (Child b)) : schurSeq (dtnMat T B.memB) l x y = dtnMat T C.memB x y := by
  have hC : BNonempty T C.memB := bnonempty_terminals C (fun z hz => hBT z (hCB z hz))
  rw [schurSeq_congr l (K' := dtnMat T (addL C.memB l)) (fun x y =>
    dtnMat_congr_B T (bnonempty_terminals B hBT) (fun z _ => memB_refine hCB hl z) x y)]
  refine schurSeq_dtn T l C.memB hl.1 (fun v hv => ?_) hC x y
  obtain ⟨hvB, hvC⟩ := (hl.2 v).mp hv
  exact ⟨hBT v hvB, memB_false hvC⟩

/-- **Operator-level terminal refinement of free responses (§8, Operation 2)**: for nonempty
`C ⊆ B`, Schur-eliminating `B ∖ C` from the free response on `B` gives the free response on `C`
(entrywise on the common ambient word carrier; any duplicate-free elimination order). -/
theorem freeResp_refine {B C : Terminals b} (hCB : TermIncl C B) {l : List (Word (Child b))}
    (hl : RefSchedule B C l) (x y : Word (Child b)) :
    schurSeq (freeResp B) l x y = freeResp C x y := by
  rw [← dtnMat_eq_freeResp C (T := hull B) (fun z hz => hull_contains B (hCB z hz))]
  exact dtnMat_refine (hull B) (fun z hz => hull_contains B hz) hCB hl x y

/-- **Schedule independence of the reduced response**: two valid orders of eliminating `B ∖ C`
give the same response. -/
theorem freeResp_refine_order {B C : Terminals b} (hCB : TermIncl C B)
    {l₁ l₂ : List (Word (Child b))} (h₁ : RefSchedule B C l₁) (h₂ : RefSchedule B C l₂)
    (x y : Word (Child b)) : schurSeq (freeResp B) l₁ x y = schurSeq (freeResp B) l₂ x y := by
  rw [freeResp_refine hCB h₁, freeResp_refine hCB h₂]

/-- **A1. Operator compatibility on overlaps**: if `C` is a nonempty common terminal subfamily of
`B₁` and `B₂`, the valid Schur reductions of the two free responses to `C` coincide, entrywise
on the common ambient word carrier. -/
theorem freeResp_overlap {B₁ B₂ C : Terminals b} (h₁ : TermIncl C B₁) (h₂ : TermIncl C B₂)
    {l₁ l₂ : List (Word (Child b))} (hl₁ : RefSchedule B₁ C l₁) (hl₂ : RefSchedule B₂ C l₂)
    (x y : Word (Child b)) : schurSeq (freeResp B₁) l₁ x y = schurSeq (freeResp B₂) l₂ x y := by
  rw [freeResp_refine h₁ hl₁, freeResp_refine h₂ hl₂]

/-! ## Recovery of the pairwise resistance from a terminal response -/

/-- `l` enumerates, without repetition, exactly the terminals of `B` other than `p, q`. -/
def PairSchedule (B : Terminals b) (p q : Word (Child b)) (l : List (Word (Child b))) : Prop :=
  NodupL l ∧ ∀ x, InL x l ↔ (InL x B.list ∧ x ≠ p ∧ x ≠ q)

/-- Reduction of a DtN response on `B` to the two-terminal response on `{p, q}` in a finite
subtree `T ⊇ B`. -/
theorem dtnMat_reduce_pair (T : FTree b) {B : Terminals b} (hBT : ∀ x, InL x B.list → InL x T.verts)
    {p q : Word (Child b)} (hp : InL p B.list) (hq : InL q B.list) {l : List (Word (Child b))}
    (hl : PairSchedule B p q l) (x y : Word (Child b)) :
    schurSeq (dtnMat T B.memB) l x y = dtnMat T (pairB p q) x y := by
  have hpq : ∀ z, B.memB z = addL (pairB p q) l z := by
    intro z
    show memB z B.list = (pairB p q z || memB z l)
    cases decEq z p with
    | isTrue e => rw [e, pairB_p, memB_true hp]; rfl
    | isFalse np =>
      cases decEq z q with
      | isTrue e => rw [e, pairB_q, memB_true hq]; rfl
      | isFalse nq =>
        rw [pairB_other np nq]
        show memB z B.list = memB z l
        cases hz : memB z B.list with
        | true => exact (memB_true ((hl.2 z).mpr ⟨(memB_iff _ _).mp hz, np, nq⟩)).symm
        | false =>
          exact (memB_false fun h => (memB_false_iff _ _).mp hz ((hl.2 z).mp h).1).symm
  rw [schurSeq_congr l (K' := dtnMat T (addL (pairB p q) l)) (fun x y =>
    dtnMat_congr_B T (bnonempty_terminals B hBT) (fun z _ => hpq z) x y)]
  refine schurSeq_dtn T l (pairB p q) hl.1 (fun v hv => ?_) ⟨p, hBT p hp, pairB_p p q⟩ x y
  obtain ⟨hvB, hvp, hvq⟩ := (hl.2 v).mp hv
  exact ⟨hBT v hvB, pairB_other hvp hvq⟩

/-- **Response-to-resistance reconstruction (§6)**: let `p, q` be terminals of the finite family
`B` and `l` a duplicate-free enumeration of the other terminals.  Schur-eliminating `l` from the
**free response on `B`** leaves a two-terminal response whose `(p,p)` pivot is the effective
conductance; its inverse is `globalR p q`.  (For `p = q` both sides are `𝟘`, by `inv 𝟘 = 𝟘`.) -/
theorem recover_resistance {B : Terminals b} {p q : Word (Child b)} (hp : InL p B.list)
    (hq : InL q B.list) {l : List (Word (Child b))} (hl : PairSchedule B p q l) :
    inv (schurSeq (freeResp B) l p p) = globalR p q := by
  have e := dtnMat_reduce_pair (hull B) (fun z hz => hull_contains B hz) hp hq hl p p
  show inv (schurSeq (fun x y => dtnMat (hull B) B.memB x y) l p p) = globalR p q
  rw [e, globalR_eq_effR (hull B) (hull_contains B hp) (hull_contains B hq)]
  rfl

/-- The same reconstruction from the DtN response of `B` in an arbitrary finite subtree `T ⊇ B`. -/
theorem recover_resistance_tree (T : FTree b) {B : Terminals b}
    (hBT : ∀ x, InL x B.list → InL x T.verts) {p q : Word (Child b)} (hp : InL p B.list)
    (hq : InL q B.list) {l : List (Word (Child b))} (hl : PairSchedule B p q l) :
    inv (schurSeq (dtnMat T B.memB) l p p) = globalR p q := by
  rw [dtnMat_reduce_pair T hBT hp hq hl, globalR_eq_effR T (hBT p hp) (hBT q hq)]
  rfl

/-- **Gram form recovered from the response**: polarizing the three resistances recovered from
the free response on `B` (by any valid two-terminal reductions) gives `gramG o u v`. -/
theorem recover_gram {B : Terminals b} {o u v : Word (Child b)} (ho : InL o B.list)
    (hu : InL u B.list) (hv : InL v B.list) {l₁ l₂ l₃ : List (Word (Child b))}
    (h₁ : PairSchedule B o u l₁) (h₂ : PairSchedule B o v l₂) (h₃ : PairSchedule B u v l₃) :
    inv (𝟙 + 𝟙) * (inv (schurSeq (freeResp B) l₁ o o) + inv (schurSeq (freeResp B) l₂ o o) +
      -inv (schurSeq (freeResp B) l₃ u u)) = gramG o u v := by
  rw [recover_resistance ho hu h₁, recover_resistance ho hv h₂, recover_resistance hu hv h₃]
  rfl

/-- **Schedule independence of the final resistance geometry (§23)**: in any finite subtree
containing `o, u, v`, the Gram form assembled from Schur-measured resistances (each for an
arbitrary valid elimination schedule of the full interior) equals `gramG`; in particular two
different schedules give the same final Gram geometry. -/
theorem gram_schur_measured (T : FTree b) {o u v : Word (Child b)} (ho : InL o T.verts)
    (hu : InL u T.verts) (hv : InL v T.verts) {l₁ l₂ l₃ : List (Word (Child b))}
    (h₁ : ValidSchedule T (pairB o u) l₁) (h₂ : ValidSchedule T (pairB o v) l₂)
    (h₃ : ValidSchedule T (pairB u v) l₃) :
    inv (𝟙 + 𝟙) * (inv (schurSeq (lapT T) l₁ o o) + inv (schurSeq (lapT T) l₂ o o) +
      -inv (schurSeq (lapT T) l₃ u u)) = gramG o u v := by
  rw [← globalR_schur T ho hu h₁, ← globalR_schur T ho hv h₂, ← globalR_schur T hu hv h₃]
  rfl

/-- The one-terminal family `{p}`. -/
def singleTerm (p : Word (Child b)) : Terminals b :=
  ⟨[p], ⟨fun h => h.elim, trivial⟩, ⟨p, Or.inl rfl⟩⟩

/-- **Singleton boundaries**: a one-terminal family has the zero response, and its resistance
geometry is trivial (`R(p,p) = 0`, `G_p(p,p) = 0`); no two-terminal measurement exists. -/
theorem singleton_geometry (p : Word (Child b)) (x y : Word (Child b)) :
    freeResp (singleTerm p) x y = 𝟘 ∧ globalR p p = 𝟘 ∧ gramG p p p = 𝟘 := by
  refine ⟨?_, globalR_self p, gramG_ref_left p p⟩
  have hp : InL p (singleTerm p).list := Or.inl rfl
  refine dtnMat_singleton (hull (singleTerm p)) (B := (singleTerm p).memB) (hull_contains _ hp)
    (memB_true hp) ?_ x y
  intro z _ hz
  have h := (memB_iff z [p]).mp hz
  cases h with
  | inl e => exact e
  | inr h => exact h.elim

/-! ## Necessity controls -/

/-- **A terminal response with constant-mode kernel has no inverse (N3)**: for every finite
subtree `T` and nonempty terminal set `B`, no matrix `M` is a left inverse of the DtN response on
the terminal block (`Σ_{z ∈ B} M(x,z) Λ(z,y) = δ_xy` for all terminals `x, y`), because the
constants lie in the kernel (zero row sums).  Grounding a terminal is required. -/
theorem dtnMat_no_inverse (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (M : WOp b) :
    ¬ (∀ x y, InL x T.verts → B x = true → InL y T.verts → B y = true →
      sumL T.verts (fun z => ind (B z) * (M x z * dtnMat T B z y)) = pt x y) := by
  intro h
  obtain ⟨x0, hx0, hB0⟩ := hB
  have hB' : BNonempty T B := ⟨x0, hx0, hB0⟩
  have key : sumL T.verts (fun y => ind (B y) *
      sumL T.verts (fun z => ind (B z) * (M x0 z * dtnMat T B z y))) =
      sumL T.verts (fun y => ind (B y) * pt x0 y) := sumL_congr fun y hy => by
    cases hb : B y with
    | false => rw [ind_false, zero_mul, zero_mul]
    | true => rw [h x0 y hx0 hB0 hy hb]
  rw [sumL_mul_pt T.nodup hx0 (fun y => ind (B y)), hB0, ind_true] at key
  rw [sumL_congr (fun y _ => (sumL_mul_left _ _ _).symm), sumL_swap,
    sumL_eq_zero (fun z _ => by
      rw [sumL_congr (g := fun y => ind (B z) * M x0 z * dtnMat T B z y) (fun y hy => by
        show _ = ind (B z) * M x0 z * dtnMat T B z y
        cases hb : B y with
        | true => rw [ind_true, one_mul, mul_assoc]
        | false =>
          rw [ind_false, zero_mul, dtnMat_col_zero T hB' (fun _ => hb), mul_zero]),
        sumL_mul_left, dtnMat_row_sum T hB' z, mul_zero])] at key
  exact zero_ne_one key

/-- **The reference must belong to the measured terminal set (N1)**: for `B = {[]}` (whose free
response is the zero operator, independent of anything outside `B`) the Gram entry `G_o([],[])`
takes different values for the two references `o = [c]` and `o = [c, c]` outside `B`.  So a Gram
form relative to an outside reference is not determined by the terminal response. -/
theorem reference_outside_not_determined (c : Child b) :
    (∀ x y, freeResp (singleTerm ([] : Word (Child b))) x y = 𝟘) ∧
      gramG [c] [] [] ≠ gramG [c, c] [] [] := by
  refine ⟨fun x y => (singleton_geometry [] x y).1, ?_⟩
  rw [gramG_diag, gramG_diag, globalR_symm, globalR_root_child, globalR_symm, globalR_root_chain]
  exact ne_of_lt one_lt_two

end FTree

end LocalStar
end
