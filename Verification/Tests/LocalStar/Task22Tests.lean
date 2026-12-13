module

public import LocalStar.BarycentricRealization
public import LocalStar.AbstractTerminalComplex

@[expose] public section

/-!
# Task 22 — kernel-checked controls for the full terminal complex and its realization

Concrete instances at arities zero, one, two and four (root and nonroot addresses; empty,
singleton and multi-vertex faces).  They are regression evidence and do not replace the universal
theorems of `AbstractTerminalComplex` and `BarycentricRealization`.
-/

open CSR CRing TField TOField FinSum ListOps
open LocalStar.Ground (Terminals)

namespace LocalStar.Task22Tests

open FTree SComplex

/-! ## Alphabets -/

abbrev three : TreeN := TreeN.succ TreeN.two
abbrev four : TreeN := TreeN.succ three

def u1 : Child TreeN.one := ⟨TreeN.zero, by decide⟩
def d0 : Child TreeN.two := ⟨TreeN.zero, by decide⟩
def d1 : Child TreeN.two := ⟨TreeN.one, by decide⟩
def h0 : Child four := ⟨TreeN.zero, by decide⟩
def h1 : Child four := ⟨TreeN.one, by decide⟩

/-! ## A generic midpoint (two distinct vertices, weights `1/2`) -/

theorem half_add_half : inv (𝟙 + 𝟙) + inv (𝟙 + 𝟙) = (𝟙 : QStar) := by
  have e := half_two_mul 𝟙
  rw [mul_one, left_distrib, mul_one] at e
  exact e

theorem zero_lt_two : (𝟘 : QStar) < 𝟙 + 𝟙 := by
  have e := add_lt_add_of_lt_of_le (zero_lt_one (K := QStar)) (zero_le_one (K := QStar))
  rw [add_zero] at e
  exact e

theorem half_pos : (𝟘 : QStar) < inv (𝟙 + 𝟙) := inv_pos zero_lt_two

/-- Midpoint coefficients. -/
def midFn {b : TreeN} (u v x : Word (Child b)) : QStar := inv (𝟙 + 𝟙) * pt u x + inv (𝟙 + 𝟙) * pt v x

theorem midFn_off {b : TreeN} {u v x : Word (Child b)} (hx : ¬ InL x [u, v]) : midFn u v x = 𝟘 := by
  unfold midFn
  rw [pt_ne (fun e => hx (Or.inl e)), pt_ne (fun e => hx (Or.inr (Or.inl e))), mul_zero, add_zero]

theorem midFn_nonneg {b : TreeN} (u v x : Word (Child b)) : 𝟘 ≤ midFn u v x := by
  have h := add_le_add (mul_nonneg (le_of_lt half_pos) (pt_nonneg u x))
    (mul_nonneg (le_of_lt half_pos) (pt_nonneg v x))
  rw [add_zero] at h
  exact h

theorem midFn_left {b : TreeN} {u v : Word (Child b)} (huv : u ≠ v) : midFn u v u = inv (𝟙 + 𝟙) := by
  unfold midFn
  rw [pt_self, pt_ne huv, mul_one, mul_zero, add_zero]

theorem midFn_right {b : TreeN} {u v : Word (Child b)} (huv : u ≠ v) : midFn u v v = inv (𝟙 + 𝟙) := by
  unfold midFn
  rw [pt_self, pt_ne (fun e => huv e.symm), mul_one, mul_zero, zero_add]

theorem pair_nodup {b : TreeN} {u v : Word (Child b)} (huv : u ≠ v) : NodupL [u, v] :=
  ⟨fun h => Or.elim h (fun e => huv e) False.elim, fun h => h, trivial⟩

/-- The midpoint of two distinct vertices `u ≠ v`. -/
def midPt {b : TreeN} (u v : Word (Child b)) (huv : u ≠ v) : BaryPt b where
  coef := ⟨midFn u v, [u, v], fun _ hx => midFn_off hx⟩
  nonneg := midFn_nonneg u v
  total_one := by
    rw [total_witness _ (pair_nodup huv) (fun _ hx => midFn_off hx)]
    show midFn u v u + (midFn u v v + 𝟘) = 𝟙
    rw [midFn_left huv, midFn_right huv, add_zero, half_add_half]

/-- The edge face `{u, v}`. -/
def pairFace {b : TreeN} (u v : Word (Child b)) (huv : u ≠ v) : SimplicialFace b :=
  ⟨[u, v], pair_nodup huv⟩

theorem midPt_relInt {b : TreeN} (u v : Word (Child b)) (huv : u ≠ v) :
    RelInt (midPt u v huv) (pairFace u v huv) := by
  refine ⟨fun _ hx => midFn_off hx, fun x hx => ?_⟩
  show 𝟘 < midFn u v x
  cases hx with
  | inl e => rw [e, midFn_left huv]; exact half_pos
  | inr h =>
    cases h with
    | inl e => rw [e, midFn_right huv]; exact half_pos
    | inr h => exact h.elim

/-- The minimal supporting face of a midpoint is its edge face (both vertices). -/
theorem midPt_minFace {b : TreeN} (u v : Word (Child b)) (huv : u ≠ v) :
    FaceEq (pairFace u v huv) (suppPlus (midPt u v huv)) :=
  relInt_eq_suppPlus (midPt_relInt u v huv)

/-- A midpoint is not a vertex point (realization injectivity separates them). -/
theorem midPt_ne_vertex {b : TreeN} (u v : Word (Child b)) (huv : u ≠ v) :
    ¬ (∀ e, realize (midPt u v huv) e = realize (vertexPt u) e) := fun h => by
  have hm := realize_injective h v
  have e1 : (midPt u v huv).coef.fn v = 𝟘 := by rw [hm]; exact pt_ne (fun e => huv e.symm)
  exact ne_of_lt ((midPt_relInt u v huv).2 v (Or.inr (Or.inl rfl))) e1.symm

/-! ## Arity zero -/

theorem z1 (S : SimplicialFace TreeN.zero) : FaceEq S emptyFace ∨ FaceEq S (vertexFace []) :=
  face_zero_cases S

theorem z2 : IsMaximal (vertexFace ([] : Word (Child TreeN.zero))) := root_maximal_zero

theorem z3 (p : BaryPt TreeN.zero) : BaryPt.Eqv p (vertexPt []) := baryPt_zero p

theorem z4 (p : BaryPt TreeN.zero) : ¬ SuppOn p emptyFace := not_suppOn_empty p

theorem z5 (S : SimplicialFace TreeN.zero) : TreeN.PathLE (countL S.verts) TreeN.one :=
  face_zero_count S

/-! ## Arity one (unary tree) -/

theorem root_ne_child {b : TreeN} (c : Child b) : ([] : Word (Child b)) ≠ [c] := fun h => nomatch h

theorem child_ne_grand {b : TreeN} (c : Child b) : ([c] : Word (Child b)) ≠ [c, c] :=
  fun h => nomatch (List.cons.inj h).2

/-- Edge faces `{[], [c]}` and `{[c], [c,c]}` at `b = 1` meet in the realized vertex `[c]`. -/
theorem o1_inter (X : Word (Child TreeN.one) → QStar) :
    (Realization (pairFace [] [u1] (root_ne_child u1)) X ∧
      Realization (pairFace [u1] [u1, u1] (child_ne_grand u1)) X) ↔
    Realization (inter (pairFace [] [u1] (root_ne_child u1))
      (pairFace [u1] [u1, u1] (child_ne_grand u1))) X :=
  realization_inter _ _ X

/-- At `b = 1` the midpoint of the root edge has realized coordinate `1/2` on the edge `[u1]`. -/
theorem o1_mid_coord :
    realize (midPt [] [u1] (root_ne_child u1)) [u1] = inv (𝟙 + 𝟙) := by
  rw [realize_on_face (midPt_relInt [] [u1] (root_ne_child u1)).1]
  show (inv (𝟙 + 𝟙) * pt [] [] + inv (𝟙 + 𝟙) * pt [u1] []) * ecoord [] [u1] +
    ((inv (𝟙 + 𝟙) * pt [] [u1] + inv (𝟙 + 𝟙) * pt [u1] [u1]) * ecoord [u1] [u1] + 𝟘) = _
  rw [ecoord_not_mem (u := ([] : Word (Child TreeN.one))) (e := [u1]) (fun h => h),
    ecoord_mem (u := [u1]) (e := [u1]) (Or.inl rfl), mul_zero, zero_add, add_zero,
    pt_self, pt_ne (fun h => root_ne_child u1 h.symm), mul_zero, zero_add, mul_one, mul_one]

theorem o1_unbounded : ¬ ∃ N : TreeN, ∀ S : SimplicialFace TreeN.one, TreeN.PathLE (countL S.verts) N :=
  no_dim_bound u1

theorem o1_no_max (S : SimplicialFace TreeN.one) : ¬ IsMaximal S := no_maximal_face u1 S

theorem o1_chain_dim_three : countL (dropV [] (chainFace u1 three)) = three :=
  (chain_face_dim u1 three).2.1

theorem o1_not_recover :
    globalR (swapW [u1] [u1, u1] []) (swapW [u1] [u1, u1] [u1]) ≠ globalR [] [u1] :=
  (incidence_not_recover u1).2.2.2.2.2.1

/-! ## Arity two -/

theorem d0_ne_d1 : ([d0] : Word (Child TreeN.two)) ≠ [d1] :=
  fun h => nomatch congrArg Child.idx (List.cons.inj h).1

/-- Disjoint faces `{[d0]}`, `{[d1]}` have disjoint realizations. -/
theorem t2_disjoint (X : Word (Child TreeN.two) → QStar) :
    ¬ (Realization (vertexFace [d0]) X ∧ Realization (vertexFace [d1]) X) :=
  realization_disjoint (fun _ hx hy => d0_ne_d1 ((mem_vertexFace.mp hx).symm.trans (mem_vertexFace.mp hy)))
    X

/-- A nonroot edge face `{[d1], [d0, d1]}` and its midpoint. -/
theorem t2_nonroot_mid :
    FaceEq (pairFace [d1] [d0, d1] (fun h => nomatch h))
      (suppPlus (midPt [d1] [d0, d1] (fun h => nomatch h))) :=
  midPt_minFace _ _ _

theorem t2_midpoint_not_vertex :
    ¬ (∀ e, realize (midPt [d1] [d0, d1] (fun h => nomatch h)) e = realize (vertexPt [d1]) e) :=
  midPt_ne_vertex _ _ _

/-! ## Arity four -/

theorem f1_chain_dim_four : countL (dropV [] (chainFace h0 four)) = four :=
  (chain_face_dim h0 four).2.1

theorem f2_no_max (S : SimplicialFace four) : ¬ IsMaximal S := no_maximal_face h0 S

/-- A singleton face has affine dimension zero. -/
theorem f3_singleton_dim : countL (dropV [h1] (vertexFace ([h1] : Word (Child four)))) = TreeN.zero :=
  TreeN.succ_injective ((face_affine_dim (vertexFace [h1]) (Or.inl rfl)).1)

/-- The free response of the face of the neighbour terminals at a nonroot address is the canonical
free response (S10/S11 round trip). -/
theorem f4_face_resp (x y : Word (Child four)) :
    faceResp (ofTerm (nbrTerminals [h1] h0)) (ofTerm_nonempty _) x y =
      freeResp (nbrTerminals [h1] h0) x y := rfl

/-- The resistance between the two retained vertices of an edge face is measured by the face
response (G2), at `b = 4`. -/
theorem f5_resistance :
    inv (schurSeq (faceResp (pairFace [] [h0] (root_ne_child h0)) ⟨[], Or.inl rfl⟩)
      (pairList (pairFace [] [h0] (root_ne_child h0)) [] [h0]) [] []) = 𝟙 := by
  let S : SimplicialFace four := pairFace [] [h0] (root_ne_child h0)
  have hS : FaceNonempty S := ⟨[], Or.inl rfl⟩
  have hp : InL ([] : Word (Child four)) S.verts := Or.inl rfl
  have hq : InL ([h0] : Word (Child four)) S.verts := Or.inr (Or.inl rfl)
  have hres : inv (schurSeq (faceResp S hS) (pairList S [] [h0]) [] []) =
      globalR [] [h0] :=
    face_recover_resistance (S := S) (p := []) (q := [h0]) hS hp hq
  exact hres.trans (globalR_root_child h0)

/-- Empty face: a face, not an electrical terminal family, no realized point. -/
theorem f6_empty : ¬ FaceNonempty (emptyFace (b := four)) ∧
    ∀ X : Word (Child four) → QStar, ¬ Realization emptyFace X :=
  ⟨emptyFace_not_nonempty, realization_empty⟩

end LocalStar.Task22Tests
end
