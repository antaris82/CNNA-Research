module

public import LocalStar.BarycentricCompletion
public import LocalStar.BarycentricInfiniteSupport
public import LocalStar.BarycentricRealCoordinates

@[expose] public section

/-!
# Task 31 — new limit points: properness of the completion, edge coordinates, arity zero

Combines the completion `BaryComplete b` (`LocalStar.BarycentricCompletion`), the explicit
infinite-support sequence (`LocalStar.BarycentricInfiniteSupport`) and the finite real carrier
(`LocalStar.BarycentricRealCoordinates`).

**Edge coordinates of completion points (§16, §17).**  `realizeE` (the Task 22 realization on
extensional points), `coordSeq` / `coordC x e : TreeR QStar` (the limit of the edge coordinates of
any representative; well defined on classes, explicit modulus = the representative's modulus);
`coordC_embed`, `coordC_le_add` (1-Lipschitz for the completed distance).  Necessary edge-flow laws:
`coordC_nonneg`, `coordC_le_one`, `coordC_root` (no coordinate at the root address),
`coordC_child_le` (parent–child flow inequality).  The converse (sufficiency) is NOT proved.

**New points (§13).**  `infSeq c` (Cauchy data of the infinite-support sequence, modulus `k ↦ k`),
`infPoint c := [infSeq c]`; `infPoint_limit` (the embedded rational points converge to it);
`infPoint_not_embed` (it is not the image of any extensional rational point);
`embed_not_surjective`, `embed_not_surjective_of_pos` (properness for `b ≥ 1`).

**Arity zero (§13).**  `baryPtE_zero_unique`, `complete_zero` (every completion point is the
embedded root), `embed_surjective_zero`, `complete_zero_subsingleton`; `embed_surjective_classification`
— for every arity, either `b = 0` and the embedding is surjective, or `b ≥ 1` and it is not.

**Finite real coefficients do not suffice (§15, S4).**  `coordC_infPoint_lower` (persistent
positive coordinates at all depths), `infPoint_no_finite_real` — no finitely supported real
barycentric point (`BaryPtR b`) has the edge coordinates of `infPoint c`;
`toReal_coord_compat` — on rational points the real realization and the completion coordinates
agree (so the coordinate comparison extends the rational one).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ maxN)

namespace LocalStar

namespace SComplex

open FTree Ground Energy

variable {b : TreeN}

/-! ## Edge coordinates of completion points -/

/-! (The coordinate interface `realizeE`, `realizeE_mk`, `abs_realizeE_sub_le`, `coordSeq`, `coordC`,
`coordC_mk`, `coordC_embed`, `coordC_le_add` lives in `LocalStar.BarycentricCompletion` since Task 32B;
names, arguments, types and values are unchanged.) -/

theorem realizeE_nonneg (x : BaryPtE b) (e : Word (Child b)) : 𝟘 ≤ realizeE x e := by
  induction x using Quot.ind with | mk p => exact realize_nonneg p e

theorem realizeE_le_one (x : BaryPtE b) (e : Word (Child b)) : realizeE x e ≤ 𝟙 := by
  induction x using Quot.ind with | mk p => exact realize_le_one p e

/-- **Edge flow: nonnegativity.** -/
theorem coordC_nonneg (x : BaryComplete b) (e : Word (Child b)) : 𝟘 ≤ coordC x e := by
  induction x using Quot.ind with | mk p => ?_
  exact RBound.zero_le_mkR _ fun n => realizeE_nonneg _ e

/-- **Edge flow: total mass bound.** -/
theorem coordC_le_one (x : BaryComplete b) (e : Word (Child b)) : coordC x e ≤ 𝟙 := by
  induction x using Quot.ind with | mk p => ?_
  exact RBound.mkR_le_ofQ _ TreeN.zero fun n _ => realizeE_le_one _ e

/-- The root address carries no edge coordinate. -/
theorem coordC_root (x : BaryComplete b) : coordC x [] = 𝟘 := by
  induction x using Quot.ind with | mk p => ?_
  refine TreeR.mkR_sound (b := constSeq 𝟘) (seqEquiv_of_eq fun n => ?_)
  show realizeE (p.seq n) [] = 𝟘
  induction p.seq n using Quot.ind with | mk q => ?_
  exact sumL_eq_zero fun v _ => by rw [ecoord_not_mem (fun h => ((mem_sufs [] v).mp h).1 rfl),
    mul_zero]

theorem appL_snoc (k : Word (Child b)) (d : Child b) (e : Word (Child b)) :
    appL k (d :: e) = appL (appL k [d]) e := by
  rw [appL_assoc]
  rfl

theorem ecoord_child_le (v : Word (Child b)) (d : Child b) {e : Word (Child b)} (he : e ≠ []) :
    ecoord v (d :: e) ≤ ecoord v e := by
  cases hm : memB (d :: e) (sufs v) with
  | false =>
    rw [ecoord_not_mem ((memB_false_iff _ _).mp hm)]
    exact ecoord_nonneg v e
  | true =>
    obtain ⟨_, k, hk⟩ := (mem_sufs _ v).mp ((memB_iff _ _).mp hm)
    rw [ecoord_mem ((memB_iff _ _).mp hm), ecoord_mem ((mem_sufs e v).mpr ⟨he, appL k [d],
      by rw [hk, appL_snoc]⟩)]
    exact le_refl _

/-- Parent–child flow inequality for rational points. -/
theorem realize_child_le (p : BaryPt b) (d : Child b) {e : Word (Child b)} (he : e ≠ []) :
    realize p (d :: e) ≤ realize p e :=
  sumL_le fun v _ => mul_le_mul_of_nonneg_left (p.nonneg v) (ecoord_child_le v d he)

/-- **Edge flow: parent–child inequality** for completion points. -/
theorem coordC_child_le (x : BaryComplete b) (d : Child b) {e : Word (Child b)} (he : e ≠ []) :
    coordC x (d :: e) ≤ coordC x e := by
  induction x using Quot.ind with | mk p => ?_
  refine RBound.mkR_le_mkR _ _ TreeN.zero fun n _ => ?_
  show realizeE (p.seq n) (d :: e) ≤ realizeE (p.seq n) e
  induction p.seq n using Quot.ind with | mk q => exact realize_child_le q d he

/-! ## The new completion point and properness -/

/-- **Cauchy data of the infinite-support sequence** (explicit modulus `k ↦ k`). -/
def infSeq (c : Child b) : BaryCSeq b :=
  ⟨fun n => BaryPtE.mk (infPt c n), fun k => k, infPt_isMod c⟩

/-- **The new completion point.** -/
def infPoint (c : Child b) : BaryComplete b := BaryComplete.mk (infSeq c)

/-- The embedded rational points of the sequence converge to `infPoint c`. -/
theorem infPoint_limit (c : Child b) :
    CConverges (fun n => embedBary (BaryPtE.mk (infPt c n))) (infPoint c) :=
  embed_seq_converges (infSeq c)

/-- **`infPoint c` is not the image of any extensional rational point.** -/
theorem infPoint_not_embed (c : Child b) (x : BaryPtE b) : embedBary x ≠ infPoint c := by
  intro h
  have hE := (completion_mk_eq_iff (constB x) (infSeq c)).mp h
  apply infPt_no_limit c
  refine ⟨x, fun k => ?_⟩
  obtain ⟨N, hN⟩ := hE k
  exact ⟨N, fun n hn => by rw [bdistE_symm]; exact hN n hn⟩

/-- **Properness of the completion** (witnessed child, i.e. `b ≥ 1`). -/
theorem embed_not_surjective (c : Child b) : ∃ y : BaryComplete b, ∀ x : BaryPtE b, embedBary x ≠ y :=
  ⟨infPoint c, infPoint_not_embed c⟩

/-- **Properness for every positive arity.** -/
theorem embed_not_surjective_of_pos (hb : PathLT TreeN.zero b) :
    ∃ y : BaryComplete b, ∀ x : BaryPtE b, embedBary x ≠ y :=
  embed_not_surjective ⟨TreeN.zero, hb⟩

/-! ## Arity zero -/

/-- For `b = 0` the extensional rational space has exactly one point. -/
theorem baryPtE_zero_unique (x : BaryPtE TreeN.zero) : x = BaryPtE.mk (vertexPt []) := by
  induction x using Quot.ind with | mk p => exact Quot.sound (baryPt_zero p)

/-- **Classification of `b = 0`**: every completion point is the embedded root point. -/
theorem complete_zero (x : BaryComplete TreeN.zero) :
    x = embedBary (BaryPtE.mk (vertexPt [])) := by
  induction x using Quot.ind with | mk p => ?_
  refine mk_sound fun k => ⟨TreeN.zero, fun n _ => ?_⟩
  show bdistE (p.seq n) (BaryPtE.mk (vertexPt [])) ≤ eps k
  rw [baryPtE_zero_unique (p.seq n), bdistE_self]
  exact eps_nonneg k

theorem embed_surjective_zero (y : BaryComplete TreeN.zero) : ∃ x : BaryPtE TreeN.zero, embedBary x = y :=
  ⟨_, (complete_zero y).symm⟩

theorem complete_zero_subsingleton (x y : BaryComplete TreeN.zero) : x = y := by
  rw [complete_zero x, complete_zero y]

/-- **Arity classification of the first basic cases**: either `b = 0` and the canonical embedding
is surjective, or `b ≥ 1` and it is not. -/
theorem embed_surjective_classification (b : TreeN) :
    (b = TreeN.zero ∧ ∀ y : BaryComplete b, ∃ x, embedBary x = y) ∨
      (PathLT TreeN.zero b ∧ ∃ y : BaryComplete b, ∀ x, embedBary x ≠ y) := by
  cases b with
  | nil => exact Or.inl ⟨rfl, embed_surjective_zero⟩
  | cons u b' =>
    have hb : PathLT TreeN.zero (u :: b') := by
      rw [succ_eq_cons]
      exact TreeN.lt_of_le_of_lt (TreeN.le_add_left TreeN.zero b' |> fun h => by
        rw [TreeN.add_zero] at h; exact h) (TreeN.lt_succ_self b')
    exact Or.inr ⟨hb, embed_not_surjective_of_pos hb⟩

/-! ## Finite real coefficients versus infinite support -/

/-- **Persistent positive coordinates** of the new point at every depth. -/
theorem coordC_infPoint_lower (c : Child b) (j : TreeN) :
    TreeR.ofQ (infW j) ≤ coordC (infPoint c) (chainW c (succ j)) :=
  RBound.ofQ_le_mkR (coordSeq (infSeq c) _) (succ j) fun _ hn => infPt_coord_lower' c hn

/-- On rational points the real realization agrees with the completion coordinates. -/
theorem toReal_coord_compat (p : BaryPt b) (e : Word (Child b)) :
    realizeR (toReal p) e = coordC (embedBary (BaryPtE.mk p)) e := by
  rw [realizeR_toReal, coordC_embed, realizeE_mk]

/-- **S4. No finitely supported real barycentric point has the edge coordinates of the new point.**
A real point has a finite realization support, while `infPoint c` has positive coordinates at
arbitrarily deep chain edges. -/
theorem infPoint_no_finite_real (c : Child b) (q : BaryPtR b) :
    ¬ ∀ e, realizeR q e = coordC (infPoint c) e := by
  intro h
  let j := maxDepth (bindL sufs q.supp)
  have hz : realizeR q (chainW c (succ j)) = 𝟘 := realizeR_vanish q fun hm => by
    have e := depth_le_maxDepth _ _ hm
    rw [depth_chainW] at e
    exact TreeN.not_lt_of_le e (TreeN.lt_succ_self _)
  have hl := coordC_infPoint_lower c j
  rw [← h, hz] at hl
  exact lt_irrefl _ (lt_of_lt_of_le (infW_pos j) (TreeR.le_of_ofQ_le hl))

/-- No finite real point represents the new point, and neither does any rational point. -/
theorem infPoint_infinite_support (c : Child b) :
    (∀ q : BaryPtR b, ¬ ∀ e, realizeR q e = coordC (infPoint c) e) ∧
      (∀ x : BaryPtE b, embedBary x ≠ infPoint c) :=
  ⟨infPoint_no_finite_real c, infPoint_not_embed c⟩

/-! ## Controls (arities `0, 1, 2, 4`) -/

namespace ProperExamples

open BaryMetricExamples

/-- `b = 0`: the completion has exactly one point, the embedded root. -/
theorem test_b0_single (x y : BaryComplete TreeN.zero) : x = y := complete_zero_subsingleton x y

theorem test_b0_root (x : BaryComplete TreeN.zero) : x = embedBary (BaryPtE.mk (vertexPt [])) :=
  complete_zero x

/-- `b = 1`: the root vertex is an explicitly excluded finite candidate. -/
theorem test_b1_root_excluded : embedBary (BaryPtE.mk (vertexPt [])) ≠ infPoint u1 :=
  infPoint_not_embed u1 _

theorem test_b1_proper : ∃ y : BaryComplete TreeN.one, ∀ x, embedBary x ≠ y :=
  embed_not_surjective u1

theorem test_b2_proper : ∃ y : BaryComplete TreeN.two, ∀ x, embedBary x ≠ y :=
  embed_not_surjective d0

theorem test_b4_proper : ∃ y : BaryComplete four, ∀ x, embedBary x ≠ y := embed_not_surjective h0

/-- `b = 4`: the classification picks the proper branch. -/
theorem test_b4_classification : PathLT TreeN.zero four ∧ ∃ y : BaryComplete four, ∀ x, embedBary x ≠ y :=
  match embed_surjective_classification four with
  | Or.inl ⟨h, _⟩ => nomatch h
  | Or.inr h => h

/-- `b = 1`: a positive coordinate of the new point on the first edge. -/
theorem test_b1_first_coordinate : TreeR.ofQ (infW TreeN.zero) ≤ coordC (infPoint u1) [u1] :=
  coordC_infPoint_lower u1 TreeN.zero

/-- `b = 2`: the embedded vertex `[d0]` (a finite real point) does not represent the new point. -/
theorem test_b2_vertex_not_real_rep :
    ¬ ∀ e, realizeR (toReal (vertexPt [d0])) e = coordC (infPoint d0) e :=
  infPoint_no_finite_real d0 _

end ProperExamples

end SComplex

end LocalStar

end
