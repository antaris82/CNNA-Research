module

public import LocalStar.TerminalFaces

@[expose] public section

/-!
# Task 22 — rational barycentric realization of the full terminal complex

All scalars are the intrinsic ordered field `QStar`; finitely supported coefficient functions use the
existing carrier `Energy.FinPot` (function + explicit finite support witness).

* `wsum`, `wsum_witness`, `total`, `total_witness` — finite sums over a support witness, proved
  independent of the witness (B7, B8, M10);
* `BaryPt` — barycentric points: nonnegative finitely supported coefficients of total `𝟙`;
  `SuppOn p S` — supported on the face `S`; `vertexPt` (B1–B6);
* `realize p e = Σ_v p(v) ecoord v e` — the global affine realization in the canonical root-path
  edge coordinates (A1–A4); `realize_injective` (A5, M11) from `simplex_gluing` /
  `affine_indep_general`;
* `realization_inter` — the realizations of two faces meet exactly in the realization of the
  intersection face (M12; the realization of the empty face is empty);
* `suppPlus`, `minFace_*` — the unique minimal supporting face (U1–U7, M13);
* `RelInt` — rational relative interiors (I1–I3);
* `face_affine_dim` — every nonempty face with `m` vertices has affine dimension exactly `m − 1`
  (independent and spanning difference vectors, M14);
* arity zero (`word_zero`, `face_zero_cases`, `baryPt_zero`, `root_maximal_zero`, M15);
* arity at least one: unbounded finite simplex dimension (`chain_face_dim`, `no_dim_bound`, M16)
  and absence of maximal faces (`no_maximal_face`);
* `incidence_not_recover` — the abstract face incidence does not determine `globalR` or the parent
  relation (§16).

No topology is defined here: the realization is an affine embedding of rational barycentric points
into finitely supported `QStar`-valued edge-coordinate functions.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace SComplex

open FTree Ground Energy

variable {b : TreeN}

/-! ## Support-witness independent finite sums -/

/-- The finite sum of `f` over a support witness `s` (taken over its duplicate-free reduction). -/
def wsum (s : List (Word (Child b))) (f : Word (Child b) → QStar) : QStar := sumL (dedupL s) f

/-- **Support-witness independence**: if `f` vanishes off the witness `s` and off the
duplicate-free list `l`, the witness sum over `s` equals the plain sum over `l`. -/
theorem wsum_witness {s l : List (Word (Child b))} (hl : NodupL l) {f : Word (Child b) → QStar}
    (hs : ∀ x, ¬ InL x s → f x = 𝟘) (hl' : ∀ x, ¬ InL x l → f x = 𝟘) : wsum s f = sumL l f := by
  have hM : NodupL (dedupL (appL s l)) := nodup_dedupL _
  unfold wsum
  rw [sumL_sub_carrier (nodup_dedupL s) hM
      (fun x hx => (mem_dedupL _ x).mpr (inL_appL_left l ((mem_dedupL s x).mp hx)))
      (fun x _ hx => hs x (fun h => hx ((mem_dedupL s x).mpr h))),
    ← sumL_sub_carrier hl hM (fun x hx => (mem_dedupL _ x).mpr (inL_appL_right s hx))
      (fun x _ hx => hl' x hx)]

/-- Two support witnesses give the same sum. -/
theorem wsum_witness2 {s t : List (Word (Child b))} {f : Word (Child b) → QStar}
    (hs : ∀ x, ¬ InL x s → f x = 𝟘) (ht : ∀ x, ¬ InL x t → f x = 𝟘) : wsum s f = wsum t f :=
  wsum_witness (nodup_dedupL t) hs (fun x hx => ht x (fun h => hx ((mem_dedupL t x).mpr h)))

/-- The total coefficient sum of a finitely supported function. -/
def total (p : FinPot b) : QStar := wsum p.supp p.fn

theorem total_witness (p : FinPot b) {l : List (Word (Child b))} (hl : NodupL l)
    (h : ∀ x, ¬ InL x l → p.fn x = 𝟘) : total p = sumL l p.fn :=
  wsum_witness hl p.vanish h

/-- **B8 for totals**: extensionally equal coefficient functions (arbitrary support witnesses) have
the same total. -/
theorem total_eqv {p q : FinPot b} (h : FinPot.Eqv p q) : total p = total q := by
  unfold total
  rw [wsum_witness2 (t := q.supp) p.vanish (fun x hx => by rw [h x]; exact q.vanish x hx)]
  exact sumL_congr fun x _ => h x

/-- **B7.** The concatenation of two support witnesses is a common support witness. -/
theorem common_witness (p q : FinPot b) (x : Word (Child b)) (hx : ¬ InL x (appL p.supp q.supp)) :
    p.fn x = 𝟘 ∧ q.fn x = 𝟘 :=
  ⟨p.vanish x (fun h => hx (inL_appL_left _ h)), q.vanish x (fun h => hx (inL_appL_right _ h))⟩

/-! ## Barycentric points -/

/-- **A rational barycentric point**: a finitely supported coefficient function (explicit support
witness) with nonnegative coefficients of total `𝟙`. -/
structure BaryPt (b : TreeN) where
  coef : FinPot b
  nonneg : ∀ v, 𝟘 ≤ coef.fn v
  total_one : total coef = 𝟙

/-- Equality of barycentric points: equality of coefficients (support witnesses ignored). -/
def BaryPt.Eqv (p q : BaryPt b) : Prop := FinPot.Eqv p.coef q.coef

theorem BaryPt.Eqv.refl (p : BaryPt b) : BaryPt.Eqv p p := fun _ => rfl

theorem BaryPt.Eqv.symm {p q : BaryPt b} (h : BaryPt.Eqv p q) : BaryPt.Eqv q p := fun x => (h x).symm

theorem BaryPt.Eqv.trans {p q r : BaryPt b} (h₁ : BaryPt.Eqv p q) (h₂ : BaryPt.Eqv q r) :
    BaryPt.Eqv p r := fun x => (h₁ x).trans (h₂ x)

/-- `p` is supported on the face `S` (its rational simplex). -/
def SuppOn (p : BaryPt b) (S : SimplicialFace b) : Prop := ∀ v, ¬ InL v S.verts → p.coef.fn v = 𝟘

/-- **B3** on a face: the coefficients of a point supported on `S` sum to `𝟙` over `S`. -/
theorem total_on_face {p : BaryPt b} {S : SimplicialFace b} (h : SuppOn p S) :
    sumL S.verts p.coef.fn = 𝟙 := by
  rw [← total_witness p.coef S.nodup h]
  exact p.total_one

/-- **B4.** -/
theorem baryPt_nonneg (p : BaryPt b) (v : Word (Child b)) : 𝟘 ≤ p.coef.fn v := p.nonneg v

/-- The empty face carries no barycentric point. -/
theorem not_suppOn_empty (p : BaryPt b) : ¬ SuppOn p emptyFace := fun h => by
  have e := total_on_face h
  exact zero_ne_one e

/-- A point supported on a face makes it nonempty. -/
theorem suppOn_nonempty {p : BaryPt b} {S : SimplicialFace b} (h : SuppOn p S) : FaceNonempty S := by
  cases hS : S.verts with
  | nil =>
    have e := total_on_face h
    rw [hS] at e
    exact absurd e zero_ne_one
  | cons x l => exact ⟨x, by rw [hS]; exact Or.inl rfl⟩

/-- **B5.** The rational simplex depends only on the face up to extensional equality. -/
theorem suppOn_congr {p : BaryPt b} {S T : SimplicialFace b} (hST : FaceEq S T) (h : SuppOn p S) :
    SuppOn p T := fun v hv => h v (fun hS => hv ((hST v).mp hS))

/-- **B6.** A subface realization is contained in the parent-face realization. -/
theorem suppOn_mono {p : BaryPt b} {C S : SimplicialFace b} (hCS : FaceIncl C S) (h : SuppOn p C) :
    SuppOn p S := fun v hv => h v (fun hC => hv (hCS v hC))

/-- **B8.** Being supported on a face depends only on the coefficients. -/
theorem suppOn_eqv {p q : BaryPt b} (hpq : BaryPt.Eqv p q) {S : SimplicialFace b} (h : SuppOn p S) :
    SuppOn q S := fun v hv => by rw [← hpq v]; exact h v hv

/-- **B1.** The vertex `u` as a barycentric point (coefficient `pt u`, support witness `[u]`). -/
def vertexPt (u : Word (Child b)) : BaryPt b where
  coef := ⟨pt u, [u], fun x hx => pt_ne (fun e => hx (Or.inl e))⟩
  nonneg := fun v => pt_nonneg u v
  total_one := by
    show sumL (dedupL [u]) (pt u) = 𝟙
    show pt u u + 𝟘 = 𝟙
    rw [pt_self, add_zero]

theorem vertexPt_suppOn (u : Word (Child b)) : SuppOn (vertexPt u) (vertexFace u) :=
  fun _ hx => pt_ne (fun e => hx (Or.inl e))

/-- **B2.** Every nonempty face has barycentric points. -/
theorem face_has_point {S : SimplicialFace b} (h : FaceNonempty S) : ∃ p : BaryPt b, SuppOn p S :=
  match h with
  | ⟨u, hu⟩ => ⟨vertexPt u, suppOn_mono (vertexFace_incl.mpr hu) (vertexPt_suppOn u)⟩

/-! ## The global edge-coordinate realization -/

/-- **The realization** of a barycentric point in the canonical root-path edge coordinates:
`realize p e = Σ_v p(v) · ecoord v e`. -/
def realize (p : BaryPt b) (e : Word (Child b)) : QStar :=
  wsum p.coef.supp (fun v => p.coef.fn v * ecoord v e)

theorem term_vanish (p : BaryPt b) {l : List (Word (Child b))} (h : ∀ x, ¬ InL x l → p.coef.fn x = 𝟘)
    (e : Word (Child b)) (x : Word (Child b)) (hx : ¬ InL x l) : p.coef.fn x * ecoord x e = 𝟘 := by
  rw [h x hx, zero_mul]

/-- **A1. Support-witness independence** of the realization. -/
theorem realize_witness (p : BaryPt b) {l : List (Word (Child b))} (hl : NodupL l)
    (h : ∀ x, ¬ InL x l → p.coef.fn x = 𝟘) (e : Word (Child b)) :
    realize p e = sumL l (fun v => p.coef.fn v * ecoord v e) :=
  wsum_witness hl (term_vanish p p.coef.vanish e) (term_vanish p h e)

/-- **A1** for two representations of the same coefficients. -/
theorem realize_eqv {p q : BaryPt b} (hpq : BaryPt.Eqv p q) (e : Word (Child b)) :
    realize p e = realize q e := by
  rw [realize_witness p (nodup_dedupL q.coef.supp) (fun x hx => by
    rw [hpq x]; exact q.coef.vanish x (fun h => hx ((mem_dedupL _ x).mpr h))) e]
  exact sumL_congr fun x _ => by rw [hpq x]

/-- **A2.** The realized coordinate function is finitely supported (witness: the root-path edges
of the support). -/
def realizePot (p : BaryPt b) : FinPot b where
  fn := realize p
  supp := bindL sufs p.coef.supp
  vanish := fun e he => by
    unfold realize wsum
    refine sumL_eq_zero fun v hv => ?_
    rw [ecoord_not_mem (fun h => he ((inL_bindL_iff sufs _ e).mpr
      ⟨v, (mem_dedupL _ v).mp hv, h⟩)), mul_zero]

/-- **A3.** The realization of a vertex is its edge-coordinate vector `x_u`. -/
theorem realize_vertex (u e : Word (Child b)) : realize (vertexPt u) e = (xcoord u).fn e := by
  show pt u u * ecoord u e + 𝟘 = ecoord u e
  rw [pt_self, one_mul, add_zero]

/-- **A4.** On a face, the realization is the barycentric combination of the vertex coordinates. -/
theorem realize_on_face {p : BaryPt b} {S : SimplicialFace b} (h : SuppOn p S) (e : Word (Child b)) :
    realize p e = sumL S.verts (fun v => p.coef.fn v * (xcoord v).fn e) :=
  realize_witness p S.nodup h e

/-- **A5. Injectivity of the global realization**: two barycentric points with the same realized
edge coordinates have the same coefficients.  (Proof: `simplex_gluing` on the two duplicate-free
support witnesses, i.e. `affine_indep_general` on their union; both totals are `𝟙`.) -/
theorem realize_injective {p q : BaryPt b} (h : ∀ e, realize p e = realize q e) :
    BaryPt.Eqv p q := by
  have hsum : sumL (dedupL p.coef.supp) p.coef.fn = sumL (dedupL q.coef.supp) q.coef.fn := by
    show total p.coef = total q.coef
    rw [p.total_one, q.total_one]
  obtain ⟨h₁, h₂, h₃⟩ := simplex_gluing (nodup_dedupL p.coef.supp) (nodup_dedupL q.coef.supp)
    p.coef.fn q.coef.fn hsum h
  intro x
  have vp : ¬ InL x (dedupL p.coef.supp) → p.coef.fn x = 𝟘 :=
    fun hx => p.coef.vanish x (fun h' => hx ((mem_dedupL _ x).mpr h'))
  have vq : ¬ InL x (dedupL q.coef.supp) → q.coef.fn x = 𝟘 :=
    fun hx => q.coef.vanish x (fun h' => hx ((mem_dedupL _ x).mpr h'))
  cases hp : memB x (dedupL p.coef.supp) with
  | true =>
    have hxp := (memB_iff _ _).mp hp
    cases hq : memB x (dedupL q.coef.supp) with
    | true => exact h₃ x hxp ((memB_iff _ _).mp hq)
    | false =>
      have hxq := (memB_false_iff _ _).mp hq
      rw [h₁ x hxp hxq, vq hxq]
  | false =>
    have hxp := (memB_false_iff _ _).mp hp
    cases hq : memB x (dedupL q.coef.supp) with
    | true => rw [h₂ x ((memB_iff _ _).mp hq) hxp, vp hxp]
    | false => rw [vp hxp, vq ((memB_false_iff _ _).mp hq)]

/-- Realization equality is exactly coefficient equality. -/
theorem realize_eq_iff (p q : BaryPt b) : (∀ e, realize p e = realize q e) ↔ BaryPt.Eqv p q :=
  ⟨realize_injective, fun h e => realize_eqv h e⟩

/-! ## Face intersections -/

/-- The realized simplex of a face: the coordinate functions realized by points supported on it. -/
def Realization (S : SimplicialFace b) (X : Word (Child b) → QStar) : Prop :=
  ∃ p : BaryPt b, SuppOn p S ∧ ∀ e, realize p e = X e

/-- The realization of the empty face is empty. -/
theorem realization_empty (X : Word (Child b) → QStar) : ¬ Realization emptyFace X :=
  fun ⟨p, hp, _⟩ => not_suppOn_empty p hp

theorem realization_mono {C S : SimplicialFace b} (h : FaceIncl C S) {X : Word (Child b) → QStar}
    (hX : Realization C X) : Realization S X :=
  match hX with | ⟨p, hp, he⟩ => ⟨p, suppOn_mono h hp, he⟩

/-- **Coefficients of a common point vanish off the intersection**: if `p` (on `S`) and `q` (on `T`)
realize the same point, both are supported on `S ∩ T`. -/
theorem common_point_inter {S T : SimplicialFace b} {p q : BaryPt b} (hp : SuppOn p S)
    (hq : SuppOn q T) (h : ∀ e, realize p e = realize q e) :
    SuppOn p (inter S T) ∧ SuppOn q (inter S T) := by
  have hpq := realize_injective h
  have hpT : SuppOn p T := suppOn_eqv hpq.symm hq
  have key : SuppOn p (inter S T) := fun v hv => by
    cases hs : memB v S.verts with
    | false => exact hp v ((memB_false_iff _ _).mp hs)
    | true =>
      cases ht : memB v T.verts with
      | false => exact hpT v ((memB_false_iff _ _).mp ht)
      | true => exact absurd (mem_inter.mpr ⟨(memB_iff _ _).mp hs, (memB_iff _ _).mp ht⟩) hv
  exact ⟨key, suppOn_eqv hpq key⟩

/-- **M12. Face-intersection theorem**: for arbitrary finite faces `S, T` (arbitrary depths, no
common reference, possibly disjoint), `Realization S ∩ Realization T = Realization (S ∩ T)`. -/
theorem realization_inter (S T : SimplicialFace b) (X : Word (Child b) → QStar) :
    (Realization S X ∧ Realization T X) ↔ Realization (inter S T) X := by
  refine ⟨fun ⟨⟨p, hp, hpX⟩, ⟨q, hq, hqX⟩⟩ => ?_, fun h => ⟨realization_mono (inter_incl_left S T) h,
    realization_mono (inter_incl_right S T) h⟩⟩
  exact ⟨p, (common_point_inter hp hq (fun e => (hpX e).trans (hqX e).symm)).1, hpX⟩

/-- Disjoint faces have disjoint realizations. -/
theorem realization_disjoint {S T : SimplicialFace b} (hd : ∀ x, InL x S.verts → ¬ InL x T.verts)
    (X : Word (Child b) → QStar) : ¬ (Realization S X ∧ Realization T X) := fun h => by
  obtain ⟨p, hp, _⟩ := (realization_inter S T X).mp h
  obtain ⟨z, hz⟩ := suppOn_nonempty hp
  exact hd z (mem_inter.mp hz).1 (mem_inter.mp hz).2

/-! ## The unique minimal supporting face -/

/-- Boolean nonvanishing test in the decidable ordered field. -/
def nzB (x : QStar) : Bool :=
  match decEqK x 𝟘 with
  | isTrue _ => false
  | isFalse _ => true

theorem nzB_iff (x : QStar) : nzB x = true ↔ x ≠ 𝟘 := by
  unfold nzB
  cases decEqK x 𝟘 with
  | isTrue h => exact ⟨fun e => (nomatch e), fun h' => absurd h h'⟩
  | isFalse h => exact ⟨fun _ => h, fun _ => rfl⟩

/-- **The positive support** `SuppPlus(p) = {v | p(v) > 0}` as a face (**U1**). -/
def suppPlus (p : BaryPt b) : SimplicialFace b := subFace (fun v => nzB (p.coef.fn v)) (ofList p.coef.supp)

theorem mem_suppPlus {p : BaryPt b} {v : Word (Child b)} : InL v (suppPlus p).verts ↔ 𝟘 < p.coef.fn v := by
  refine Iff.trans mem_subFace ⟨fun h => ?_, fun h => ?_⟩
  · exact lt_of_le_of_ne (p.nonneg v) (fun e => (nzB_iff _).mp h.2 e.symm)
  · have hne : p.coef.fn v ≠ 𝟘 := fun e => ne_of_lt h e.symm
    refine ⟨mem_ofList.mpr ?_, (nzB_iff _).mpr hne⟩
    cases hm : memB v p.coef.supp with
    | true => exact (memB_iff _ _).mp hm
    | false => exact absurd (p.coef.vanish v ((memB_false_iff _ _).mp hm)) hne

/-- **U3.** The point lies in the realization of its positive support. -/
theorem suppOn_suppPlus (p : BaryPt b) : SuppOn p (suppPlus p) := fun v hv => by
  cases decEqK (p.coef.fn v) 𝟘 with
  | isTrue e => exact e
  | isFalse ne => exact absurd (mem_suppPlus.mpr (lt_of_le_of_ne (p.nonneg v) (fun e => ne e.symm))) hv

/-- **U2.** The positive support is nonempty. -/
theorem suppPlus_nonempty (p : BaryPt b) : FaceNonempty (suppPlus p) :=
  suppOn_nonempty (suppOn_suppPlus p)

/-- **U4.** Any face whose realization contains the point contains its positive support. -/
theorem suppPlus_incl {p : BaryPt b} {S : SimplicialFace b} (h : SuppOn p S) :
    FaceIncl (suppPlus p) S := fun v hv => by
  cases hm : memB v S.verts with
  | true => exact (memB_iff _ _).mp hm
  | false =>
    have e := h v ((memB_false_iff _ _).mp hm)
    have hlt := mem_suppPlus.mp hv
    rw [e] at hlt
    exact absurd hlt (lt_irrefl _)

/-- `M` is a minimal supporting face of `p`. -/
def IsMinFace (p : BaryPt b) (M : SimplicialFace b) : Prop :=
  SuppOn p M ∧ ∀ S, SuppOn p S → FaceIncl M S

/-- **M13 (existence).** -/
theorem minFace_exists (p : BaryPt b) : IsMinFace p (suppPlus p) :=
  ⟨suppOn_suppPlus p, fun _ h => suppPlus_incl h⟩

/-- **U5. Uniqueness** of the minimal supporting face (up to extensional face equality). -/
theorem minFace_unique {p : BaryPt b} {M M' : SimplicialFace b} (h : IsMinFace p M)
    (h' : IsMinFace p M') : FaceEq M M' :=
  faceIncl_antisymm (h.2 M' h'.1) (h'.2 M h.1)

theorem isMinFace_iff (p : BaryPt b) (M : SimplicialFace b) : IsMinFace p M ↔ FaceEq M (suppPlus p) :=
  ⟨fun h => minFace_unique h (minFace_exists p),
   fun h => ⟨suppOn_congr (faceEq_symm h) (suppOn_suppPlus p), fun _ hS =>
     faceIncl_trans (fun x hx => (h x).mp hx) (suppPlus_incl hS)⟩⟩

/-- **U6.** The minimal face is independent of the support witness (depends only on coefficients). -/
theorem suppPlus_eqv {p q : BaryPt b} (h : BaryPt.Eqv p q) : FaceEq (suppPlus p) (suppPlus q) :=
  fun v => Iff.trans mem_suppPlus (Iff.trans (by rw [h v]) mem_suppPlus.symm)

/-- **U7.** The minimal face is determined by the realized coordinate point. -/
theorem suppPlus_of_realize {p q : BaryPt b} (h : ∀ e, realize p e = realize q e) :
    FaceEq (suppPlus p) (suppPlus q) := suppPlus_eqv (realize_injective h)

/-! ## Rational relative interiors -/

/-- **The rational relative interior** of a face: strictly positive on `S`, zero outside. -/
def RelInt (p : BaryPt b) (S : SimplicialFace b) : Prop :=
  SuppOn p S ∧ ∀ v, InL v S.verts → 𝟘 < p.coef.fn v

/-- **I1.** Every point lies in the relative interior of its minimal supporting face. -/
theorem relInt_suppPlus (p : BaryPt b) : RelInt p (suppPlus p) :=
  ⟨suppOn_suppPlus p, fun _ hv => mem_suppPlus.mp hv⟩

/-- A relative-interior face is the minimal supporting face. -/
theorem relInt_eq_suppPlus {p : BaryPt b} {S : SimplicialFace b} (h : RelInt p S) :
    FaceEq S (suppPlus p) :=
  faceIncl_antisymm (fun v hv => mem_suppPlus.mpr (h.2 v hv)) (suppPlus_incl h.1)

/-- **I2.** Relative interiors of distinct faces are disjoint: a realized point lying in the
relative interiors of `S` and `T` forces `S = T` extensionally. -/
theorem relInt_disjoint {p q : BaryPt b} {S T : SimplicialFace b} (hp : RelInt p S) (hq : RelInt q T)
    (h : ∀ e, realize p e = realize q e) : FaceEq S T :=
  faceEq_trans (relInt_eq_suppPlus hp)
    (faceEq_trans (suppPlus_of_realize h) (faceEq_symm (relInt_eq_suppPlus hq)))

/-- **I3.** The rational realization is the union of the relative interiors of the nonempty faces. -/
theorem relInt_cover (p : BaryPt b) : ∃ S : SimplicialFace b, FaceNonempty S ∧ RelInt p S :=
  ⟨suppPlus p, suppPlus_nonempty p, relInt_suppPlus p⟩

/-! ## Affine dimension of a finite face -/

/-- The vertices of `S` other than the reference `o`. -/
def dropV (o : Word (Child b)) (S : SimplicialFace b) : List (Word (Child b)) :=
  filterL (fun x => !memB x [o]) S.verts

theorem mem_dropV {o : Word (Child b)} {S : SimplicialFace b} {x : Word (Child b)} :
    InL x (dropV o S) ↔ InL x S.verts ∧ x ≠ o := by
  refine Iff.trans (inL_filterL_iff _ x S.verts) ⟨fun h => ⟨h.1, fun e => ?_⟩, fun h => ⟨h.1, ?_⟩⟩
  · have e2 := h.2
    rw [memB_true (show InL x [o] from Or.inl e)] at e2
    exact nomatch e2
  · show (!memB x [o]) = true
    rw [memB_false (fun (hm : InL x [o]) => Or.elim hm h.2 False.elim)]
    rfl

theorem nodup_dropV (o : Word (Child b)) (S : SimplicialFace b) : NodupL (dropV o S) :=
  nodup_filterL _ S.nodup

theorem filterL_all {α : Type} {p : α → Bool} : (l : List α) → (∀ x, InL x l → p x = true) →
    filterL p l = l
  | [], _ => rfl
  | a :: l, h => by
    rw [filterL_cons_true l (h a (Or.inl rfl)), filterL_all l (fun x hx => h x (Or.inr hx))]

/-- Removing one member of a duplicate-free list lowers the count by exactly one. -/
theorem countL_drop {o : Word (Child b)} : (l : List (Word (Child b))) → NodupL l → InL o l →
    TreeN.succ (countL (filterL (fun x => !memB x [o]) l)) = countL l
  | [], _, h => h.elim
  | a :: l, hl, ho => by
    cases decEq a o with
    | isTrue e =>
      rw [filterL_cons_false l (show (!memB a [o]) = false by
        rw [memB_true (show InL a [o] from Or.inl e)]; rfl)]
      rw [filterL_all l (fun x hx => by
        show (!memB x [o]) = true
        rw [memB_false (fun (hm : InL x [o]) => Or.elim hm (fun e' => hl.1 (by rw [e, ← e']; exact hx))
          False.elim)]
        rfl)]
      rfl
    | isFalse ne =>
      rw [filterL_cons_true l (show (!memB a [o]) = true by
        rw [memB_false (fun (hm : InL a [o]) => Or.elim hm ne False.elim)]; rfl)]
      have ho' : InL o l := Or.elim ho (fun e => absurd e.symm ne) id
      show TreeN.succ (TreeN.succ (countL (filterL (fun x => !memB x [o]) l))) = TreeN.succ (countL l)
      rw [countL_drop l hl.2 ho']

theorem dcoord_self (o e : Word (Child b)) : dcoord o o e = 𝟘 := add_neg_cancel _

/-- **M14 / D1. Affine dimension of a finite face**: for a face `S` and a reference vertex `o ∈ S`,
the `m − 1` difference vectors `x_u − x_o` (`u ∈ S`, `u ≠ o`, where `m` is the number of vertices:
`succ (countL (dropV o S)) = countL S.verts`) are linearly independent, and every realized point
of the simplex of `S` differs from `x_o` by a combination of them.  Hence the affine hull of the
realized simplex has dimension exactly `m − 1`. -/
theorem face_affine_dim (S : SimplicialFace b) {o : Word (Child b)} (ho : InL o S.verts) :
    TreeN.succ (countL (dropV o S)) = countL S.verts ∧ NodupL (dropV o S) ∧
      (∀ mu : Word (Child b) → QStar,
        (∀ e, sumL (dropV o S) (fun u => mu u * dcoord o u e) = 𝟘) →
          ∀ u, InL u (dropV o S) → mu u = 𝟘) ∧
      (∀ p : BaryPt b, SuppOn p S → ∀ e,
        realize p e + -ecoord o e = sumL (dropV o S) (fun u => p.coef.fn u * dcoord o u e)) := by
  refine ⟨countL_drop S.verts S.nodup ho, nodup_dropV o S, fun mu hmu => ?_, fun p hp e => ?_⟩
  · let L : List (Word (Child b)) := o :: dropV o S
    have hL : NodupL L := ⟨fun h => (mem_dropV.mp h).2 rfl, nodup_dropV o S⟩
    let mu' : Word (Child b) → QStar := fun u => (𝟙 + -pt o u) * mu u
    have hmu'o : mu' o = 𝟘 := by
      show (𝟙 + -pt o o) * mu o = 𝟘
      rw [pt_self, add_neg_cancel, zero_mul]
    have hmu'u : ∀ u, InL u (dropV o S) → mu' u = mu u := fun u hu => by
      show (𝟙 + -pt o u) * mu u = mu u
      rw [pt_ne (mem_dropV.mp hu).2, neg_zero, add_zero, one_mul]
    have hrel : ∀ e, sumL L (fun u => mu' u * dcoord o u e) = 𝟘 := fun e => by
      show mu' o * dcoord o o e + sumL (dropV o S) (fun u => mu' u * dcoord o u e) = 𝟘
      rw [dcoord_self, mul_zero, zero_add, sumL_congr (fun u hu => by rw [hmu'u u hu])]
      exact hmu e
    intro u hu
    rw [← hmu'u u hu]
    exact dcoord_lin_indep hL (Or.inl rfl) mu' hmu'o hrel u (Or.inr hu)
  · rw [realize_witness p S.nodup hp e]
    have h1 : ecoord o e = sumL S.verts (fun v => p.coef.fn v * ecoord o e) := by
      rw [sumL_mul_right, total_on_face hp, one_mul]
    rw [h1, ← sumL_sub, sumL_congr (fun v _ => (mul_sub (p.coef.fn v) (ecoord v e) (ecoord o e)).symm)]
    refine (sumL_sub_carrier (nodup_dropV o S) S.nodup (fun x hx => (mem_dropV.mp hx).1)
      (fun x _ hx => ?_)).symm
    cases decEq x o with
    | isTrue ex =>
      show p.coef.fn x * (ecoord x e + -ecoord o e) = 𝟘
      rw [ex, add_neg_cancel, mul_zero]
    | isFalse nx => exact absurd (mem_dropV.mpr ⟨‹InL x S.verts›, nx⟩) hx

/-- The dimension count does not depend on the chosen reference vertex. -/
theorem face_dim_ref_indep (S : SimplicialFace b) {o o' : Word (Child b)} (ho : InL o S.verts)
    (ho' : InL o' S.verts) : countL (dropV o S) = countL (dropV o' S) :=
  TreeN.succ_injective ((face_affine_dim S ho).1.trans (face_affine_dim S ho').1.symm)

/-! ## Arity zero (M15) -/

/-- For `b = 0` the only word is the root. -/
theorem word_zero : (w : Word (Child TreeN.zero)) → w = []
  | [] => rfl
  | c :: _ => (Child.zero_empty c).elim

/-- For `b = 0` the faces are exactly the empty face and the root singleton. -/
theorem face_zero_cases (S : SimplicialFace TreeN.zero) :
    FaceEq S emptyFace ∨ FaceEq S (vertexFace []) := by
  cases hS : S.verts with
  | nil => exact Or.inl fun x => ⟨fun h => by rw [hS] at h; exact h, fun h => False.elim h⟩
  | cons y l =>
    refine Or.inr fun x => ⟨fun _ => mem_vertexFace.mpr (word_zero x), fun _ => ?_⟩
    rw [word_zero x, hS, ← word_zero y]
    exact Or.inl rfl

/-- For `b = 0` every barycentric point is the root vertex point. -/
theorem baryPt_zero (p : BaryPt TreeN.zero) : BaryPt.Eqv p (vertexPt []) := by
  have h1 : p.coef.fn [] = 𝟙 := by
    have e := total_witness p.coef (l := [[]]) ⟨fun h => h, trivial⟩
      (fun x hx => absurd (Or.inl (word_zero x)) hx)
    rw [p.total_one] at e
    rw [e]
    show p.coef.fn [] = p.coef.fn [] + 𝟘
    rw [add_zero]
  intro x
  rw [word_zero x, h1]
  show 𝟙 = pt ([] : Word (Child TreeN.zero)) []
  exact (pt_self _).symm

/-- For `b = 0` the nonempty geometric realization is a single point. -/
theorem realization_zero (X : Word (Child TreeN.zero) → QStar) :
    Realization (vertexFace []) X ↔ ∀ e, X e = (xcoord []).fn e :=
  ⟨fun ⟨p, _, hX⟩ e => by rw [← hX e, ← realize_vertex, realize_eqv (baryPt_zero p)],
   fun h => ⟨vertexPt [], vertexPt_suppOn [], fun e => by rw [realize_vertex, h e]⟩⟩

/-- For `b = 0` every face has at most one vertex. -/
theorem face_zero_count (S : SimplicialFace TreeN.zero) : TreeN.PathLE (countL S.verts) TreeN.one := by
  have hnd := S.nodup
  cases hS : S.verts with
  | nil => exact TreeN.zero_le _
  | cons y l =>
    rw [hS] at hnd
    cases l with
    | nil => exact TreeN.le_refl _
    | cons z l => exact absurd (Or.inl (by rw [word_zero y, word_zero z])) hnd.1

/-- A face is **maximal** if every face containing it is contained in it. -/
def IsMaximal (S : SimplicialFace b) : Prop := ∀ T, FaceIncl S T → FaceIncl T S

/-- For `b = 0` the root singleton is maximal. -/
theorem root_maximal_zero : IsMaximal (vertexFace ([] : Word (Child TreeN.zero))) :=
  fun _ _ x _ => mem_vertexFace.mpr (word_zero x)

/-! ## Arity at least one: unbounded dimension and no maximal faces (M16) -/

theorem depth_chainW (c : Child b) : (n : TreeN) → Word.depth (chainW c n) = n
  | [] => rfl
  | u :: n => by
    cases u
    show TreeN.succ (Word.depth (chainW c n)) = _
    rw [depth_chainW c n]
    rfl

theorem countL_chainL (c : Child b) : (n : TreeN) → countL (chainL c n) = TreeN.succ n
  | [] => rfl
  | u :: n => by
    cases u
    show TreeN.succ (countL (chainL c n)) = _
    rw [countL_chainL c n]
    rfl

/-- The chain face `{[], c, c², …, cⁿ}`. -/
def chainFace (c : Child b) (n : TreeN) : SimplicialFace b := ⟨chainL c n, chainL_nodup c n⟩

/-- **M16. Every finite dimension occurs** (for any arity with a child `c`, in particular `b = 1`):
the chain face of `n + 1` distinct vertices has affine dimension exactly `n` relative to the root
(linearly independent difference vectors, existing `chain_dcoord_indep`). -/
theorem chain_face_dim (c : Child b) (n : TreeN) :
    countL (chainFace c n).verts = TreeN.succ n ∧ countL (dropV [] (chainFace c n)) = n ∧
      (∀ mu : Word (Child b) → QStar,
        (∀ e, sumL (dropV [] (chainFace c n)) (fun u => mu u * dcoord [] u e) = 𝟘) →
          ∀ u, InL u (dropV [] (chainFace c n)) → mu u = 𝟘) := by
  have hd := face_affine_dim (chainFace c n) (chainL_root_mem c n)
  refine ⟨countL_chainL c n, TreeN.succ_injective (hd.1.trans (countL_chainL c n)), hd.2.2.1⟩

/-- **No uniform bound on simplex dimension** when a child exists. -/
theorem no_dim_bound (c : Child b) : ¬ ∃ N : TreeN, ∀ S : SimplicialFace b, TreeN.PathLE (countL S.verts) N :=
  fun ⟨N, h⟩ => by
    have e : TreeN.PathLE (countL (chainL c N)) N := h (chainFace c N)
    rw [countL_chainL] at e
    exact TreeN.not_lt_of_le e (TreeN.lt_succ_self N)

/-- A vertex outside a given face, of depth one more than the maximal depth of the face. -/
def freshVertex (c : Child b) (S : SimplicialFace b) : Word (Child b) :=
  chainW c (TreeN.succ (maxDepth S.verts))

theorem freshVertex_not_mem (c : Child b) (S : SimplicialFace b) :
    ¬ InL (freshVertex c S) S.verts := fun h => by
  have e := depth_le_maxDepth S.verts _ h
  unfold freshVertex at e
  rw [depth_chainW] at e
  exact TreeN.not_lt_of_le e (TreeN.lt_succ_self _)

/-- The face extended by the fresh vertex. -/
def extendFace (c : Child b) (S : SimplicialFace b) : SimplicialFace b :=
  union S (vertexFace (freshVertex c S))

/-- The extension is a strictly larger finite face. -/
theorem extendFace_strict (c : Child b) (S : SimplicialFace b) :
    FaceIncl S (extendFace c S) ∧ ¬ FaceIncl (extendFace c S) S :=
  ⟨union_incl_left _ _, fun h => freshVertex_not_mem c S
    (h _ (union_incl_right _ _ _ (Or.inl rfl)))⟩

/-- **No finite face is maximal** when the alphabet has a child (`b ≥ 1`). -/
theorem no_maximal_face (c : Child b) (S : SimplicialFace b) : ¬ IsMaximal S := fun h =>
  (extendFace_strict c S).2 (h _ (extendFace_strict c S).1)

/-- The same with the arity hypothesis `0 < b` in the intrinsic order. -/
theorem no_maximal_face_of_pos (hb : TreeN.PathLT TreeN.zero b) (S : SimplicialFace b) :
    ¬ IsMaximal S := no_maximal_face (Child.first hb) S

/-! ## What the abstract complex does not recover (§16) -/

/-- The image of a face under a map of addresses. -/
def mapFace (f : Word (Child b) → Word (Child b)) (S : SimplicialFace b) : SimplicialFace b :=
  ofList (mapL f S.verts)

theorem mem_mapFace {f : Word (Child b) → Word (Child b)} {S : SimplicialFace b} {y : Word (Child b)} :
    InL y (mapFace f S).verts ↔ ∃ x, InL x S.verts ∧ y = f x :=
  Iff.trans mem_ofList ⟨inL_mapL_inv, fun ⟨_, hx, e⟩ => by rw [e]; exact inL_mapL f hx⟩

/-- Every relabelling of addresses maps faces to faces and preserves face inclusion. -/
theorem mapFace_incl (f : Word (Child b) → Word (Child b)) {S T : SimplicialFace b}
    (h : FaceIncl S T) : FaceIncl (mapFace f S) (mapFace f T) := fun _ hy =>
  match mem_mapFace.mp hy with
  | ⟨x, hx, e⟩ => mem_mapFace.mpr ⟨x, h x hx, e⟩

/-- An involution of the addresses is an automorphism of the full complex: it preserves and
reflects face inclusion. -/
theorem mapFace_incl_iff {f : Word (Child b) → Word (Child b)} (hf : ∀ x, f (f x) = x)
    (S T : SimplicialFace b) : FaceIncl (mapFace f S) (mapFace f T) ↔ FaceIncl S T := by
  refine ⟨fun h x hx => ?_, mapFace_incl f⟩
  obtain ⟨z, hz, e⟩ := mem_mapFace.mp (h (f x) (mem_mapFace.mpr ⟨x, hx, rfl⟩))
  rw [← hf x, e, hf z]
  exact hz

/-- The transposition of two addresses. -/
def swapW (a a' x : Word (Child b)) : Word (Child b) :=
  match decEq x a with
  | isTrue _ => a'
  | isFalse _ =>
    match decEq x a' with
    | isTrue _ => a
    | isFalse _ => x

theorem swapW_left (a a' : Word (Child b)) : swapW a a' a = a' := by
  unfold swapW
  cases decEq a a with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

theorem swapW_right {a a' : Word (Child b)} (h : a' ≠ a) : swapW a a' a' = a := by
  unfold swapW
  cases decEq a' a with
  | isTrue e => exact absurd e h
  | isFalse _ =>
    cases decEq a' a' with
    | isTrue _ => rfl
    | isFalse h' => exact absurd rfl h'

theorem swapW_other {a a' x : Word (Child b)} (h1 : x ≠ a) (h2 : x ≠ a') : swapW a a' x = x := by
  unfold swapW
  cases decEq x a with
  | isTrue e => exact absurd e h1
  | isFalse _ =>
    cases decEq x a' with
    | isTrue e => exact absurd e h2
    | isFalse _ => rfl

theorem swapW_invol {a a' : Word (Child b)} (h : a' ≠ a) (x : Word (Child b)) :
    swapW a a' (swapW a a' x) = x := by
  cases decEq x a with
  | isTrue e => rw [e, swapW_left, swapW_right h]
  | isFalse n1 =>
    cases decEq x a' with
    | isTrue e => rw [e, swapW_right h, swapW_left]
    | isFalse n2 => rw [swapW_other n1 n2, swapW_other n1 n2]

theorem one_add_one_ne_one : (𝟙 + 𝟙 : QStar) ≠ 𝟙 := fun h => by
  have h2 : 𝟙 + 𝟙 = 𝟙 + (𝟘 : QStar) := by rw [add_zero]; exact h
  exact one_ne_zero' (add_left_cancel h2)

/-- **The abstract face incidence does not recover the tree geometry (§16)**: for a child `c`, the
transposition of the addresses `[c]` and `[c, c]` is an automorphism of the full abstract complex
(it preserves and reflects face inclusion), yet it does not preserve `globalR` (the pair `[]`,
`[c]` has resistance `1`, its image `[]`, `[c, c]` has resistance `2`) nor the parent relation
(`[c]` is a child of `[]`, `[c, c]` is not).  So the resistance geometry, edge coordinates and
tree adjacency are additional structure on the full complex. -/
theorem incidence_not_recover (c : Child b) :
    let σ := swapW ([c] : Word (Child b)) [c, c]
    (∀ x, σ (σ x) = x) ∧ (∀ S T : SimplicialFace b, FaceIncl (mapFace σ S) (mapFace σ T) ↔ FaceIncl S T) ∧
      σ [] = [] ∧ globalR [] [c] = 𝟙 ∧ globalR (σ []) (σ [c]) = 𝟙 + 𝟙 ∧
      globalR (σ []) (σ [c]) ≠ globalR [] [c] ∧ Word.IsParent [] [c] ∧ ¬ Word.IsParent (σ []) (σ [c]) := by
  have hne : ([c, c] : Word (Child b)) ≠ [c] := fun h => nomatch (List.cons.inj h).2
  have h0 : swapW ([c] : Word (Child b)) [c, c] [] = [] :=
    swapW_other (fun h => nomatch h) (fun h => nomatch h)
  have h1 : swapW ([c] : Word (Child b)) [c, c] [c] = [c, c] := swapW_left _ _
  refine ⟨swapW_invol hne, fun S T => mapFace_incl_iff (swapW_invol hne) S T, h0,
    globalR_root_child c, ?_, ?_, ⟨c, rfl⟩, ?_⟩
  · rw [h0, h1]
    exact globalR_root_chain c
  · rw [h0, h1, globalR_root_chain, globalR_root_child]
    exact one_add_one_ne_one
  · rw [h0, h1]
    exact fun ⟨d, e⟩ => nomatch (List.cons.inj e).2

end SComplex

end LocalStar
end
