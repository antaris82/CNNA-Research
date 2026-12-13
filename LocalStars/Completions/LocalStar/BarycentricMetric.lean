module

public import LocalStar.BarycentricRealization
public import LocalStar.EdgeL1Metric
public import Foundation.RealListSums

@[expose] public section

/-!
# Task 30 — the edge-coordinate `L¹` metric and topology of the rational barycentric realization

All scalars are the intrinsic ordered field `QStar`; points are the existing rational barycentric
points `SComplex.BaryPt b` (finitely supported coefficients with an explicit support witness), the
realization is the existing global root-path edge-coordinate realization `realize` / `realizePot`.

**Distance (G1–G8).**  `bdist p q = l1dist (realizePot p) (realizePot q)
= Σ_e |realize p e − realize q e|` (finite sum over the realized supports).
* `bdist_eqv` — independent of the support witnesses (G1, T6); `bdist_symm`, `bdist_nonneg`,
  `bdist_triangle` (G2–G4); `bdist_eq_zero_iff` — zero distance iff `BaryPt.Eqv` (G5, G6; uses the
  existing injectivity `realize_eq_iff`);
* `bdist_vertex` — **S5**: `bdist (vertexPt u) (vertexPt v) = globalR u v` for arbitrary words;
* `bdist_on_face`, `faceDist_incl`, `faceIncl_isometry` — on a face the distance is the finite sum
  over the face edge carrier, and face inclusions are isometries (G7, T4);
* `abs_realize_sub_le`, `realize_continuous` — every edge coordinate is `1`-Lipschitz, hence
  continuous (G8, T3).

**Extensional carrier (§16).**  `BaryPtE b := Quot BaryPt.Eqv`; `bdistE` is the induced distance,
`bdistE_eq_zero_iff` — it is a genuine metric (zero iff equal), and `mk_eq_mk_iff` — two
barycentric structures give the same extensional point iff they are `BaryPt.Eqv`.

**Topology (T1–T6).**  `baryTopology b` (on `BaryPt b`) and `baryTopologyE b` (on `BaryPtE b`) are
the metric topologies (`MetricTop.topology`); `baryOpen_saturated` — open sets never separate two
support witnesses of the same point; `separate_of_not_eqv` — two extensionally different points
have disjoint open neighbourhoods (the positive distance is decided in `QStar`).

**Affine mixing.**  `mixPt p q t` — the point `(1 − t) p + t q`, `realize_mix` (the realization is
affine), `bdist_mix` — `bdist p (mixPt p q t) = t · bdist p q`.
*Task 33 additions*: `bdist_mix_common` — affine distance scaling with a common basepoint,
`bdist (mixPt p u t) (mixPt p v t) = t · bdist u v`; `bdist_mix_le_via` — the perturbation bound
`bdist p (mixPt p q t) ≤ t · (bdist p r + bdist r q)`.

**Weak versus metric topology (S6).**  `weakTopology b` — `U` is weakly open iff for every finite
face `S` its trace on the points supported in `S` is open for the finite coefficient distance
`coefDist S` of that face (the direct-limit topology of the finite rational simplices).
`metric_open_weak_open` — every metric-open set is weakly open; `weak_strictly_finer` — for
`b ≥ 1` (a witnessed child `c`) the set `WeightedU` (all coefficients satisfy
`p(v) · depth(v)² < 1`) is weakly open, contains the root vertex, and is not metric-open.

**Local dimension (S7).**  `local_face_near_vertex`, `local_unbounded_dim_chain` — every metric
ball around a vertex contains relative-interior points of faces containing arbitrary finite faces,
in particular chain faces with `n + 1` vertices for every `n` (local unbounded affine dimension;
this is NOT a topological-dimension theorem).

**Obstruction (S9).**  `bary_not_isolated` — for `b ≥ 1` no point is isolated;
`no_zero_dim_chart_bary` — hence no chart into the one-point model space has nonempty domain.

**Controls.**  Namespace `BaryMetricExamples`: arities `b = 0, 1, 2, 4`, root / parent-child /
siblings / depth-two vertex distances, witness collapse, a genuine non-vertex (midpoint) distance,
separation, weak-versus-metric strictness and local dimension at `b = 4`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace SComplex

open FTree Ground Energy MetricTop EdgeL1

variable {b : TreeN}

/-! ## The distance -/

/-- **The edge-coordinate `L¹` distance** of two rational barycentric points. -/
def bdist (p q : BaryPt b) : QStar := l1dist (realizePot p) (realizePot q)

/-- **G1.** Witness formula: the distance is the finite sum over any duplicate-free list outside of
which both realizations vanish. -/
theorem bdist_witness (p q : BaryPt b) {l : List (Word (Child b))} (hl : NodupL l)
    (hp : ∀ e, ¬ InL e l → realize p e = 𝟘) (hq : ∀ e, ¬ InL e l → realize q e = 𝟘) :
    bdist p q = sumL l (fun e => abs (realize p e + -realize q e)) :=
  l1dist_witness _ _ hl hp hq

/-- **G1/T6.** The distance depends only on the extensional points. -/
theorem bdist_eqv {p p' q q' : BaryPt b} (hp : BaryPt.Eqv p p') (hq : BaryPt.Eqv q q') :
    bdist p q = bdist p' q' :=
  l1dist_eqv (fun e => realize_eqv hp e) (fun e => realize_eqv hq e)

/-- **G2.** -/
theorem bdist_symm (p q : BaryPt b) : bdist p q = bdist q p := l1dist_symm _ _

/-- **G3.** -/
theorem bdist_nonneg (p q : BaryPt b) : 𝟘 ≤ bdist p q := l1dist_nonneg _ _

theorem bdist_self (p : BaryPt b) : bdist p p = 𝟘 := l1dist_self _

/-- **G4.** -/
theorem bdist_triangle (p q r : BaryPt b) : bdist p r ≤ bdist p q + bdist q r :=
  l1dist_triangle _ _ _

/-- **G5/G6.** Zero distance is exactly extensional equality of barycentric points. -/
theorem bdist_eq_zero_iff (p q : BaryPt b) : bdist p q = 𝟘 ↔ BaryPt.Eqv p q :=
  (l1dist_eq_zero_iff _ _).trans (realize_eq_iff p q)

/-- Extensionally different points are at a strictly positive distance (decided in `QStar`). -/
theorem bdist_pos_of_not_eqv {p q : BaryPt b} (h : ¬ BaryPt.Eqv p q) : 𝟘 < bdist p q :=
  lt_of_le_of_ne (bdist_nonneg p q) (fun e => h ((bdist_eq_zero_iff p q).mp e.symm))

/-- **S5. Vertex resistance compatibility**: the `L¹` distance of two vertex points is the global
unit-edge effective resistance. -/
theorem bdist_vertex (u v : Word (Child b)) : bdist (vertexPt u) (vertexPt v) = globalR u v :=
  l1dist_of_ecoord (fun e => (realize_vertex u e).trans (xcoord_fn u e))
    (fun e => (realize_vertex v e).trans (xcoord_fn v e))

/-- The packaged pseudo-distance on `BaryPt b`. -/
def baryDist (b : TreeN) : PseudoDist (BaryPt b) QStar where
  d := bdist
  self := bdist_self
  symm := bdist_symm
  nonneg := bdist_nonneg
  tri := bdist_triangle

/-- **The edge-coordinate metric topology** on rational barycentric points. -/
def baryTopology (b : TreeN) : Topology (BaryPt b) := MetricTop.topology (baryDist b)

/-- **T6.** Open sets are saturated for `BaryPt.Eqv`: no open set separates two support witnesses
of the same barycentric point. -/
theorem baryOpen_saturated {U : BaryPt b → Prop} (hU : (baryTopology b).IsOpen U) {p q : BaryPt b}
    (hpq : BaryPt.Eqv p q) (hp : U p) : U q :=
  open_saturated (baryDist b) hU hp ((bdist_eq_zero_iff p q).mpr hpq)

/-- **T1.** Metric balls are open. -/
theorem bary_ball_open (p : BaryPt b) (k : TreeN) :
    (baryTopology b).IsOpen (fun q => bdist p q < eps k) :=
  ball_open (baryDist b) p k

/-- **T2.** Two extensionally different points have disjoint open neighbourhoods. -/
theorem separate_of_not_eqv {p q : BaryPt b} (h : ¬ BaryPt.Eqv p q) :
    ∃ U V : BaryPt b → Prop, (baryTopology b).IsOpen U ∧ (baryTopology b).IsOpen V ∧ U p ∧ V q ∧
      ∀ z, U z → V z → False :=
  separate_of_pos (baryDist b) (bdist_pos_of_not_eqv h)

/-- **G8.** Every edge coordinate of the realization is `1`-Lipschitz. -/
theorem abs_realize_sub_le (p q : BaryPt b) (e : Word (Child b)) :
    abs (realize p e + -realize q e) ≤ bdist p q :=
  abs_le_l1dist _ _ e

/-- **T3.** Every edge coordinate of the realization is continuous into `QStar` with its metric
topology. -/
theorem realize_continuous (e : Word (Child b)) :
    Topology.ContinuousOn (baryTopology b) (MetricTop.topology (absDist QStar))
      (fun p => realize p e) (fun _ => True) :=
  continuous_of_lipschitz (fun p q => abs_realize_sub_le p q e)

/-! ## The extensional point carrier -/

/-- **Extensional barycentric points**: the quotient of `BaryPt b` by `BaryPt.Eqv`. -/
def BaryPtE (b : TreeN) : Type := Quot (@BaryPt.Eqv b)

/-- The class of a barycentric structure. -/
def BaryPtE.mk (p : BaryPt b) : BaryPtE b := Quot.mk _ p

/-- The induced distance on extensional points. -/
def bdistE : BaryPtE b → BaryPtE b → QStar :=
  Quot.lift (fun p => Quot.lift (fun q => bdist p q) (fun _ _ h => bdist_eqv (BaryPt.Eqv.refl p) h))
    (fun _ _ h => funext (Quot.ind fun q => bdist_eqv h (BaryPt.Eqv.refl q)))

theorem bdistE_mk (p q : BaryPt b) : bdistE (BaryPtE.mk p) (BaryPtE.mk q) = bdist p q := rfl

/-- **The extensional carrier does not distinguish support witnesses**, and distinguishes
everything else. -/
theorem mk_eq_mk_iff (p q : BaryPt b) : BaryPtE.mk p = BaryPtE.mk q ↔ BaryPt.Eqv p q := by
  constructor
  · intro h
    have e := congrArg (bdistE (BaryPtE.mk p)) h
    rw [bdistE_mk, bdistE_mk, bdist_self] at e
    exact (bdist_eq_zero_iff p q).mp e.symm
  · intro h
    exact Quot.sound h

/-- **The induced distance is a metric**: zero iff the extensional points are equal. -/
theorem bdistE_eq_zero_iff (x y : BaryPtE b) : bdistE x y = 𝟘 ↔ x = y := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  exact (bdist_eq_zero_iff p q).trans (mk_eq_mk_iff p q).symm

/-- The packaged metric on extensional points. -/
def baryDistE (b : TreeN) : PseudoDist (BaryPtE b) QStar where
  d := bdistE
  self := fun x => by
    induction x using Quot.ind with | mk p => exact bdist_self p
  symm := fun x y => by
    induction x using Quot.ind with | mk p => ?_
    induction y using Quot.ind with | mk q => exact bdist_symm p q
  nonneg := fun x y => by
    induction x using Quot.ind with | mk p => ?_
    induction y using Quot.ind with | mk q => exact bdist_nonneg p q
  tri := fun x y z => by
    induction x using Quot.ind with | mk p => ?_
    induction y using Quot.ind with | mk q => ?_
    induction z using Quot.ind with | mk r => exact bdist_triangle p q r

/-- **The metric topology on extensional barycentric points.** -/
def baryTopologyE (b : TreeN) : Topology (BaryPtE b) := MetricTop.topology (baryDistE b)

/-- The class map is an isometry, so the topology of `BaryPt b` is the pull-back of the topology
of the extensional carrier. -/
theorem mk_isometry : Isometry (baryDist b) (baryDistE b) BaryPtE.mk := fun _ _ => rfl

/-- **T2 on the extensional carrier**: distinct points (decided through the distance) are
separated by disjoint open sets. -/
theorem separateE {x y : BaryPtE b} (h : x ≠ y) :
    ∃ U V : BaryPtE b → Prop, (baryTopologyE b).IsOpen U ∧ (baryTopologyE b).IsOpen V ∧ U x ∧
      V y ∧ ∀ z, U z → V z → False :=
  separate_of_pos (baryDistE b)
    (lt_of_le_of_ne ((baryDistE b).nonneg x y) (fun e => h ((bdistE_eq_zero_iff x y).mp e.symm)))

/-! ## Finite faces -/

/-- The face-local distance: the finite sum over the edge carrier of the face. -/
def faceDist (S : SimplicialFace b) (p q : BaryPt b) : QStar :=
  sumL (edgeCarrier S.verts) (fun e => abs (realize p e + -realize q e))

theorem realize_vanish_face {p : BaryPt b} {S : SimplicialFace b} (h : SuppOn p S)
    (e : Word (Child b)) (he : ¬ InL e (edgeCarrier S.verts)) : realize p e = 𝟘 := by
  rw [realize_on_face h e]
  exact sumL_eq_zero fun v hv => by rw [xcoord_fn, ecoord_vanish_carrier hv e he, mul_zero]

/-- **G7.** On a face the global distance is the face-local finite sum. -/
theorem bdist_on_face {p q : BaryPt b} {S : SimplicialFace b} (hp : SuppOn p S) (hq : SuppOn q S) :
    bdist p q = faceDist S p q :=
  bdist_witness p q (Green.nodup_nubL _) (realize_vanish_face hp) (realize_vanish_face hq)

/-- **G7.** Face inclusion does not change the face-local distance. -/
theorem faceDist_incl {C S : SimplicialFace b} (hCS : FaceIncl C S) {p q : BaryPt b}
    (hp : SuppOn p C) (hq : SuppOn q C) : faceDist C p q = faceDist S p q := by
  rw [← bdist_on_face hp hq, bdist_on_face (suppOn_mono hCS hp) (suppOn_mono hCS hq)]

/-- The points of the rational simplex of a face. -/
def FacePt (S : SimplicialFace b) : Type := { p : BaryPt b // SuppOn p S }

/-- The face-local pseudo-distance on the rational simplex of `S`. -/
def faceDistP (S : SimplicialFace b) : PseudoDist (FacePt S) QStar where
  d := fun p q => faceDist S p.1 q.1
  self := fun p => by rw [← bdist_on_face p.2 p.2]; exact bdist_self _
  symm := fun p q => by rw [← bdist_on_face p.2 q.2, ← bdist_on_face q.2 p.2]; exact bdist_symm _ _
  nonneg := fun p q => by rw [← bdist_on_face p.2 q.2]; exact bdist_nonneg _ _
  tri := fun p q r => by
    rw [← bdist_on_face p.2 r.2, ← bdist_on_face p.2 q.2, ← bdist_on_face q.2 r.2]
    exact bdist_triangle _ _ _

/-- **T4.** The inclusion of the rational simplex of `S` into all barycentric points is an
isometry for the face-local distance; hence the subspace topology on every finite face is the
face-local metric topology. -/
theorem facePt_isometry (S : SimplicialFace b) :
    Isometry (faceDistP S) (baryDist b) (fun p : FacePt S => p.1) := fun p q =>
  bdist_on_face p.2 q.2

/-- **T4.** A face inclusion `C ⊆ S` is an isometry of the rational simplices. -/
theorem faceIncl_isometry {C S : SimplicialFace b} (hCS : FaceIncl C S) :
    Isometry (faceDistP C) (faceDistP S)
      (fun p : FacePt C => (⟨p.1, suppOn_mono hCS p.2⟩ : FacePt S)) := fun p q =>
  (faceDist_incl hCS p.2 q.2).symm

/-- **T4.** Restricting a globally open set to a face gives a face-open set. -/
theorem face_restrict_open (S : SimplicialFace b) {U : BaryPt b → Prop}
    (hU : (baryTopology b).IsOpen U) :
    (MetricTop.topology (faceDistP S)).IsOpen (fun p : FacePt S => U p.1) :=
  isometry_preimage_open (facePt_isometry S) hU

/-- **T5.** Every barycentric point lies in the rational simplex (indeed the relative interior) of
a nonempty finite face (existing `relInt_cover`). -/
theorem point_in_face (p : BaryPt b) : ∃ S : SimplicialFace b, FaceNonempty S ∧ SuppOn p S :=
  match relInt_cover p with
  | ⟨S, hS, h⟩ => ⟨S, hS, h.1⟩

/-! ## Affine mixing -/

theorem add_nonneg' {x y : QStar} (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x + y := by
  have := add_le_add hx hy
  rw [zero_add] at this
  exact this

theorem one_sub_nonneg {t : QStar} (h1 : t ≤ 𝟙) : 𝟘 ≤ 𝟙 + -t := sub_nonneg_of_le h1

/-- The coefficients `(1 − t) p + t q`. -/
def mixCoef (p q : BaryPt b) (t : QStar) : FinPot b where
  fn := fun x => (𝟙 + -t) * p.coef.fn x + t * q.coef.fn x
  supp := appL p.coef.supp q.coef.supp
  vanish := fun x hx => by
    rw [p.coef.vanish x (fun h => hx (inL_appL_left _ h)),
      q.coef.vanish x (fun h => hx (inL_appL_right _ h)), mul_zero, mul_zero, add_zero]

theorem dedup_vanish_left (p q : BaryPt b) (x : Word (Child b))
    (hx : ¬ InL x (dedupL (appL p.coef.supp q.coef.supp))) : p.coef.fn x = 𝟘 :=
  p.coef.vanish x (fun h => hx ((mem_dedupL _ x).mpr (inL_appL_left _ h)))

theorem dedup_vanish_right (p q : BaryPt b) (x : Word (Child b))
    (hx : ¬ InL x (dedupL (appL p.coef.supp q.coef.supp))) : q.coef.fn x = 𝟘 :=
  q.coef.vanish x (fun h => hx ((mem_dedupL _ x).mpr (inL_appL_right _ h)))

theorem mixCoef_vanish (p q : BaryPt b) (t : QStar) (x : Word (Child b))
    (hx : ¬ InL x (dedupL (appL p.coef.supp q.coef.supp))) : (mixCoef p q t).fn x = 𝟘 := by
  show (𝟙 + -t) * p.coef.fn x + t * q.coef.fn x = 𝟘
  rw [dedup_vanish_left p q x hx, dedup_vanish_right p q x hx, mul_zero, mul_zero, add_zero]

/-- **The mixed point** `(1 − t) p + t q` for `0 ≤ t ≤ 1`. -/
def mixPt (p q : BaryPt b) (t : QStar) (h0 : 𝟘 ≤ t) (h1 : t ≤ 𝟙) : BaryPt b where
  coef := mixCoef p q t
  nonneg := fun v =>
    add_nonneg' (mul_nonneg (one_sub_nonneg h1) (p.nonneg v)) (mul_nonneg h0 (q.nonneg v))
  total_one := by
    have hl := nodup_dedupL (appL p.coef.supp q.coef.supp)
    rw [total_witness _ hl (mixCoef_vanish p q t)]
    show sumL _ (fun x => (𝟙 + -t) * p.coef.fn x + t * q.coef.fn x) = 𝟙
    rw [sumL_add, sumL_mul_left, sumL_mul_left, ← total_witness p.coef hl (dedup_vanish_left p q),
      ← total_witness q.coef hl (dedup_vanish_right p q), p.total_one, q.total_one, mul_one,
      mul_one, add_assoc, neg_add_cancel, add_zero]

theorem mixPt_coef (p q : BaryPt b) (t : QStar) (h0 : 𝟘 ≤ t) (h1 : t ≤ 𝟙) (x : Word (Child b)) :
    (mixPt p q t h0 h1).coef.fn x = (𝟙 + -t) * p.coef.fn x + t * q.coef.fn x := rfl

/-- **The realization is affine.** -/
theorem realize_mix (p q : BaryPt b) (t : QStar) (h0 : 𝟘 ≤ t) (h1 : t ≤ 𝟙) (e : Word (Child b)) :
    realize (mixPt p q t h0 h1) e = (𝟙 + -t) * realize p e + t * realize q e := by
  have hl := nodup_dedupL (appL p.coef.supp q.coef.supp)
  rw [realize_witness _ hl (mixCoef_vanish p q t) e, realize_witness p hl (dedup_vanish_left p q) e,
    realize_witness q hl (dedup_vanish_right p q) e, ← sumL_mul_left, ← sumL_mul_left, ← sumL_add]
  refine sumL_congr fun x _ => ?_
  rw [mixPt_coef, right_distrib, mul_assoc, mul_assoc]

theorem mix_sub (a c t : QStar) : a + -((𝟙 + -t) * a + t * c) = t * (a + -c) := by
  rw [right_distrib, one_mul, neg_mul, mul_sub, neg_add, neg_add, neg_neg, ← add_assoc a (-a + t * a), ← add_assoc a (-a) (t * a),
    add_neg_cancel, zero_add]

/-- **Distance along a segment**: `bdist p ((1 − t) p + t q) = t · bdist p q`. -/
theorem bdist_mix (p q : BaryPt b) (t : QStar) (h0 : 𝟘 ≤ t) (h1 : t ≤ 𝟙) :
    bdist p (mixPt p q t h0 h1) = t * bdist p q := by
  have hl := Green.nodup_nubL (appL (realizePot p).supp (realizePot q).supp)
  have vp := carrier_vanish_left (realizePot p) (realizePot q)
  have vq := carrier_vanish_right (realizePot p) (realizePot q)
  rw [bdist_witness p (mixPt p q t h0 h1) hl vp (fun e he => by
      rw [realize_mix, show realize p e = 𝟘 from vp e he, show realize q e = 𝟘 from vq e he,
        mul_zero, mul_zero, add_zero]),
    bdist_witness p q hl vp vq, ← sumL_mul_left]
  refine sumL_congr fun e _ => ?_
  rw [realize_mix, mix_sub, abs_mul, abs_of_zero_le h0]

/-! ### Task 33 §M1. Affine distance scaling with a common basepoint -/

/-- Pointwise identity behind the affine scaling formula:
`((1 − t) a + t x) − ((1 − t) a + t y) = t (x − y)`. -/
theorem mix_common_sub (a x y t : QStar) :
    (𝟙 + -t) * a + t * x + -((𝟙 + -t) * a + t * y) = t * (x + -y) := by
  rw [neg_add, add_add_add_comm, add_neg_cancel, zero_add, mul_sub]

/-- **M1. Affine distance scaling**: for a common basepoint `p` and `0 ≤ t ≤ 1`,
`bdist ((1 − t) p + t u) ((1 − t) p + t v) = t · bdist u v`. -/
theorem bdist_mix_common (p u v : BaryPt b) (t : QStar) (h0 : 𝟘 ≤ t) (h1 : t ≤ 𝟙) :
    bdist (mixPt p u t h0 h1) (mixPt p v t h0 h1) = t * bdist u v := by
  have hl := Green.nodup_nubL (appL (realizePot p).supp (appL (realizePot u).supp (realizePot v).supp))
  have vp : ∀ e, ¬ InL e (Green.nubL (appL (realizePot p).supp
      (appL (realizePot u).supp (realizePot v).supp))) → realize p e = 𝟘 := fun e he =>
    (realizePot p).vanish e (fun h => he ((Green.mem_nubL e _).mpr (inL_appL_left _ h)))
  have vu : ∀ e, ¬ InL e (Green.nubL (appL (realizePot p).supp
      (appL (realizePot u).supp (realizePot v).supp))) → realize u e = 𝟘 := fun e he =>
    (realizePot u).vanish e (fun h => he ((Green.mem_nubL e _).mpr
      (inL_appL_right _ (inL_appL_left _ h))))
  have vv : ∀ e, ¬ InL e (Green.nubL (appL (realizePot p).supp
      (appL (realizePot u).supp (realizePot v).supp))) → realize v e = 𝟘 := fun e he =>
    (realizePot v).vanish e (fun h => he ((Green.mem_nubL e _).mpr
      (inL_appL_right _ (inL_appL_right _ h))))
  rw [bdist_witness _ _ hl
      (fun e he => by rw [realize_mix, vp e he, vu e he, mul_zero, mul_zero, add_zero])
      (fun e he => by rw [realize_mix, vp e he, vv e he, mul_zero, mul_zero, add_zero]),
    bdist_witness u v hl vu vv, ← sumL_mul_left]
  refine sumL_congr fun e _ => ?_
  rw [realize_mix, realize_mix, mix_common_sub, abs_mul, abs_of_zero_le h0]

/-- **Perturbation bound**: `bdist p ((1 − t) p + t q) ≤ t · (bdist p r + bdist r q)` for every
auxiliary point `r` (triangle inequality through `r` together with `bdist_mix`). -/
theorem bdist_mix_le_via (p q r : BaryPt b) (t : QStar) (h0 : 𝟘 ≤ t) (h1 : t ≤ 𝟙) :
    bdist p (mixPt p q t h0 h1) ≤ t * (bdist p r + bdist r q) := by
  rw [bdist_mix]
  exact mul_le_mul_of_nonneg_left h0 (bdist_triangle p r q)

/-! ### Task 33 §M1 end -/

/-! ## The weak (finite-simplex) topology and the comparison with the metric topology -/

/-- The barycentric-coefficient `L¹` distance on a face. -/
def coefDist (S : SimplicialFace b) (p q : BaryPt b) : QStar :=
  sumL S.verts (fun v => abs (p.coef.fn v + -q.coef.fn v))

/-- **Weak openness**: on the rational simplex of every finite face, `U` is open for the
coefficient distance of that face (the direct-limit / weak topology generated by the finite
simplices, each carrying its finite-dimensional coefficient topology). -/
def WeakOpen (U : BaryPt b → Prop) : Prop :=
  ∀ (S : SimplicialFace b) (p : BaryPt b), SuppOn p S → U p →
    ∃ k : TreeN, ∀ q, SuppOn q S → coefDist S p q < eps k → U q

/-- **The weak topology** of the rational simplicial complex. -/
def weakTopology (b : TreeN) : Topology (BaryPt b) where
  IsOpen := WeakOpen
  isOpen_univ := fun _ _ _ _ => ⟨TreeN.zero, fun _ _ _ => True.intro⟩
  isOpen_inter := fun U V hU hV S p hp h => by
    obtain ⟨k1, h1⟩ := hU S p hp h.1
    obtain ⟨k2, h2⟩ := hV S p hp h.2
    exact ⟨TreeN.maxN k1 k2, fun q hq hd =>
      ⟨h1 q hq (lt_of_lt_of_le hd (eps_le_eps (TreeN.le_maxN_left _ _))),
        h2 q hq (lt_of_lt_of_le hd (eps_le_eps (TreeN.le_maxN_right _ _)))⟩⟩
  isOpen_union := fun _ F hF S p hp h => by
    obtain ⟨i, hi⟩ := h
    obtain ⟨k, hk⟩ := hF i S p hp hi
    exact ⟨k, fun q hq hd => ⟨i, hk q hq hd⟩⟩

theorem abs_sumL_le' {α : Type} (l : List α) (f : α → QStar) :
    abs (sumL l f) ≤ sumL l (fun x => abs (f x)) := by
  induction l with
  | nil => rw [sumL_nil, sumL_nil, abs_zero]; exact TOField.le_refl _
  | cons a l ih => exact le_trans (abs_add _ _) (add_le_add_left _ ih)

theorem sumL_ecoord_carrier {L : List (Word (Child b))} {v : Word (Child b)} (hv : InL v L) :
    sumL (edgeCarrier L) (fun e => ecoord v e) = depthQ v := by
  rw [← gcoord_self v, gcoord_eq_carrier hv v]
  exact sumL_congr fun e _ => (ind_mul_self _).symm

theorem realize_sub_on_face {p q : BaryPt b} {S : SimplicialFace b} (hp : SuppOn p S)
    (hq : SuppOn q S) (e : Word (Child b)) :
    realize p e + -realize q e = sumL S.verts (fun v => (p.coef.fn v + -q.coef.fn v) * ecoord v e) := by
  rw [realize_on_face hp e, realize_on_face hq e, ← sumL_sub]
  exact sumL_congr fun v _ => (sub_mul _ _ _).symm

/-- **Face comparison**: on a face `S`, the edge-coordinate distance is bounded by the coefficient
distance times the total depth `Σ_{v ∈ S} depth v`. -/
theorem bdist_le_coef {p q : BaryPt b} {S : SimplicialFace b} (hp : SuppOn p S) (hq : SuppOn q S) :
    bdist p q ≤ sumL S.verts (fun v => depthQ v) * coefDist S p q := by
  rw [bdist_on_face hp hq]
  unfold faceDist coefDist
  have h1 : ∀ e, InL e (edgeCarrier S.verts) → abs (realize p e + -realize q e) ≤
      sumL S.verts (fun v => abs (p.coef.fn v + -q.coef.fn v) * ecoord v e) := by
    intro e _
    rw [realize_sub_on_face hp hq e]
    refine le_trans (abs_sumL_le' _ _) (le_of_eq (sumL_congr fun v _ => ?_))
    rw [abs_mul, abs_of_zero_le (show 𝟘 ≤ ecoord v e from ind_nonneg _)]
  refine le_trans (sumL_le h1) ?_
  rw [sumL_swap, ← sumL_mul_left]
  refine sumL_le fun v hv => ?_
  rw [sumL_mul_left, sumL_ecoord_carrier hv]
  exact le_trans (mul_le_mul_of_nonneg_left (abs_nonneg _)
    (le_sumL_of_mem (h := fun v => depthQ v) depthQ_nonneg hv)) (le_of_eq (mul_comm _ _))

theorem mul_lt_mul_left_pos {a x y : QStar} (ha : 𝟘 < a) (h : x < y) : a * x < a * y := fun hle =>
  h (by
    have := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos ha)) hle
    rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel' (ne_of_lt ha).symm, one_mul, one_mul] at this)

theorem lt_add_one_self (x : QStar) : x < x + 𝟙 := lt_add_of_pos_right zero_lt_one

/-- **Metric-open sets are weakly open**: the weak topology is finer than the edge-coordinate metric
topology. -/
theorem metric_open_weak_open {U : BaryPt b → Prop} (hU : (baryTopology b).IsOpen U) :
    WeakOpen U := by
  intro S p hp hUp
  obtain ⟨k, hk⟩ := hU p hUp
  obtain ⟨M, hMe⟩ : ∃ M, M = sumL S.verts (fun v => depthQ v) := ⟨_, rfl⟩
  have hM : 𝟘 ≤ M := by rw [hMe]; exact sumL_nonneg fun v _ => depthQ_nonneg v
  have hM1 : 𝟘 < M + 𝟙 := lt_of_le_of_lt hM (lt_add_one_self M)
  obtain ⟨j, hj⟩ := exists_eps_lt (mul_pos (eps_pos k) (inv_pos hM1))
  refine ⟨j, fun q hq hd => hk q ?_⟩
  show bdist p q < eps k
  have hc : 𝟘 ≤ coefDist S p q := sumL_nonneg fun _ _ => abs_nonneg _
  have e1 : (M + 𝟙) * (eps k * inv (M + 𝟙)) = eps k := by
    rw [mul_comm (eps k), ← mul_assoc, mul_inv_cancel' (ne_of_lt hM1).symm, one_mul]
  have h2 : M * coefDist S p q ≤ (M + 𝟙) * coefDist S p q := by
    rw [right_distrib, one_mul]
    have := add_le_add_left (M * coefDist S p q) hc
    rw [add_zero] at this
    exact this
  have h3 := bdist_le_coef hp hq
  rw [← hMe] at h3
  refine lt_of_le_of_lt (le_trans h3 h2) ?_
  rw [← e1]
  exact lt_trans (mul_lt_mul_left_pos hM1 hd) (mul_lt_mul_left_pos hM1 hj)

/-- A single dyadic precision below finitely many positive numbers. -/
theorem exists_eps_below {α : Type} (g : α → QStar) :
    (l : List α) → (∀ x, InL x l → 𝟘 < g x) → ∃ j : TreeN, ∀ x, InL x l → eps j < g x
  | [], _ => ⟨TreeN.zero, fun _ h => h.elim⟩
  | a :: l, h => by
    obtain ⟨j1, hj1⟩ := exists_eps_lt (h a (Or.inl rfl))
    obtain ⟨j2, hj2⟩ := exists_eps_below g l (fun x hx => h x (Or.inr hx))
    refine ⟨TreeN.maxN j1 j2, fun x hx => ?_⟩
    cases hx with
    | inl e => rw [e]; exact lt_of_le_of_lt (eps_le_eps (TreeN.le_maxN_left _ _)) hj1
    | inr hx => exact lt_of_le_of_lt (eps_le_eps (TreeN.le_maxN_right _ _)) (hj2 x hx)

theorem weight_bound {a x W : QStar} (hW : 𝟘 ≤ W)
    (hx : abs (x + -a) < (𝟙 + -(a * W)) * inv (W + 𝟙)) : x * W < 𝟙 := by
  have hW1 : 𝟘 < W + 𝟙 := lt_of_le_of_lt hW (lt_add_one_self W)
  have e1 : x * W = a * W + (x + -a) * W := by
    rw [sub_mul, add_comm (x * W), ← add_assoc, add_neg_cancel, zero_add]
  have h2 : (x + -a) * W ≤ abs (x + -a) * (W + 𝟙) :=
    le_trans (mul_le_mul_of_nonneg_right hW (le_abs_self _))
      (mul_le_mul_of_nonneg_left (abs_nonneg _) (le_of_lt (lt_add_one_self W)))
  have h3 : abs (x + -a) * (W + 𝟙) < 𝟙 + -(a * W) := by
    have := mul_lt_mul_left_pos hW1 hx
    rw [mul_comm (W + 𝟙) ((𝟙 + -(a * W)) * inv (W + 𝟙)), mul_assoc,
      inv_mul_cancel' (ne_of_lt hW1).symm, mul_one, mul_comm] at this
    exact this
  rw [e1]
  have h4 := add_lt_add_of_le_of_lt (le_refl (a * W)) (lt_of_le_of_lt h2 h3)
  rw [add_comm (𝟙 : QStar), ← add_assoc, add_neg_cancel, zero_add] at h4
  exact h4

/-- The separating set: all coefficients satisfy `p(v) · depth(v)² < 1`. -/
def WeightedU (p : BaryPt b) : Prop := ∀ v, p.coef.fn v * (depthQ v * depthQ v) < 𝟙

/-- The separating set is weakly open (only the finitely many vertices of a face are constrained on
that face). -/
theorem weightedU_weakOpen : WeakOpen (WeightedU (b := b)) := by
  intro S p hp hU
  obtain ⟨j, hj⟩ := exists_eps_below
    (fun v => (𝟙 + -(p.coef.fn v * (depthQ v * depthQ v))) * inv (depthQ v * depthQ v + 𝟙)) S.verts
    (fun v _ => mul_pos (pos_sub_of_lt (hU v)) (inv_pos (lt_of_le_of_lt
      (mul_nonneg (depthQ_nonneg v) (depthQ_nonneg v)) (lt_add_one_self _))))
  refine ⟨j, fun q hq hd v => ?_⟩
  cases hm : memB v S.verts with
  | true =>
    have hv := (memB_iff _ _).mp hm
    have h1 : abs (q.coef.fn v + -p.coef.fn v) <
        (𝟙 + -(p.coef.fn v * (depthQ v * depthQ v))) * inv (depthQ v * depthQ v + 𝟙) :=
      lt_of_le_of_lt (le_trans (le_of_eq (abs_sub_comm _ _))
        (le_sumL_of_mem (h := fun v => abs (p.coef.fn v + -q.coef.fn v)) (fun _ => abs_nonneg _) hv))
        (lt_trans hd (hj v hv))
    exact weight_bound (mul_nonneg (depthQ_nonneg v) (depthQ_nonneg v)) h1
  | false =>
    rw [hq v ((memB_false_iff _ _).mp hm), zero_mul]
    exact zero_lt_one

theorem weightedU_root : WeightedU (vertexPt ([] : Word (Child b))) := by
  intro v
  cases v with
  | nil =>
    show pt ([] : Word (Child b)) [] * (𝟘 * 𝟘) < 𝟙
    rw [mul_zero, mul_zero]
    exact zero_lt_one
  | cons c w =>
    show pt ([] : Word (Child b)) (c :: w) * (depthQ (c :: w) * depthQ (c :: w)) < 𝟙
    rw [pt_ne (a := ([] : Word (Child b))) (x := c :: w) (fun h => nomatch h), zero_mul]
    exact zero_lt_one

/-- `globalR [] w = depth w`. -/
theorem globalR_root_left (w : Word (Child b)) : globalR [] w = depthQ w := by
  rw [globalR_coord, gcoord_self, gcoord_self]
  show 𝟘 + depthQ w + -((𝟙 + 𝟙) * 𝟘) = depthQ w
  rw [zero_add, mul_zero, neg_zero, add_zero]

/-- Near the root vertex there are points outside the separating set: the mixed point
`(1 − t)·[] + t·w` with `depth w = 2^j`, `t = 4^{-j}` is at distance `eps j` from the root vertex
and has weighted coefficient exactly `1` at `w`. -/
theorem weighted_witness (w : Word (Child b)) (j : TreeN) (hD : depthQ w = natCast (twoPow j)) :
    ∃ q : BaryPt b, bdist (vertexPt []) q = eps j ∧ ¬ WeightedU q := by
  have hw : w ≠ [] := fun h => by
    rw [h] at hD
    exact ne_of_lt (natCast_twoPow_pos (K := QStar) j) hD
  have h0 : 𝟘 ≤ eps (K := QStar) j * eps j := mul_nonneg (eps_nonneg j) (eps_nonneg j)
  have h1 : eps (K := QStar) j * eps j ≤ 𝟙 :=
    le_trans (le_trans (mul_le_mul_of_nonneg_left (eps_nonneg j) (eps_le_one j))
      (le_of_eq (mul_one _))) (eps_le_one j)
  have hED : eps (K := QStar) j * natCast (twoPow j) = 𝟙 := by
    rw [mul_comm]
    exact natCast_twoPow_mul_eps j
  refine ⟨mixPt (vertexPt []) (vertexPt w) (eps j * eps j) h0 h1, ?_, fun h => ?_⟩
  · rw [bdist_mix, bdist_vertex, globalR_root_left, hD, mul_assoc, hED, mul_one]
  · have hv := h w
    rw [mixPt_coef, show (vertexPt ([] : Word (Child b))).coef.fn w = 𝟘 from pt_ne hw,
      show (vertexPt w).coef.fn w = 𝟙 from pt_self w, mul_zero, zero_add, mul_one, hD,
      mul_mul_mul_comm, hED, mul_one] at hv
    exact lt_irrefl _ hv

/-- **The separating set is not metric-open** (arity at least one, witnessed by a child `c`). -/
theorem weightedU_not_open (c : Child b) : ¬ (baryTopology b).IsOpen (WeightedU (b := b)) := by
  intro hU
  obtain ⟨k, hk⟩ := hU _ weightedU_root
  obtain ⟨q, hq1, hq2⟩ := weighted_witness (chainW c (twoPow (TreeN.succ k))) (TreeN.succ k)
    (by rw [depthQ_eq_natCast, depth_chainW])
  exact hq2 (hk q (by show bdist (vertexPt []) q < eps k; rw [hq1]; exact eps_succ_lt k))

/-- **S6. Weak versus metric topology**: for every arity `b ≥ 1` (witness `c : Child b`) the weak
finite-simplex topology is **strictly finer** than the edge-coordinate metric topology. -/
theorem weak_strictly_finer (c : Child b) :
    (∀ U, (baryTopology b).IsOpen U → (weakTopology b).IsOpen U) ∧
      ∃ U, (weakTopology b).IsOpen U ∧ ¬ (baryTopology b).IsOpen U :=
  ⟨fun _ hU => metric_open_weak_open hU, WeightedU, weightedU_weakOpen, weightedU_not_open c⟩

/-! ## Local affine dimension -/

theorem sumL_one_count {α : Type} : (l : List α) → sumL l (fun _ => (𝟙 : QStar)) = natCast (countL l)
  | [] => rfl
  | _ :: l => by
    show 𝟙 + sumL l (fun _ => (𝟙 : QStar)) = 𝟙 + natCast (countL l)
    rw [sumL_one_count l]

theorem count_pos_of_nonempty {S : SimplicialFace b} (h : FaceNonempty S) :
    𝟘 < natCast (K := QStar) (countL S.verts) := by
  obtain ⟨x, hx⟩ := h
  cases hS : S.verts with
  | nil => rw [hS] at hx; exact hx.elim
  | cons y l =>
    show 𝟘 < 𝟙 + natCast (countL l)
    exact lt_of_lt_of_le zero_lt_one (by
      have := add_le_add_left (𝟙 : QStar) (natCast_nonneg (countL l))
      rw [add_zero] at this
      exact this)

/-- The barycentric coefficient `1 / |S|` on the vertices of `S` (and `0` elsewhere). -/
def uniformFn (S : SimplicialFace b) (v : Word (Child b)) : QStar :=
  inv (natCast (countL S.verts)) * ind (memB v S.verts)

theorem uniformFn_out {S : SimplicialFace b} {v : Word (Child b)} (hv : ¬ InL v S.verts) :
    uniformFn S v = 𝟘 := by
  unfold uniformFn
  rw [memB_false hv]
  exact mul_zero _

theorem uniformFn_in {S : SimplicialFace b} {v : Word (Child b)} (hv : InL v S.verts) :
    uniformFn S v = inv (natCast (countL S.verts)) := by
  unfold uniformFn
  rw [memB_true hv, ind_true, mul_one]

/-- The barycentre of a nonempty face: coefficient `1 / |S|` on every vertex of `S`. -/
def uniformPt (S : SimplicialFace b) (h : FaceNonempty S) : BaryPt b where
  coef := ⟨uniformFn S, S.verts, fun _ hx => uniformFn_out hx⟩
  nonneg := fun _ => mul_nonneg (le_of_lt (inv_pos (count_pos_of_nonempty h))) (ind_nonneg _)
  total_one := by
    rw [total_witness _ S.nodup (fun _ hx => uniformFn_out hx)]
    show sumL S.verts (uniformFn S) = 𝟙
    rw [sumL_congr (g := fun _ => inv (natCast (countL S.verts)) * (𝟙 : QStar))
        (fun v hv => by rw [uniformFn_in hv, mul_one]),
      sumL_mul_left, sumL_one_count, inv_mul_cancel' (ne_of_lt (count_pos_of_nonempty h)).symm]

theorem uniformPt_relInt (S : SimplicialFace b) (h : FaceNonempty S) : RelInt (uniformPt S h) S :=
  ⟨fun _ hv => uniformFn_out hv, fun v hv => by
    show 𝟘 < uniformFn S v
    rw [uniformFn_in hv]
    exact inv_pos (count_pos_of_nonempty h)⟩

/-- **S7. Local unbounded affine dimension.**  Every metric ball around every vertex point meets the
relative interior of a simplex containing any prescribed nonempty face `S` (in particular faces of
arbitrarily high dimension, see `local_unbounded_dim_chain`). -/
theorem local_face_near_vertex (u : Word (Child b)) (k : TreeN) (S : SimplicialFace b)
    (hS : FaceNonempty S) :
    ∃ (q : BaryPt b) (T : SimplicialFace b), bdist (vertexPt u) q < eps k ∧ RelInt q T ∧
      FaceIncl S T := by
  let r := uniformPt S hS
  have hB : 𝟘 < bdist (vertexPt u) r + 𝟙 :=
    lt_of_le_of_lt (bdist_nonneg _ _) (lt_add_one_self _)
  obtain ⟨j, hj⟩ := exists_eps_lt (mul_pos (eps_pos k) (inv_pos hB))
  have h0 : 𝟘 ≤ eps (K := QStar) (TreeN.succ j) := eps_nonneg _
  have hlt1 : eps (K := QStar) (TreeN.succ j) < 𝟙 := lt_of_lt_of_le (eps_succ_lt j) (eps_le_one j)
  refine ⟨mixPt (vertexPt u) r (eps (TreeN.succ j)) h0 (le_of_lt hlt1), union (vertexFace u) S,
    ?_, ⟨fun v hv => ?_, fun v hv => ?_⟩, union_incl_right _ _⟩
  · rw [bdist_mix]
    have e1 : (bdist (vertexPt u) r + 𝟙) * (eps k * inv (bdist (vertexPt u) r + 𝟙)) = eps k := by
      rw [mul_comm (eps k), ← mul_assoc, mul_inv_cancel' (ne_of_lt hB).symm, one_mul]
    have h2 : eps (TreeN.succ j) * bdist (vertexPt u) r ≤
        eps (TreeN.succ j) * (bdist (vertexPt u) r + 𝟙) :=
      mul_le_mul_of_nonneg_left h0 (le_of_lt (lt_add_one_self _))
    refine lt_of_le_of_lt h2 ?_
    rw [mul_comm, ← e1]
    exact mul_lt_mul_left_pos hB (lt_trans (eps_succ_lt j) hj)
  · have hvu : v ≠ u := fun e => hv (mem_union.mpr (Or.inl (by rw [e]; exact Or.inl rfl)))
    have hvS : ¬ InL v S.verts := fun h' => hv (mem_union.mpr (Or.inr h'))
    rw [mixPt_coef, show (vertexPt u).coef.fn v = 𝟘 from pt_ne hvu, (uniformPt_relInt S hS).1 v hvS,
      mul_zero, mul_zero, add_zero]
  · have ht : 𝟘 < 𝟙 + -eps (K := QStar) (TreeN.succ j) := pos_sub_of_lt hlt1
    rw [mixPt_coef]
    cases mem_union.mp hv with
    | inl hu =>
      have e : v = u := hu.elim id (fun h' => h'.elim)
      rw [e, show (vertexPt u).coef.fn u = 𝟙 from pt_self u, mul_one]
      exact lt_of_lt_of_le ht (by
        have := add_le_add_left (𝟙 + -eps (K := QStar) (TreeN.succ j)) (mul_nonneg h0 (r.nonneg u))
        rw [add_zero] at this
        exact this)
    | inr hvS =>
      exact lt_of_lt_of_le (mul_pos (eps_pos _) ((uniformPt_relInt S hS).2 v hvS)) (by
        have := add_le_add_right (eps (K := QStar) (TreeN.succ j) * r.coef.fn v)
          (mul_nonneg (le_of_lt ht) ((vertexPt u).nonneg v))
        rw [zero_add] at this
        exact this)

/-- **S7 with explicit dimension**: for every arity with a child `c`, every vertex `u`, every
radius `eps k` and every `n`, the ball contains a point in the relative interior of a simplex that
contains the `n`-dimensional chain simplex (`n + 1` affinely independent vertices,
`chain_face_dim`). -/
theorem local_unbounded_dim_chain (c : Child b) (u : Word (Child b)) (k n : TreeN) :
    ∃ (q : BaryPt b) (T : SimplicialFace b), bdist (vertexPt u) q < eps k ∧ RelInt q T ∧
      FaceIncl (chainFace c n) T ∧ countL (chainFace c n).verts = TreeN.succ n :=
  match local_face_near_vertex u k (chainFace c n)
      ⟨[], chainL_root_mem c n⟩ with
  | ⟨q, T, h1, h2, h3⟩ => ⟨q, T, h1, h2, h3, (chain_face_dim c n).1⟩

/-! ## A concrete local obstruction: no isolated points, no zero-dimensional charts -/

/-- Every metric ball around every barycentric point contains an extensionally different point
(arity at least one): mix in a little of a fresh vertex. -/
theorem exists_near_not_eqv (c : Child b) (p : BaryPt b) (k : TreeN) :
    ∃ q : BaryPt b, bdist p q < eps k ∧ ¬ BaryPt.Eqv p q := by
  let w := freshVertex c (suppPlus p)
  have hw : p.coef.fn w = 𝟘 :=
    le_antisymm (le_of_not_lt (fun h => freshVertex_not_mem c (suppPlus p) (mem_suppPlus.mpr h)))
      (p.nonneg w)
  have hB : 𝟘 < bdist p (vertexPt w) + 𝟙 := lt_of_le_of_lt (bdist_nonneg _ _) (lt_add_one_self _)
  obtain ⟨j, hj⟩ := exists_eps_lt (mul_pos (eps_pos k) (inv_pos hB))
  have h0 : 𝟘 ≤ eps (K := QStar) j := eps_nonneg _
  refine ⟨mixPt p (vertexPt w) (eps j) h0 (eps_le_one j), ?_, fun h => ?_⟩
  · rw [bdist_mix]
    have e1 : (bdist p (vertexPt w) + 𝟙) * (eps k * inv (bdist p (vertexPt w) + 𝟙)) = eps k := by
      rw [mul_comm (eps k), ← mul_assoc, mul_inv_cancel' (ne_of_lt hB).symm, one_mul]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h0 (le_of_lt (lt_add_one_self _))) ?_
    rw [mul_comm, ← e1]
    exact mul_lt_mul_left_pos hB hj
  · have e := h w
    rw [mixPt_coef, hw, show (vertexPt w).coef.fn w = 𝟙 from pt_self w, mul_zero, zero_add,
      mul_one] at e
    exact ne_of_lt (eps_pos (K := QStar) j) e

/-- **No isolated points** in the edge-coordinate metric topology (arity at least one). -/
theorem bary_not_isolated (c : Child b) (p : BaryPt b) : ¬ (baryTopology b).IsolatedPoint p := by
  intro h
  obtain ⟨k, hk⟩ := h p rfl
  obtain ⟨q, hq, hne⟩ := exists_near_not_eqv c p k
  have e : q = p := hk q hq
  rw [e] at hne
  exact hne (BaryPt.Eqv.refl p)

/-- **S9. No zero-dimensional chart**: no nonempty open subset of the rational barycentric
realization (metric topology, arity at least one) is homeomorphic to an open subset of the
one-point model space. -/
theorem no_zero_dim_chart_bary (c : Child b) (ch : Topology.Chart (baryTopology b) Topology.pointTopology)
    (hx : ∃ x, ch.U x) : False := by
  obtain ⟨x, hxU⟩ := hx
  obtain ⟨k, hk⟩ := ch.U_open x hxU
  obtain ⟨q, hq, hne⟩ := exists_near_not_eqv c x k
  have hqU : ch.U q := hk q hq
  have e : x = q := by
    rw [← ch.gf x hxU, ← ch.gf q hqU]
  rw [e] at hne
  exact hne (BaryPt.Eqv.refl q)

/-! ## Relocated interfaces (Task 32C import-depth repair)

Relocated unchanged (same fully qualified names, arguments, types and values) so that the Task 32C
real-flow module `LocalStar.BarycentricRealFlow` can use them below the import-depth budget:
the finite real sums / absolute value of `TreeR QStar` (from `LocalStar.BarycentricRealCoordinates`)
and the finite depth shells `shellL` (from `LocalStar.BarycentricFlowFinite`). -/

section RelocatedTask32C

open TreeN (PathLE PathLT succ maxN)
open Word (depth)

/-! ## Finite sums and absolute values in `TreeR QStar` -/

/-! Finite real sums and the embedding lemma live in Foundation.RealListSums. -/

theorem abs_abs_sub_le (a c : QStar) : abs (abs a + -abs c) ≤ abs (a + -c) := by
  apply abs_le_of
  · have h := abs_le_abs_add_abs_sub c a
    rw [abs_sub_comm c a] at h
    have h2 := neg_le_neg (sub_le_of_le_add (le_trans h (le_of_eq (add_comm _ _))))
    rw [neg_sub'] at h2
    exact h2
  · exact sub_le_of_le_add (le_trans (abs_le_abs_add_abs_sub a c) (le_of_eq (add_comm _ _)))

/-- Representative-wise absolute value of rational Cauchy data. -/
def absSeq (c : CSeq QStar) : CSeq QStar :=
  ⟨fun n => abs (c.seq n), c.mod, fun k m n hm hn => le_trans (abs_abs_sub_le _ _) (c.isMod k m n hm hn)⟩

/-- **The absolute value of `TreeR QStar`.** -/
def absR : TreeR QStar → TreeR QStar :=
  TreeR.lift1 absSeq fun _ _ h k => by
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => le_trans (abs_abs_sub_le _ _) (hN n hn)⟩

theorem absR_ofQ (q : QStar) : absR (TreeR.ofQ q) = TreeR.ofQ (abs q) :=
  TreeR.mkR_sound (seqEquiv_of_eq fun _ => rfl)
/-! ## Finite depth shells -/

/-- The words of depth in `(N, j + N]` (levels `N+1, …, N+j`). -/
def shellL (b N : TreeN) : TreeN → List (Word (Child b))
  | [] => []
  | _ :: j => appL (shellL b N j) (levelL b (succ (j + N)))

theorem mem_shellL (N : TreeN) {e : Word (Child b)} : (j : TreeN) →
    (InL e (shellL b N j) ↔ PathLT N (depth e) ∧ PathLE (depth e) (j + N))
  | [] => by
    constructor
    · intro h; exact h.elim
    · intro ⟨h1, h2⟩
      exact absurd (TreeN.lt_of_lt_of_le h1 h2) (TreeN.lt_irrefl N)
  | u :: j => by
    cases u
    show InL e (appL (shellL b N j) (levelL b (succ (j + N)))) ↔
      PathLT N (depth e) ∧ PathLE (depth e) (succ (j + N))
    constructor
    · intro h
      cases inL_appL_cases _ _ h with
      | inl h' =>
        obtain ⟨a1, a2⟩ := (mem_shellL N j).mp h'
        exact ⟨a1, TreeN.le_trans a2 (TreeN.le_of_lt (TreeN.lt_succ_self _))⟩
      | inr h' =>
        rw [(mem_levelL _ e).mp h']
        exact ⟨TreeN.lt_succ_of_le (TreeN.le_add_left N j), TreeN.le_refl _⟩
    · intro ⟨h1, h2⟩
      cases le_succ_cases h2 with
      | inl h' => exact inL_appL_left _ ((mem_shellL N j).mpr ⟨h1, h'⟩)
      | inr e' => exact inL_appL_right _ ((mem_levelL _ e).mpr e')

theorem nodup_shellL (N : TreeN) : (j : TreeN) → NodupL (shellL b N j)
  | [] => trivial
  | u :: j => by
    cases u
    show NodupL (appL (shellL b N j) (levelL b (succ (j + N))))
    refine nodup_appL_of_disj _ _ (nodup_shellL N j) (nodup_levelL _) (fun x h1 h2 => ?_)
    have a1 := ((mem_shellL N j).mp h1).2
    rw [(mem_levelL _ x).mp h2] at a1
    exact TreeN.not_lt_of_le a1 (TreeN.lt_succ_self _)

/-! ### Root-path coordinate facts (from `LocalStar.BarycentricFlowFinite`) -/

theorem flow_depth_le_appL : (k e : Word (Child b)) → PathLE (depth e) (depth (appL k e))
  | [], _ => TreeN.le_refl _
  | _ :: k, e => TreeN.le_trans (flow_depth_le_appL k e) (TreeN.le_of_lt (TreeN.lt_succ_self _))

theorem flow_depth_le_of_mem_sufs {u e : Word (Child b)} (h : InL e (sufs u)) :
    PathLE (depth e) (depth u) := by
  obtain ⟨_, k, hk⟩ := (mem_sufs e u).mp h
  rw [hk]
  exact flow_depth_le_appL k e

/-- An edge deeper than a vertex is not on its root path. -/
theorem flow_ecoord_zero_of_depth_lt {u e : Word (Child b)} (h : PathLT (depth u) (depth e)) :
    ecoord u e = 𝟘 :=
  ecoord_not_mem fun hm => TreeN.not_lt_of_le (flow_depth_le_of_mem_sufs hm) h

theorem flow_ecoord_nonneg (u e : Word (Child b)) : 𝟘 ≤ ecoord u e := by
  unfold ecoord
  cases memB e (sufs u)
  · exact le_refl _
  · exact zero_le_one

theorem ecoord_cons_split (d : Child b) (u e : Word (Child b)) :
    ecoord (d :: u) e = pt (d :: u) e + ecoord u e := by
  show ind (decide (e = d :: u) || memB e (sufs u)) = ind (decide (e = d :: u)) + ind (memB e (sufs u))
  match decEq e (d :: u) with
  | isTrue h =>
    rw [decide_eq_true h, memB_false (by rw [h]; exact (nodup_sufs (d :: u)).1)]
    show (𝟙 : QStar) = 𝟙 + 𝟘
    rw [add_zero]
  | isFalse h =>
    rw [decide_eq_false h]
    show ind (memB e (sufs u)) = 𝟘 + ind (memB e (sufs u))
    rw [zero_add]

theorem sumC_pt_cons (d : Child b) (u v : Word (Child b)) :
    sumC b (fun c => pt (d :: u) (c :: v)) = pt u v := by
  rw [sumC_congr (g := fun c => pt c d * pt u v) (fun c => by rw [pt_cons_cons, mul_comm, pt_comm d c])]
  exact sumC_pt_child d _

/-- **One-vertex conservation**: for a nonempty edge `v`, the root path of `u` contains `v` iff
`u = v` or it contains exactly one child edge `c :: v`. -/
theorem ecoord_flow {v : Word (Child b)} (hv : v ≠ []) : (u : Word (Child b)) →
    ecoord u v = pt v u + sumC b (fun c => ecoord u (c :: v))
  | [] => by
    have h0 : sumC b (fun c => ecoord ([] : Word (Child b)) (c :: v)) = 𝟘 := sumC_eq_zero fun _ => rfl
    rw [h0, add_zero, pt_ne (fun e => hv e.symm)]
    rfl
  | d :: u => by
    rw [ecoord_cons_split, ecoord_flow hv u,
      sumC_congr (g := fun c => pt (d :: u) (c :: v) + ecoord u (c :: v))
        (fun c => ecoord_cons_split d u (c :: v)), sumC_add, sumC_pt_cons, ← add_assoc, ← add_assoc,
      pt_comm (d :: u) v, pt_comm v u]

/-- **One-vertex root normalization**: every vertex is the root or lies below exactly one first-level
edge. -/
theorem ecoord_root_flow : (u : Word (Child b)) → (𝟙 : QStar) = pt [] u + sumC b (fun c => ecoord u [c])
  | [] => by
    have h0 : sumC b (fun c => ecoord ([] : Word (Child b)) [c]) = 𝟘 := sumC_eq_zero fun _ => rfl
    rw [h0, add_zero, pt_self]
  | d :: u => by
    rw [sumC_congr (g := fun c => pt (d :: u) [c] + ecoord u [c]) (fun c => ecoord_cons_split d u [c]),
      sumC_add, sumC_pt_cons, pt_ne (a := ([] : Word (Child b))) (fun e : d :: u = [] => nomatch e),
      zero_add, pt_comm u []]
    exact ecoord_root_flow u

theorem nonempty_of_level {n : TreeN} {v : Word (Child b)} (h : InL v (levelL b (succ n))) :
    v ≠ [] := fun e => by
  rw [e] at h
  have h2 := (mem_levelL _ _).mp h
  exact TreeN.succ_ne_zero n h2.symm

/-- The root address carries no edge coordinate. -/
theorem realize_root_zero (p : BaryPt b) : realize p [] = 𝟘 :=
  sumL_eq_zero fun v _ => by
    rw [ecoord_not_mem (fun h => ((mem_sufs [] v).mp h).1 rfl), mul_zero]

end RelocatedTask32C

/-! ## Regression examples (Task 30)

The barycentric chain already has the maximal admitted import depth, so the concrete controls of
the barycentric metric live here rather than in a separate test module. -/

namespace BaryMetricExamples

open FTree

def u1 : Child TreeN.one := ⟨TreeN.zero, by decide⟩
def d0 : Child TreeN.two := ⟨TreeN.zero, by decide⟩
def d1 : Child TreeN.two := ⟨TreeN.one, by decide⟩
abbrev four : TreeN := TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
def h0 : Child four := ⟨TreeN.zero, by decide⟩
def h1 : Child four := ⟨TreeN.one, by decide⟩

theorem d0_ne_d1 : d0 ≠ d1 := by decide
theorem h0_ne_h1 : h0 ≠ h1 := by decide

/-- `b = 1`: root to child. -/
theorem test_b1_root_child : bdist (vertexPt ([] : Word (Child TreeN.one))) (vertexPt [u1]) = 𝟙 := by
  rw [bdist_vertex, globalR_root_child]

/-- `b = 2`: root to child (the root vertex is included). -/
theorem test_b2_root_child : bdist (vertexPt ([] : Word (Child TreeN.two))) (vertexPt [d0]) = 𝟙 := by
  rw [bdist_vertex, globalR_root_child]

/-- `b = 2`: a nonroot parent-child pair. -/
theorem test_b2_parent_child : bdist (vertexPt [d0]) (vertexPt [d1, d0]) = 𝟙 := by
  rw [bdist_vertex, globalR_parent_child]

/-- `b = 2`: two sibling vertices are at distance `2`. -/
theorem test_b2_siblings : bdist (vertexPt [d0]) (vertexPt [d1]) = 𝟙 + 𝟙 := by
  rw [bdist_vertex]
  exact globalR_siblings [] d0_ne_d1

/-- `b = 2`: a depth-two vertex is at distance `2` from the root. -/
theorem test_b2_depth_two : bdist (vertexPt ([] : Word (Child TreeN.two))) (vertexPt [d0, d0]) = 𝟙 + 𝟙 := by
  rw [bdist_vertex]
  exact globalR_root_chain d0

/-- `b = 4`: siblings at distance `2`, and the distance is nonzero. -/
theorem test_b4_siblings : bdist (vertexPt [h0]) (vertexPt [h1]) = 𝟙 + 𝟙 := by
  rw [bdist_vertex]
  exact globalR_siblings [] h0_ne_h1

theorem test_b4_nonzero : bdist (vertexPt [h0]) (vertexPt [h1]) ≠ 𝟘 := fun e =>
  h0_ne_h1 (List.cons.inj ((globalR_eq_zero_iff _ _).mp (by rw [← bdist_vertex]; exact e))).1

/-- `b = 0`: every two barycentric points are at distance `0` (the complex is a single vertex). -/
theorem test_b0_trivial (p q : BaryPt TreeN.zero) : bdist p q = 𝟘 := by
  rw [bdist_eqv (baryPt_zero p) (baryPt_zero q)]
  exact bdist_self _

/-- The vertex `u` presented with the longer support witness `[u, w]`. -/
def vertexPtW {b : TreeN} (u w : Word (Child b)) : BaryPt b where
  coef := ⟨pt u, [u, w], fun _ hx => pt_ne (fun e => hx (Or.inl e))⟩
  nonneg := fun v => pt_nonneg u v
  total_one := by
    rw [total_witness _ (l := [u]) ⟨fun h => h, trivial⟩ (fun _ hx => pt_ne (fun e => hx (Or.inl e)))]
    show pt u u + 𝟘 = 𝟙
    rw [pt_self, add_zero]

/-- **Different support witnesses, same point**: the two structures differ, are `BaryPt.Eqv`, have
distance `0` and define the same extensional point. -/
theorem test_witness_collapse :
    (vertexPtW [d0] []).coef.supp ≠ (vertexPt [d0]).coef.supp ∧
      BaryPt.Eqv (vertexPtW [d0] []) (vertexPt [d0]) ∧
      bdist (vertexPtW [d0] []) (vertexPt [d0]) = 𝟘 ∧
      BaryPtE.mk (vertexPtW [d0] []) = BaryPtE.mk (vertexPt [d0]) :=
  ⟨(fun h => nomatch (List.cons.inj h).2), (fun _ => rfl), (bdist_eq_zero_iff _ _).mpr (fun _ => rfl),
    (mk_eq_mk_iff _ _).mpr (fun _ => rfl)⟩

theorem half_nonneg : 𝟘 ≤ eps (K := QStar) TreeN.one := eps_nonneg _
theorem half_le_one : eps (K := QStar) TreeN.one ≤ 𝟙 := eps_le_one _

/-- **A genuine non-vertex distance**: the midpoint of the edge `[] — [d0]` is at distance `1/2`
from the root vertex. -/
theorem test_b2_midpoint :
    bdist (vertexPt []) (mixPt (vertexPt []) (vertexPt [d0]) (eps TreeN.one) half_nonneg half_le_one) =
      eps TreeN.one := by
  rw [bdist_mix, test_b2_root_child, mul_one]

/-- Two distinct vertices are separated by disjoint open sets of the metric topology. -/
theorem test_b2_separated :
    ∃ U V : BaryPt TreeN.two → Prop, (baryTopology TreeN.two).IsOpen U ∧
      (baryTopology TreeN.two).IsOpen V ∧ U (vertexPt []) ∧ V (vertexPt [d0]) ∧
      ∀ z, U z → V z → False :=
  separate_of_pos (baryDist TreeN.two) (by
    show 𝟘 < bdist (vertexPt []) (vertexPt [d0])
    rw [test_b2_root_child]
    exact zero_lt_one)

/-- `b = 1` already has a weak topology strictly finer than the metric topology. -/
theorem test_b1_weak_strict :
    ∃ U, (weakTopology TreeN.one).IsOpen U ∧ ¬ (baryTopology TreeN.one).IsOpen U :=
  (weak_strictly_finer u1).2

/-- `b = 4`: local unbounded dimension at the vertex `[h0]`. -/
theorem test_b4_local_dim (k n : TreeN) :
    ∃ (q : BaryPt four) (T : SimplicialFace four), bdist (vertexPt [h0]) q < eps k ∧ RelInt q T ∧
      FaceIncl (chainFace h1 n) T ∧ countL (chainFace h1 n).verts = TreeN.succ n :=
  local_unbounded_dim_chain h1 [h0] k n

end BaryMetricExamples

end SComplex

end LocalStar

end
