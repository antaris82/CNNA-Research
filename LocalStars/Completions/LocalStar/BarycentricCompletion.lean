module

public import LocalStar.BarycentricMetric
public import LocalStar.TreeRBounds

@[expose] public section

/-!
# Task 31 — the constructive metric completion of the extensional barycentric metric space

Base carrier: the Task 30 extensional rational barycentric points `BaryPtE b` with the `QStar`-valued
metric `bdistE` (not reconstructed here).  Scalars of the completed distance: the existing real
carrier `TreeR QStar` (quotient of modulated rational Cauchy data `CSeq QStar`).

**Cauchy data (§5).**  `BaryCSeq b` — a sequence `seq : TreeN → BaryPtE b` with an explicit modulus
`mod : TreeN → TreeN` and the dyadic Cauchy condition `BaryModulus`:
`mod k ≤ m, n → bdistE (seq m) (seq n) ≤ eps k`.

**Equivalence (§6).**  `BaryCEquiv p q` — for every precision `k` there is `N` with
`bdistE (p.seq n) (q.seq n) ≤ eps k` for all `n ≥ N`.  `baryCEquiv_refl/symm/trans` (C1–C3),
`baryCEquiv_of_seq_eq` (C4: the modulus is irrelevant), `constB_equiv_iff` (C5).

**Completion (§7).**  `BaryComplete b := Quot BaryCEquiv`; `embedBary x` is the class of the constant
sequence `constB x`; `embedBary_injective`, `embedBary_eq_iff`, `embed_mk_eqv` (E1–E6).

**Distance (§8).**  `distSeq p q` — the rational distance sequence with the explicit modulus
`k ↦ max (p.mod (k+1)) (q.mod (k+1))` (from the triangle inequality `bdistE_sub_le`);
`completedDist : BaryComplete b → BaryComplete b → TreeR QStar` (a double `Quot.lift`, no
representative selection).  D1/D2 are the well-definedness of the lift and `mk_eq_of_seq_eq`;
`completedDist_symm` (D3), `completedDist_nonneg` (D4), `completedDist_triangle` (D5),
`completedDist_eq_zero_iff` (D6, D7: a genuine metric, separation proved),
`completedDist_embed` (D8: `= ofQ (bdistE x y)`), `completedDist_vertex` (vertex resistance).

**Density and limits (§9).**  `dist_embed_seq_le` — late terms of the specified representative are
`eps k`-close to its class; `embed_seq_converges` (every supplied Cauchy sequence of rational points
has the limit `mk p`); `embed_dense`.

**Tracked completeness (§10).**  `BaryTower b` — completion points given by explicit
representatives `rep i` together with an external modulus `ν` for their completed distances;
`BaryTower.diag` (the modulus-adjusted diagonal, explicit rational modulus), `BaryTower.limit`,
`tower_converges`, `tower_limit_unique`.  `BaryLifting b` — the (unproved) principle that every
class sequence has a representative sequence; `complete_of_lifting` is the exact conditional
unrestricted completeness theorem.

**Topology (§18).**  `completionTopology b` (balls `CBall` of radius `ofQ (eps k)`), `cball_open`,
`embed_continuous` (T1), `induced_open_iff` (T2/T3: the subspace topology of the embedded rational
points is `baryTopologyE`), `embed_dense_open` (T4), `separate_of_apart`, `not_nbhd_indist`,
`separate_embed` (T5), `face_embed_isometry` (T6, rational faces only).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE succ maxN)

namespace LocalStar

namespace SComplex

open MetricTop FTree

variable {b : TreeN}

/-! ## Elementary metric facts for `bdistE` -/

theorem bdistE_self (x : BaryPtE b) : bdistE x x = 𝟘 := (baryDistE b).self x

theorem bdistE_symm (x y : BaryPtE b) : bdistE x y = bdistE y x := (baryDistE b).symm x y

theorem bdistE_nonneg (x y : BaryPtE b) : 𝟘 ≤ bdistE x y := (baryDistE b).nonneg x y

theorem bdistE_triangle (x y z : BaryPtE b) : bdistE x z ≤ bdistE x y + bdistE y z :=
  (baryDistE b).tri x y z

theorem bdistE_sub_le_one (x y x' y' : BaryPtE b) :
    bdistE x y + -bdistE x' y' ≤ bdistE x x' + bdistE y y' := by
  apply sub_le_of_le_add
  have h1 := le_trans (bdistE_triangle x x' y) (add_le_add_left _ (bdistE_triangle x' y' y))
  rw [bdistE_symm y' y, ← add_assoc, add_right_comm (bdistE x x') (bdistE x' y')] at h1
  exact h1

/-- **The reverse triangle inequality** for the two arguments simultaneously. -/
theorem bdistE_sub_le (x y x' y' : BaryPtE b) :
    abs (bdistE x y + -bdistE x' y') ≤ bdistE x x' + bdistE y y' := by
  apply abs_le_of
  · have h := neg_le_neg (bdistE_sub_le_one x' y' x y)
    rw [neg_sub', bdistE_symm x' x, bdistE_symm y' y] at h
    exact h
  · exact bdistE_sub_le_one x y x' y'

/-! ## §5. Modulated Cauchy data of extensional barycentric points -/

/-- The dyadic Cauchy condition with an explicit modulus. -/
def BaryModulus (s : TreeN → BaryPtE b) (μ : TreeN → TreeN) : Prop :=
  ∀ k m n, PathLE (μ k) m → PathLE (μ k) n → bdistE (s m) (s n) ≤ eps k

/-- **Modulated barycentric Cauchy data.** -/
structure BaryCSeq (b : TreeN) where
  seq : TreeN → BaryPtE b
  mod : TreeN → TreeN
  isMod : BaryModulus seq mod

/-- **Cauchy equivalence**: the mutual distance tends to zero (explicit tail estimates). -/
def BaryCEquiv (p q : BaryCSeq b) : Prop :=
  ∀ k, ∃ N : TreeN, ∀ n, PathLE N n → bdistE (p.seq n) (q.seq n) ≤ eps k

/-- **C1.** -/
theorem baryCEquiv_refl (p : BaryCSeq b) : BaryCEquiv p p := fun k =>
  ⟨TreeN.zero, fun n _ => by rw [bdistE_self]; exact eps_nonneg k⟩

/-- **C2.** -/
theorem baryCEquiv_symm {p q : BaryCSeq b} (h : BaryCEquiv p q) : BaryCEquiv q p := fun k => by
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [bdistE_symm]; exact hN n hn⟩

/-- **C3.** -/
theorem baryCEquiv_trans {p q r : BaryCSeq b} (h₁ : BaryCEquiv p q) (h₂ : BaryCEquiv q r) :
    BaryCEquiv p r := fun k => by
  obtain ⟨N₁, h1⟩ := h₁ (succ k)
  obtain ⟨N₂, h2⟩ := h₂ (succ k)
  refine ⟨maxN N₁ N₂, fun n hn => ?_⟩
  rw [← eps_succ_add k]
  exact le_trans (bdistE_triangle _ (q.seq n) _)
    (add_le_add (h1 n (TreeN.le_of_maxN_le_left hn)) (h2 n (TreeN.le_of_maxN_le_right hn)))

/-- **C4. Independence from the modulus presentation**: Cauchy data with the same sequence (and
arbitrary valid moduli) are equivalent. -/
theorem baryCEquiv_of_seq_eq {p q : BaryCSeq b} (h : ∀ n, p.seq n = q.seq n) : BaryCEquiv p q :=
  fun k => ⟨TreeN.zero, fun n _ => by rw [h n, bdistE_self]; exact eps_nonneg k⟩

/-- **E1.** Constant sequences are valid Cauchy data (modulus `k ↦ 0`). -/
def constB (x : BaryPtE b) : BaryCSeq b where
  seq := fun _ => x
  mod := fun _ => TreeN.zero
  isMod := fun k _ _ _ _ => by
    show bdistE x x ≤ eps k
    rw [bdistE_self]
    exact eps_nonneg k

/-- A nonnegative rational below every dyadic precision vanishes. -/
theorem eq_zero_of_le_all_eps {a : QStar} (h0 : 𝟘 ≤ a) (h : ∀ k, a ≤ eps k) : a = 𝟘 :=
  le_antisymm (le_of_forall_le_add_eps fun k => by rw [zero_add]; exact h k) h0

/-- **C5. Constant sequences** are equivalent exactly when their values are equal. -/
theorem constB_equiv_iff (x y : BaryPtE b) : BaryCEquiv (constB x) (constB y) ↔ x = y := by
  constructor
  · intro h
    apply (bdistE_eq_zero_iff x y).mp
    apply eq_zero_of_le_all_eps (bdistE_nonneg x y)
    intro k
    obtain ⟨N, hN⟩ := h k
    exact hN N (TreeN.le_refl N)
  · intro h
    rw [h]
    exact baryCEquiv_refl _

/-! ## §8 (first half). The rational distance sequence -/

/-- **The rational distance sequence** of two Cauchy data, with the explicit modulus derived from
the triangle inequality. -/
def distSeq (p q : BaryCSeq b) : CSeq QStar where
  seq := fun n => bdistE (p.seq n) (q.seq n)
  mod := fun k => maxN (p.mod (succ k)) (q.mod (succ k))
  isMod := fun k m n hm hn => by
    refine le_trans (bdistE_sub_le _ _ _ _) ?_
    rw [← eps_succ_add k]
    exact add_le_add (p.isMod _ m n (TreeN.le_of_maxN_le_left hm) (TreeN.le_of_maxN_le_left hn))
      (q.isMod _ m n (TreeN.le_of_maxN_le_right hm) (TreeN.le_of_maxN_le_right hn))

theorem distSeq_resp {p p' q q' : BaryCSeq b} (hp : BaryCEquiv p p') (hq : BaryCEquiv q q') :
    SeqEquiv (distSeq p q).seq (distSeq p' q').seq := fun k => by
  obtain ⟨N₁, h1⟩ := hp (succ k)
  obtain ⟨N₂, h2⟩ := hq (succ k)
  refine ⟨maxN N₁ N₂, fun n hn => ?_⟩
  refine le_trans (bdistE_sub_le _ _ _ _) ?_
  rw [← eps_succ_add k]
  exact add_le_add (h1 n (TreeN.le_of_maxN_le_left hn)) (h2 n (TreeN.le_of_maxN_le_right hn))

/-! ## §7. The completed carrier -/

/-- **The metric completion**: the quotient of modulated Cauchy data by Cauchy equivalence. -/
def BaryComplete (b : TreeN) : Type := Quot (@BaryCEquiv b)

/-- The completion point of specified Cauchy data. -/
def BaryComplete.mk (p : BaryCSeq b) : BaryComplete b := Quot.mk _ p

/-- **The canonical embedding** (class of the constant sequence). -/
def embedBary (x : BaryPtE b) : BaryComplete b := BaryComplete.mk (constB x)

/-- **D2.** Two Cauchy data with the same sequence (moduli arbitrary) give the same point. -/
theorem mk_eq_of_seq_eq {p q : BaryCSeq b} (h : ∀ n, p.seq n = q.seq n) :
    BaryComplete.mk p = BaryComplete.mk q :=
  Quot.sound (baryCEquiv_of_seq_eq h)

theorem mk_sound {p q : BaryCSeq b} (h : BaryCEquiv p q) : BaryComplete.mk p = BaryComplete.mk q :=
  Quot.sound h

/-- **Every completion point arises from specified Cauchy data** (a `Prop`-level statement; no
representative function is constructed). -/
theorem exists_rep (x : BaryComplete b) : ∃ p : BaryCSeq b, BaryComplete.mk p = x := by
  induction x using Quot.ind with | mk p => exact ⟨p, rfl⟩

/-! ## §8. The completed `TreeR QStar`-valued distance -/

/-- **The completed distance** (D1: independent of the representatives). -/
def completedDist : BaryComplete b → BaryComplete b → TreeR QStar :=
  Quot.lift
    (fun p => Quot.lift (fun q => TreeR.mkR (distSeq p q))
      (fun _ _ h => TreeR.mkR_sound (distSeq_resp (baryCEquiv_refl p) h)))
    (fun _ _ h => funext (Quot.ind fun q => TreeR.mkR_sound (distSeq_resp h (baryCEquiv_refl q))))

theorem completedDist_mk (p q : BaryCSeq b) :
    completedDist (BaryComplete.mk p) (BaryComplete.mk q) = TreeR.mkR (distSeq p q) := rfl

/-- **D3. Symmetry.** -/
theorem completedDist_symm (x y : BaryComplete b) : completedDist x y = completedDist y x := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  exact TreeR.mkR_sound (seqEquiv_of_eq fun n => bdistE_symm (p.seq n) (q.seq n))

/-- **D4. Nonnegativity.** -/
theorem completedDist_nonneg (x y : BaryComplete b) : 𝟘 ≤ completedDist x y := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  exact RBound.zero_le_mkR _ fun n => bdistE_nonneg _ _

/-- **D5. Triangle inequality.** -/
theorem completedDist_triangle (x y z : BaryComplete b) :
    completedDist x z ≤ completedDist x y + completedDist y z := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  induction z using Quot.ind with | mk r => ?_
  exact RBound.mkR_le_mkR (distSeq p r) (addSeq (distSeq p q) (distSeq q r)) TreeN.zero
    fun n _ => bdistE_triangle (p.seq n) (q.seq n) (r.seq n)

theorem completedDist_self (x : BaryComplete b) : completedDist x x = 𝟘 := by
  induction x using Quot.ind with | mk p => ?_
  exact TreeR.mkR_sound (seqEquiv_of_eq fun n => bdistE_self (p.seq n))

/-- Zero completed distance of representatives is Cauchy equivalence. -/
theorem baryCEquiv_of_dist_zero {p q : BaryCSeq b} (h : TreeR.mkR (distSeq p q) = 𝟘) :
    BaryCEquiv p q := fun k => by
  obtain ⟨N, hN⟩ := TreeR.mkR_exact (b := constSeq 𝟘) h k
  refine ⟨N, fun n hn => ?_⟩
  have h1 : abs (bdistE (p.seq n) (q.seq n) + -𝟘) ≤ eps k := hN n hn
  rw [neg_zero, add_zero, abs_of_zero_le (bdistE_nonneg _ _)] at h1
  exact h1

/-- **D6/D7. The completed distance is a metric**: zero exactly on equal completion points. -/
theorem completedDist_eq_zero_iff (x y : BaryComplete b) : completedDist x y = 𝟘 ↔ x = y := by
  constructor
  · induction x using Quot.ind with | mk p => ?_
    induction y using Quot.ind with | mk q => ?_
    intro h
    exact mk_sound (baryCEquiv_of_dist_zero h)
  · intro h
    rw [h]
    exact completedDist_self y

/-- Equality of completion classes is exactly Cauchy equivalence of the specified data. -/
theorem completion_mk_eq_iff (p q : BaryCSeq b) :
    BaryComplete.mk p = BaryComplete.mk q ↔ BaryCEquiv p q :=
  ⟨fun h => baryCEquiv_of_dist_zero ((completedDist_eq_zero_iff _ _).mpr h), mk_sound⟩

/-- **D8 / E4. Agreement with `bdistE`** after the canonical embedding into `TreeR QStar`. -/
theorem completedDist_embed (x y : BaryPtE b) :
    completedDist (embedBary x) (embedBary y) = TreeR.ofQ (bdistE x y) :=
  TreeR.mkR_sound (seqEquiv_of_eq fun _ => rfl)

/-- **Vertex resistance geometry is preserved**: embedded vertices are at completed distance
`globalR u v`. -/
theorem completedDist_vertex (u v : Word (Child b)) :
    completedDist (embedBary (BaryPtE.mk (vertexPt u))) (embedBary (BaryPtE.mk (vertexPt v))) =
      TreeR.ofQ (globalR u v) := by
  rw [completedDist_embed, bdistE_mk, bdist_vertex]

/-- **E3. The embedding is injective.** -/
theorem embedBary_injective {x y : BaryPtE b} (h : embedBary x = embedBary y) : x = y := by
  have h0 := (completedDist_eq_zero_iff _ _).mpr h
  rw [completedDist_embed] at h0
  exact (bdistE_eq_zero_iff x y).mp (TreeR.ofQ_injective h0)

theorem embedBary_eq_iff (x y : BaryPtE b) : embedBary x = embedBary y ↔ x = y :=
  ⟨embedBary_injective, fun h => by rw [h]⟩

/-- **E5.** Extensionally equal rational barycentric structures have the same image. -/
theorem embed_mk_eqv {p q : BaryPt b} (h : BaryPt.Eqv p q) :
    embedBary (BaryPtE.mk p) = embedBary (BaryPtE.mk q) := by
  rw [(mk_eq_mk_iff p q).mpr h]

/-- **E6.** Extensionally different rational barycentric points stay distinct. -/
theorem embed_mk_ne {p q : BaryPt b} (h : ¬ BaryPt.Eqv p q) :
    embedBary (BaryPtE.mk p) ≠ embedBary (BaryPtE.mk q) := fun e =>
  h ((SComplex.mk_eq_mk_iff p q).mp (embedBary_injective e))

/-! ## §9. Density and limits of the specified Cauchy data -/

/-- **Density estimate**: late terms of the specified representative are `eps k`-close to its
completion class. -/
theorem dist_embed_seq_le (p : BaryCSeq b) {k n : TreeN} (hn : PathLE (p.mod k) n) :
    completedDist (embedBary (p.seq n)) (BaryComplete.mk p) ≤ TreeR.ofQ (eps k) :=
  RBound.mkR_le_ofQ (distSeq (constB (p.seq n)) p) (p.mod k) fun m hm => p.isMod k n m hn hm

/-- **(B) Every supplied Cauchy sequence of rational points converges** in the completion, to the
class of the supplied data. -/
theorem embed_seq_converges (p : BaryCSeq b) (k : TreeN) :
    ∃ N : TreeN, ∀ n, PathLE N n →
      completedDist (embedBary (p.seq n)) (BaryComplete.mk p) ≤ TreeR.ofQ (eps k) :=
  ⟨p.mod k, fun _ hn => dist_embed_seq_le p hn⟩

/-- **(A) Density of the canonical embedding.** -/
theorem embed_dense (x : BaryComplete b) (k : TreeN) :
    ∃ y : BaryPtE b, completedDist (embedBary y) x ≤ TreeR.ofQ (eps k) := by
  induction x using Quot.ind with | mk p => ?_
  exact ⟨p.seq (p.mod k), dist_embed_seq_le p (TreeN.le_refl _)⟩

/-! ## §16 (coordinate interface). Edge coordinates of completion points

Relocated unchanged from `LocalStar.BarycentricCompletionProperness` (Task 32B import-depth repair):
same fully qualified names, arguments, types and values. -/

section CoordInterface

open Ground Energy

/-- The realization on extensional points. -/
def realizeE (x : BaryPtE b) (e : Word (Child b)) : QStar :=
  Quot.lift (fun p => realize p e) (fun _ _ h => realize_eqv h e) x

theorem realizeE_mk (p : BaryPt b) (e : Word (Child b)) : realizeE (BaryPtE.mk p) e = realize p e :=
  rfl

theorem abs_realizeE_sub_le (x y : BaryPtE b) (e : Word (Child b)) :
    abs (realizeE x e + -realizeE y e) ≤ bdistE x y := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  exact abs_realize_sub_le p q e

/-- The edge-coordinate sequence of Cauchy data (modulus: the data's own modulus). -/
def coordSeq (p : BaryCSeq b) (e : Word (Child b)) : CSeq QStar :=
  ⟨fun n => realizeE (p.seq n) e, p.mod,
    fun k m n hm hn => le_trans (abs_realizeE_sub_le _ _ e) (p.isMod k m n hm hn)⟩

/-- **The edge coordinate of a completion point.** -/
def coordC (x : BaryComplete b) (e : Word (Child b)) : TreeR QStar :=
  Quot.lift (fun p => TreeR.mkR (coordSeq p e)) (fun p q h => TreeR.mkR_sound fun k => by
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => le_trans (abs_realizeE_sub_le _ _ e) (hN n hn)⟩) x

theorem coordC_mk (p : BaryCSeq b) (e : Word (Child b)) :
    coordC (BaryComplete.mk p) e = TreeR.mkR (coordSeq p e) := rfl

/-- Coordinates of embedded points are the rational coordinates. -/
theorem coordC_embed (x : BaryPtE b) (e : Word (Child b)) :
    coordC (embedBary x) e = TreeR.ofQ (realizeE x e) :=
  TreeR.mkR_sound (seqEquiv_of_eq fun _ => rfl)

/-- **Coordinates are `1`-Lipschitz** for the completed distance. -/
theorem coordC_le_add (x y : BaryComplete b) (e : Word (Child b)) :
    coordC x e ≤ coordC y e + completedDist y x := by
  induction x using Quot.ind with | mk p => ?_
  induction y using Quot.ind with | mk q => ?_
  refine RBound.mkR_le_mkR (coordSeq p e) (addSeq (coordSeq q e) (distSeq q p)) TreeN.zero
    fun n _ => ?_
  show realizeE (p.seq n) e ≤ realizeE (q.seq n) e + bdistE (q.seq n) (p.seq n)
  rw [add_comm]
  exact lower_of_abs (le_trans (abs_realizeE_sub_le _ _ e) (le_of_eq (bdistE_symm _ _)))

end CoordInterface

/-! ## §10. Tracked completeness -/

/-- **A tracked Cauchy tower of completion points**: explicit representatives `rep i` and an
external modulus `ν` for the completed distances of their classes. -/
structure BaryTower (b : TreeN) where
  rep : TreeN → BaryCSeq b
  ν : TreeN → TreeN
  isMod : ∀ k i j, PathLE (ν k) i → PathLE (ν k) j →
    completedDist (BaryComplete.mk (rep i)) (BaryComplete.mk (rep j)) ≤ TreeR.ofQ (eps k)

namespace BaryTower

variable (T : BaryTower b)

/-- The modulus-adjusted diagonal point of the `i`-th representative. -/
def diagPt (i : TreeN) : BaryPtE b := (T.rep i).seq ((T.rep i).mod i)

theorem diagPt_close (i : TreeN) :
    completedDist (embedBary (T.diagPt i)) (BaryComplete.mk (T.rep i)) ≤ TreeR.ofQ (eps i) :=
  dist_embed_seq_le (T.rep i) (TreeN.le_refl _)

theorem three_le {x y z : TreeR QStar} {k : TreeN} (hx : x ≤ TreeR.ofQ (eps (succ (succ k))))
    (hy : y ≤ TreeR.ofQ (eps (succ k))) (hz : z ≤ TreeR.ofQ (eps (succ (succ k)))) :
    x + y + z ≤ TreeR.ofQ (eps k) := by
  have h := RBound.add_le_ofQ_add (RBound.add_le_ofQ_add hx hy) hz
  rw [add_right_comm (eps (succ (succ k))) (eps (succ k)) (eps (succ (succ k))), eps_succ_add,
    eps_succ_add] at h
  exact h

/-- The diagonal has the explicit modulus `k ↦ max (k+2) (ν (k+1))`. -/
theorem diag_isMod : BaryModulus T.diagPt (fun k => maxN (succ (succ k)) (T.ν (succ k))) := by
  intro k i j hi hj
  apply TreeR.le_of_ofQ_le
  rw [← completedDist_embed]
  refine TreeR.le_trans (completedDist_triangle _ (BaryComplete.mk (T.rep j)) _) ?_
  refine TreeR.le_trans (TreeR.add_le_add_right _
    (completedDist_triangle _ (BaryComplete.mk (T.rep i)) _)) ?_
  rw [completedDist_symm (BaryComplete.mk (T.rep j))]
  refine three_le (TreeR.le_trans (T.diagPt_close i)
      (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_of_maxN_le_left hi))))
    (T.isMod _ i j (TreeN.le_of_maxN_le_right hi) (TreeN.le_of_maxN_le_right hj))
    (TreeR.le_trans (T.diagPt_close j)
      (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_of_maxN_le_left hj))))

/-- **The diagonal Cauchy data.** -/
def diag : BaryCSeq b := ⟨T.diagPt, fun k => maxN (succ (succ k)) (T.ν (succ k)), T.diag_isMod⟩

/-- **The limit point of the tower.** -/
def limit : BaryComplete b := BaryComplete.mk T.diag

/-- **Tracked completeness**: the tower converges to its diagonal limit, with the explicit rate
`i ≥ max (k+1) (diag.mod (k+1)) → completedDist [rep i] limit ≤ eps k`. -/
theorem tower_converges {k i : TreeN} (hi : PathLE (maxN (succ k) (T.diag.mod (succ k))) i) :
    completedDist (BaryComplete.mk (T.rep i)) T.limit ≤ TreeR.ofQ (eps k) := by
  refine TreeR.le_trans (completedDist_triangle _ (embedBary (T.diagPt i)) _) ?_
  rw [completedDist_symm]
  exact RBound.le_eps_of_halves
    (TreeR.le_trans (T.diagPt_close i) (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_of_maxN_le_left hi))))
    (dist_embed_seq_le T.diag (TreeN.le_of_maxN_le_right hi))

end BaryTower

/-- Convergence of a sequence of completion points (explicit dyadic tail estimates). -/
def CConverges (f : TreeN → BaryComplete b) (L : BaryComplete b) : Prop :=
  ∀ k, ∃ N : TreeN, ∀ n, PathLE N n → completedDist (f n) L ≤ TreeR.ofQ (eps k)

theorem tower_converges' (T : BaryTower b) :
    CConverges (fun i => BaryComplete.mk (T.rep i)) T.limit := fun _ =>
  ⟨_, fun _ hi => T.tower_converges hi⟩

/-- Limits are unique. -/
theorem cconverges_unique {f : TreeN → BaryComplete b} {L L' : BaryComplete b}
    (h : CConverges f L) (h' : CConverges f L') : L = L' := by
  apply (completedDist_eq_zero_iff L L').mp
  apply RBound.eq_zero_of_le_eps (completedDist_nonneg L L')
  intro k
  obtain ⟨N₁, h1⟩ := h (succ k)
  obtain ⟨N₂, h2⟩ := h' (succ k)
  have a := h1 (maxN N₁ N₂) (TreeN.le_maxN_left _ _)
  have c := h2 (maxN N₁ N₂) (TreeN.le_maxN_right _ _)
  rw [completedDist_symm] at a
  exact TreeR.le_trans (completedDist_triangle _ _ _) (RBound.le_eps_of_halves a c)

/-- The tower limit is the unique limit. -/
theorem tower_limit_unique (T : BaryTower b) {L : BaryComplete b}
    (h : CConverges (fun i => BaryComplete.mk (T.rep i)) L) : L = T.limit :=
  cconverges_unique h (tower_converges' T)

/-- Cauchy sequences of completion points with an explicit modulus. -/
def CCauchyMod (f : TreeN → BaryComplete b) (ν : TreeN → TreeN) : Prop :=
  ∀ k i j, PathLE (ν k) i → PathLE (ν k) j → completedDist (f i) (f j) ≤ TreeR.ofQ (eps k)

/-- The representative-lifting principle for sequences of completion classes (NOT proved; an
explicit hypothesis wherever it is used). -/
def BaryLifting (b : TreeN) : Prop :=
  ∀ f : TreeN → BaryComplete b, ∃ r : TreeN → BaryCSeq b, ∀ n, BaryComplete.mk (r n) = f n

/-- **Exact conditional unrestricted completeness**: under `BaryLifting b`, every sequence of
completion classes with an explicit Cauchy modulus converges. -/
theorem complete_of_lifting (hL : BaryLifting b) (f : TreeN → BaryComplete b) (ν : TreeN → TreeN)
    (hf : CCauchyMod f ν) : ∃ L, CConverges f L := by
  obtain ⟨r, hr⟩ := hL f
  let T : BaryTower b := ⟨r, ν, fun k i j hi hj => by rw [hr i, hr j]; exact hf k i j hi hj⟩
  refine ⟨T.limit, fun k => ?_⟩
  obtain ⟨N, hN⟩ := tower_converges' T k
  exact ⟨N, fun n hn => by rw [← hr n]; exact hN n hn⟩

/-! ## §18. The metric topology of the completion -/

/-- The open ball of radius `eps k` for the completed distance. -/
def CBall (x : BaryComplete b) (k : TreeN) (y : BaryComplete b) : Prop :=
  completedDist x y < TreeR.ofQ (eps k)

/-- Metric openness for the completed distance. -/
def COpen (U : BaryComplete b → Prop) : Prop :=
  ∀ x, U x → ∃ k : TreeN, ∀ y, CBall x k y → U y

theorem cball_mono {x y : BaryComplete b} {k k' : TreeN} (h : PathLE k k') (hy : CBall x k' y) :
    CBall x k y :=
  TreeR.lt_of_lt_of_le hy (TreeR.ofQ_le_ofQ (eps_le_eps h))

/-- **The metric topology of the completed space.** -/
def completionTopology (b : TreeN) : Topology (BaryComplete b) where
  IsOpen := COpen
  isOpen_univ := fun _ _ => ⟨TreeN.zero, fun _ _ => True.intro⟩
  isOpen_inter := fun U V hU hV x h => by
    obtain ⟨k1, h1⟩ := hU x h.1
    obtain ⟨k2, h2⟩ := hV x h.2
    exact ⟨maxN k1 k2, fun y hy => ⟨h1 y (cball_mono (TreeN.le_maxN_left _ _) hy),
      h2 y (cball_mono (TreeN.le_maxN_right _ _) hy)⟩⟩
  isOpen_union := fun _ F hF x h => by
    obtain ⟨i, hi⟩ := h
    obtain ⟨k, hk⟩ := hF i x hi
    exact ⟨k, fun y hy => ⟨i, hk y hy⟩⟩

theorem mem_cball_self (x : BaryComplete b) (k : TreeN) : CBall x k x := by
  show completedDist x x < TreeR.ofQ (eps k)
  rw [completedDist_self]
  exact TreeR.ofQ_lt_ofQ (eps_pos k)

/-- **Balls of the completed distance are open.** -/
theorem cball_open (x : BaryComplete b) (k : TreeN) : COpen (CBall x k) := by
  intro y hy
  obtain ⟨j, hj⟩ := RBound.exists_margin hy
  refine ⟨j, fun z hz => ?_⟩
  show completedDist x z < TreeR.ofQ (eps k)
  refine TreeR.lt_of_le_of_lt (completedDist_triangle x y z) (TreeR.lt_of_le_of_lt ?_ hj)
  exact TreeR.add_le_add_left _ (TreeR.le_of_lt hz)

/-- **T1. The canonical embedding is continuous.** -/
theorem embed_continuous :
    Topology.ContinuousOn (baryTopologyE b) (completionTopology b) embedBary (fun _ => True) := by
  intro W hW x hx
  obtain ⟨k, hk⟩ := hW (embedBary x) hx.2
  refine ⟨k, fun y hy => ⟨True.intro, hk (embedBary y) ?_⟩⟩
  show completedDist (embedBary x) (embedBary y) < TreeR.ofQ (eps k)
  rw [completedDist_embed]
  exact TreeR.ofQ_lt_ofQ hy

/-- **T2/T3. The subspace topology of the embedded rational points is `baryTopologyE`**: a set of
extensional rational points is metric-open iff it is the trace of an open set of the completion. -/
theorem induced_open_iff (V : BaryPtE b → Prop) :
    (baryTopologyE b).IsOpen V ↔
      ∃ U : BaryComplete b → Prop, (completionTopology b).IsOpen U ∧ ∀ x, U (embedBary x) ↔ V x := by
  constructor
  · intro hV
    refine ⟨fun y => ∃ x k, (∀ z, bdistE x z < eps k → V z) ∧ CBall (embedBary x) (succ k) y,
      ?_, fun z => ⟨?_, ?_⟩⟩
    · intro y ⟨x, k, hxk, hy⟩
      obtain ⟨j, hj⟩ := cball_open (embedBary x) (succ k) y hy
      exact ⟨j, fun z hz => ⟨x, k, hxk, hj z hz⟩⟩
    · intro ⟨x, k, hxk, hz⟩
      apply hxk z
      have h1 : TreeR.ofQ (bdistE x z) < TreeR.ofQ (eps (succ k)) := by
        rw [← completedDist_embed]; exact hz
      exact lt_trans (TreeR.lt_of_ofQ_lt h1) (eps_succ_lt k)
    · intro hz
      obtain ⟨k, hk⟩ := hV z hz
      exact ⟨z, k, hk, mem_cball_self _ _⟩
  · intro ⟨U, hU, hUV⟩ x hx
    obtain ⟨k, hk⟩ := hU (embedBary x) ((hUV x).mpr hx)
    refine ⟨k, fun y hy => (hUV y).mp (hk (embedBary y) ?_)⟩
    show completedDist (embedBary x) (embedBary y) < TreeR.ofQ (eps k)
    rw [completedDist_embed]
    exact TreeR.ofQ_lt_ofQ hy

/-- **T4. The embedded rational points are dense** in the completed metric topology. -/
theorem embed_dense_open {U : BaryComplete b → Prop} (hU : (completionTopology b).IsOpen U)
    {x : BaryComplete b} (hx : U x) : ∃ y : BaryPtE b, U (embedBary y) := by
  obtain ⟨k, hk⟩ := hU x hx
  obtain ⟨y, hy⟩ := embed_dense x (succ k)
  refine ⟨y, hk _ ?_⟩
  show completedDist x (embedBary y) < TreeR.ofQ (eps k)
  rw [completedDist_symm]
  exact TreeR.lt_of_le_of_lt hy (TreeR.ofQ_lt_ofQ (eps_succ_lt k))

/-- **T5 (apartness form).** Points at strictly positive completed distance have disjoint open
neighbourhoods. -/
theorem separate_of_apart {x y : BaryComplete b} (h : 𝟘 < completedDist x y) :
    ∃ U V : BaryComplete b → Prop, (completionTopology b).IsOpen U ∧
      (completionTopology b).IsOpen V ∧ U x ∧ V y ∧ ∀ z, U z → V z → False := by
  obtain ⟨q, hq0, hqd⟩ := TreeR.exists_rat_between h
  obtain ⟨j, hj⟩ := exists_eps_lt (TreeR.lt_of_ofQ_lt hq0)
  refine ⟨CBall x (succ j), CBall y (succ j), cball_open x _, cball_open y _, mem_cball_self x _,
    mem_cball_self y _, fun z hz1 hz2 => ?_⟩
  have hz2' : completedDist z y < TreeR.ofQ (eps (succ j)) := by
    rw [completedDist_symm]; exact hz2
  have h1 : completedDist x y < TreeR.ofQ (eps j) := by
    rw [← eps_succ_add j]
    exact TreeR.lt_of_le_of_lt (completedDist_triangle x z y)
      (RBound.add_lt_ofQ_add hz1 (TreeR.le_of_lt hz2'))
  exact TreeR.lt_irrefl _ (TreeR.lt_trans (TreeR.lt_trans h1 (TreeR.ofQ_lt_ofQ hj)) hqd)

/-- **T5 (negative form, no apartness needed).** If every open neighbourhood of `x` contains `y`,
then `x = y`. -/
theorem not_nbhd_indist {x y : BaryComplete b}
    (h : ∀ U : BaryComplete b → Prop, (completionTopology b).IsOpen U → U x → U y) : x = y := by
  apply (completedDist_eq_zero_iff x y).mp
  exact RBound.eq_zero_of_le_eps (completedDist_nonneg x y)
    fun k => TreeR.le_of_lt (h (CBall x k) (cball_open x k) (mem_cball_self x k))

/-- **T5 for embedded points**: distinct rational points have disjoint open neighbourhoods in the
completion (their distance is a decided positive rational). -/
theorem separate_embed {x y : BaryPtE b} (h : x ≠ y) :
    ∃ U V : BaryComplete b → Prop, (completionTopology b).IsOpen U ∧
      (completionTopology b).IsOpen V ∧ U (embedBary x) ∧ V (embedBary y) ∧
      ∀ z, U z → V z → False := by
  apply separate_of_apart
  rw [completedDist_embed]
  exact TreeR.ofQ_lt_ofQ
    (lt_of_le_of_ne (bdistE_nonneg x y) (fun e => h ((bdistE_eq_zero_iff x y).mp e.symm)))

/-- **T6. Rational finite faces embed isometrically** into the completion: for points of the
rational simplex of a face `S`, the completed distance is the face-local distance. -/
theorem face_embed_isometry (S : SimplicialFace b) (p q : FacePt S) :
    completedDist (embedBary (BaryPtE.mk p.1)) (embedBary (BaryPtE.mk q.1)) =
      TreeR.ofQ ((faceDistP S).d p q) := by
  rw [completedDist_embed, bdistE_mk]
  exact congrArg TreeR.ofQ (bdist_on_face p.2 q.2)

end SComplex

end LocalStar

end
