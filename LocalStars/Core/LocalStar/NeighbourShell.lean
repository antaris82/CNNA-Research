module

public import LocalStar.ShellSymmetry
public import LocalStar.BarycentricCompletion

@[expose] public section

/-!
# Task 34, Phase B — the nonroot five-neighbour shell and its A4-type resistance simplex

At a nonroot vertex `w = c :: v` the **neighbour shell** of `w` consists of the parent `v` and the
children `d :: c :: v` (`b + 1` vertices; five for `b = 4`).  Labels: `Option (Child b)`, with
`none ↦ v` and `some d ↦ d :: c :: v` (`shellAddr`), which is the existing two-star embedding
`uembed v c` restricted to the neighbours `UV.left`, `UV.right d` (`shellAddr_eq_uembed`).

* **B1** `shell_globalR`: distinct shell vertices have measured global resistance `2` (reusing
  `nbr_globalR`; no second resistance is defined).
* **B2** parent-referenced Gram `G(d,e) = δ_de + 1` (`nbr_gram`), its explicit inverse
  `δ_de − 1/(b+1)` for every `b` (`shellGram_inverse`), the `b = 4` determinant certificate
  `det G = 5` (`shell_gram_det`), positive definiteness (`shell_gram_pos`, reusing `nbr_gram_pos`),
  and reference independence (`shell_gram_any_ref`): every shell vertex can serve as reference.
* **B3** the *different* root-plus-children star `{u} ∪ {d :: u}` has centre-referenced Gram
  `δ_de` (`star_gram`, i.e. `I_b`); no map of labels transports the star distances to shell
  distances (`no_isometry_star_to_shell`).
* **B4** the shell vertices in `BaryPtE b` / `BaryComplete b`: barycentric `L¹` distance `2`
  equals the measured resistance (`shell_bdistE`, `shell_completedDist`).  **Metric-vs-Gram
  countercheck**: the polarisation of the *squared* `L¹` distance is `2·gramG` on the shell
  (`shell_sqPol`), and on the root star it is `−1 ≠ 0 = gramG` off the diagonal
  (`star_sqPol_ne_gram`): `gramG` treats `globalR` as a squared Euclidean distance, `completedDist`
  is an `L¹` distance.
* **B5** the zero-sum model `shellZ : (Child b → QStar) → (Option (Child b) → QStar)` (the
  `b`-dimensional relative space as the sum-zero hyperplane of the `(b+1)`-label coordinate space),
  linear, injective, onto the sum-zero vectors, and an isometry from the Gram model `I + J`
  (`odot_shellZ`); relative to the parent, the transverse carrier `InS` (= `T4` at `b = 4`) is the
  Gram-orthogonal complement of the all-children direction `u` and the Gram form restricts to the
  coordinate dot product there (`gramQuad_inS`, `gramQuad_inS_one`, `relative_decomp`,
  `relative_decomp_unique`).
-/

open CSR CRing TField TOField FinSum
open ChildModule (dot InS coordSum)

namespace LocalStar
namespace Shell

open FTree

variable {b : TreeN}

/-! ## B2. The reference Gram of the shell -/

/-- Polarisation of an equidistant triple (resistance `2`) is `1`. -/
theorem gram_equidistant {o x y : Word (Child b)} (hox : globalR o x = 𝟙 + 𝟙)
    (hoy : globalR o y = 𝟙 + 𝟙) (hxy : globalR x y = 𝟙 + 𝟙) : gramG o x y = 𝟙 := by
  unfold gramG
  rw [hox, hoy, hxy, add_sub_cancel_right, inv_mul_self two_ne_zero']

/-- **B2 (reference independence).** For *any* shell vertex `r` taken as reference, the Gram
matrix on the other shell vertices is `δ + 1`: diagonal `2`, off-diagonal `1`. -/
theorem shell_gram_any_ref (v : Word (Child b)) (c : Child b) {r x y : Option (Child b)}
    (hx : x ≠ r) (hy : y ≠ r) :
    gramG (shellAddr v c r) (shellAddr v c x) (shellAddr v c y) =
      (if x = y then 𝟙 + 𝟙 else 𝟙) := by
  cases decEq x y with
  | isTrue e =>
    rw [ite_eq_left e, e, gramG_diag]
    exact shell_globalR v c (fun h => hy h.symm)
  | isFalse ne =>
    rw [ite_eq_right ne]
    exact gram_equidistant (shell_globalR v c (fun h => hx h.symm))
      (shell_globalR v c (fun h => hy h.symm)) (shell_globalR v c ne)

/-- `natCast (b + 1) = natCast b + 1`. -/
theorem natCast_succ' (n : TreeN) : natCast (K := QStar) (TreeN.succ n) = natCast n + 𝟙 :=
  add_comm _ _

/-- **B2 (all `b`). Explicit inverse** of the shell Gram: `(I + J)(I − J/(b+1)) = I`. -/
theorem shellGram_inverse (v : Word (Child b)) (c d f : Child b) :
    sumC b (fun e => gramG v (d :: c :: v) (e :: c :: v) *
      (delta f 𝟙 e + -inv (natCast (K := QStar) (TreeN.succ b)))) = delta f 𝟙 d := by
  have ht : natCast (K := QStar) (TreeN.succ b) * inv (natCast (TreeN.succ b)) = 𝟙 :=
    mul_inv_cancel' (natCast_succ_ne_zero b)
  rw [sumC_congr (g := fun e => delta e 𝟙 d * delta f 𝟙 e + 𝟙 * delta f 𝟙 e +
      -((delta e 𝟙 d + 𝟙) * inv (natCast (K := QStar) (TreeN.succ b)))) (fun e => by
    rw [nbr_gram, left_distrib, right_distrib, mul_neg]), sumC_add, sumC_add, sumC_neg]
  rw [sumC_congr (g := fun e => delta d 𝟙 e * delta f 𝟙 e) (fun e => by rw [delta_comm]),
    sumC_delta_mul, sumC_congr (g := delta f 𝟙) (fun e => one_mul _), sumC_delta,
    sumC_congr (g := fun e => (delta e 𝟙 d + 𝟙) * inv (natCast (K := QStar) (TreeN.succ b)))
      (fun _ => rfl)]
  have hs : sumC b (fun e => (delta e 𝟙 d + 𝟙) * inv (natCast (K := QStar) (TreeN.succ b))) =
      𝟙 := by
    rw [sumC_congr (g := fun e => inv (natCast (K := QStar) (TreeN.succ b)) * (delta e 𝟙 d + 𝟙))
      (fun _ => mul_comm _ _), sumC_mul_left, sumC_add, sumC_one,
      sumC_congr (g := fun e => delta d 𝟙 e) (fun e => delta_comm d e), sumC_delta, add_comm,
      ← natCast_succ', mul_comm]
    exact ht
  rw [hs]
  exact add_sub_cancel_right _ _

/-! ### The `b = 4` determinant certificate -/

section Det4

variable {α : Type} [Add α] [Mul α] [Neg α]

/-- The 4×4 determinant (Laplace expansion along the first row, using `Zorn.det3`). -/
def det4 (m11 m12 m13 m14 m21 m22 m23 m24 m31 m32 m33 m34 m41 m42 m43 m44 : α) : α :=
  m11 * Zorn.det3 m22 m23 m24 m32 m33 m34 m42 m43 m44 +
  -(m12 * Zorn.det3 m21 m23 m24 m31 m33 m34 m41 m43 m44) +
  m13 * Zorn.det3 m21 m22 m24 m31 m32 m34 m41 m42 m44 +
  -(m14 * Zorn.det3 m21 m22 m23 m31 m32 m33 m41 m42 m43)

end Det4

/-- The determinant of a `Child four`-indexed matrix (rows/columns ordered `q1, q2, q3, q4`). -/
def detC4 {K : Type} [CRing K] (M : Child four → Child four → K) : K :=
  det4 (M q1 q1) (M q1 q2) (M q1 q3) (M q1 q4) (M q2 q1) (M q2 q2) (M q2 q3) (M q2 q4)
    (M q3 q1) (M q3 q2) (M q3 q3) (M q3 q4) (M q4 q1) (M q4 q2) (M q4 q3) (M q4 q4)

open PolyId in
/-- Kernel certificate: `det(I₄ + J₄) = 5` as a constant polynomial identity. -/
theorem c_det_IJ4 :
    polyCheck (det4 (PE.one + PE.one) (PE.zero + PE.one) (PE.zero + PE.one) (PE.zero + PE.one)
      (PE.zero + PE.one) (PE.one + PE.one) (PE.zero + PE.one) (PE.zero + PE.one)
      (PE.zero + PE.one) (PE.zero + PE.one) (PE.one + PE.one) (PE.zero + PE.one)
      (PE.zero + PE.one) (PE.zero + PE.one) (PE.zero + PE.one) (PE.one + PE.one))
    (PE.one + (PE.one + (PE.one + (PE.one + (PE.one + PE.zero))))) = true := by decide +kernel

/-- `det(I₄ + J₄) = 5` in `QStar`. -/
theorem det_IJ4 :
    det4 (𝟙 + 𝟙 : QStar) (𝟘 + 𝟙) (𝟘 + 𝟙) (𝟘 + 𝟙) (𝟘 + 𝟙) (𝟙 + 𝟙) (𝟘 + 𝟙) (𝟘 + 𝟙)
      (𝟘 + 𝟙) (𝟘 + 𝟙) (𝟙 + 𝟙) (𝟘 + 𝟙) (𝟘 + 𝟙) (𝟘 + 𝟙) (𝟘 + 𝟙) (𝟙 + 𝟙) =
      natCast (TreeN.succ four) :=
  PolyId.polyCheck_sound (fun _ => (𝟘 : QStar)) c_det_IJ4

/-- Any `Child four`-matrix with diagonal `2` and off-diagonal `1` has determinant `5`. -/
theorem detC4_of (M : Child four → Child four → QStar) (hd : ∀ i, M i i = 𝟙 + 𝟙)
    (ho : ∀ i j, i ≠ j → M i j = 𝟘 + 𝟙) : detC4 M = natCast (TreeN.succ four) := by
  unfold detC4
  rw [hd q1, hd q2, hd q3, hd q4, ho q1 q2 (by decide), ho q1 q3 (by decide), ho q1 q4 (by decide),
    ho q2 q1 (by decide), ho q2 q3 (by decide), ho q2 q4 (by decide), ho q3 q1 (by decide),
    ho q3 q2 (by decide), ho q3 q4 (by decide), ho q4 q1 (by decide), ho q4 q2 (by decide),
    ho q4 q3 (by decide)]
  exact det_IJ4

/-- **B2 (`b = 4`). Determinant certificate**: the parent-referenced resistance-polarisation Gram
matrix of the four children in the five-neighbour shell has determinant `5`. -/
theorem shell_gram_det (v : Word (Child four)) (c : Child four) :
    detC4 (fun d e => gramG (shellAddr v c none) (shellAddr v c (some d)) (shellAddr v c (some e))) =
      natCast (TreeN.succ four) :=
  detC4_of _ (fun i => by rw [shell_gram, delta_self])
    (fun i j h => by rw [shell_gram, delta_ne 𝟙 h])

/-- **B2. Positive definiteness** (reusing `nbr_gram_pos`). -/
theorem shell_gram_pos (v : Word (Child b)) (c : Child b) (a : Child b → QStar) {j0 : Child b}
    (ha : a j0 ≠ 𝟘) :
    𝟘 < sumC b (fun d => a d * sumC b (fun e =>
      gramG (shellAddr v c none) (shellAddr v c (some d)) (shellAddr v c (some e)) * a e)) :=
  nbr_gram_pos v c a ha

/-! ## B3. The root-plus-children star is a different labelled configuration -/

/-- **B3. No label map transports star distances to shell distances** (for any positive arity):
the shell is equidistant (`0` or `2`), while the star contains a pair at resistance `1`. -/
theorem no_isometry_star_to_shell (u v : Word (Child b)) (c c0 : Child b)
    (f : Option (Child b) → Option (Child b)) :
    ¬ ∀ x y, globalR (shellAddr v c (f x)) (shellAddr v c (f y)) = globalR (starAddr u x) (starAddr u y) := by
  intro h
  have h1 := h none (some c0)
  rw [star_globalR_center] at h1
  cases decEq (f none) (f (some c0)) with
  | isTrue e => rw [e, globalR_self] at h1; exact zero_ne_one h1
  | isFalse ne => rw [shell_globalR v c ne] at h1; exact one_ne_two h1.symm

/-- **B3.** The two Gram matrices differ entrywise on the diagonal (`2` versus `1`). -/
theorem shell_gram_ne_star_gram (u v : Word (Child b)) (c d : Child b) :
    gramG (shellAddr v c none) (shellAddr v c (some d)) (shellAddr v c (some d)) ≠
      gramG (starAddr u none) (starAddr u (some d)) (starAddr u (some d)) := by
  rw [shell_gram, star_gram, delta_self]
  exact fun h => one_ne_two h.symm

/-! ## B4. Barycentric embedding, and the metric-versus-Gram countercheck -/

open SComplex

/-- The shell vertices as rational barycentric points. -/
def shellPt (v : Word (Child b)) (c : Child b) (x : Option (Child b)) : BaryPtE b :=
  BaryPtE.mk (vertexPt (shellAddr v c x))

/-- **B4.** Barycentric `L¹` distance of shell vertices equals the measured resistance. -/
theorem shell_bdistE (v : Word (Child b)) (c : Child b) (x y : Option (Child b)) :
    bdistE (shellPt v c x) (shellPt v c y) = globalR (shellAddr v c x) (shellAddr v c y) := by
  unfold shellPt
  rw [bdistE_mk, bdist_vertex]

theorem shell_bdistE_ne (v : Word (Child b)) (c : Child b) {x y : Option (Child b)} (h : x ≠ y) :
    bdistE (shellPt v c x) (shellPt v c y) = 𝟙 + 𝟙 := by
  rw [shell_bdistE, shell_globalR v c h]

/-- **B4.** The same in the completion `BaryComplete b`. -/
theorem shell_completedDist (v : Word (Child b)) (c : Child b) {x y : Option (Child b)} (h : x ≠ y) :
    completedDist (embedBary (shellPt v c x)) (embedBary (shellPt v c y)) = TreeR.ofQ (𝟙 + 𝟙) := by
  rw [completedDist_embed, shell_bdistE_ne v c h]

/-- Polarisation of the **squared** barycentric `L¹` distance relative to `o`. -/
def sqPol (o x y : BaryPtE b) : QStar :=
  inv (𝟙 + 𝟙) * (bdistE o x * bdistE o x + bdistE o y * bdistE o y + -(bdistE x y * bdistE x y))

theorem two_mul_two : (𝟙 + 𝟙 : QStar) * (𝟙 + 𝟙) = (𝟙 + 𝟙) + (𝟙 + 𝟙) := by
  rw [left_distrib, mul_one]

/-- **B4 countercheck (shell).** On distinct shell children the squared-`L¹` polarisation is
`2 = 2 · gramG`, not `gramG = 1`. -/
theorem shell_sqPol (v : Word (Child b)) (c : Child b) {d e : Child b} (h : d ≠ e) :
    sqPol (shellPt v c none) (shellPt v c (some d)) (shellPt v c (some e)) =
      (𝟙 + 𝟙) * gramG (shellAddr v c none) (shellAddr v c (some d)) (shellAddr v c (some e)) := by
  have hn : ∀ {x y : Option (Child b)}, x ≠ y → bdistE (shellPt v c x) (shellPt v c y) = 𝟙 + 𝟙 :=
    fun h' => shell_bdistE_ne v c h'
  unfold sqPol
  rw [hn (x := none) (y := some d) (fun e' => nomatch e'), hn (x := none) (y := some e) (fun e' => nomatch e'),
    hn (x := some d) (y := some e) (fun e' => h (Option.some.inj e')), add_sub_cancel_right, two_mul_two,
    half_double, shell_gram, delta_ne 𝟙 h, zero_add, mul_one]

theorem shell_sqPol_ne_gram (v : Word (Child b)) (c : Child b) {d e : Child b} (h : d ≠ e) :
    sqPol (shellPt v c none) (shellPt v c (some d)) (shellPt v c (some e)) ≠
      gramG (shellAddr v c none) (shellAddr v c (some d)) (shellAddr v c (some e)) := by
  rw [shell_sqPol v c h, shell_gram, delta_ne 𝟙 h, zero_add, mul_one]
  exact fun h' => one_ne_two h'.symm

/-- The star vertices as rational barycentric points. -/
def starPt (u : Word (Child b)) (x : Option (Child b)) : BaryPtE b := BaryPtE.mk (vertexPt (starAddr u x))

/-- **B4 countercheck (root star).** For distinct children `d ≠ e` the centre-referenced
squared-`L¹` polarisation is `(1 + 1 − 4)/2 = −1`, whereas the resistance Gram is `0`. -/
theorem star_sqPol (u : Word (Child b)) {d e : Child b} (h : d ≠ e) :
    sqPol (starPt u none) (starPt u (some d)) (starPt u (some e)) = -𝟙 := by
  unfold sqPol starPt
  rw [bdistE_mk, bdistE_mk, bdistE_mk, bdist_vertex, bdist_vertex, bdist_vertex]
  show inv (𝟙 + 𝟙) * (globalR u (d :: u) * globalR u (d :: u) + globalR u (e :: u) * globalR u (e :: u) +
    -(globalR (d :: u) (e :: u) * globalR (d :: u) (e :: u))) = -𝟙
  rw [globalR_parent_child, globalR_parent_child, globalR_siblings u h, mul_one, two_mul_two,
    neg_add, ← add_assoc, add_neg_cancel, zero_add, mul_neg, half_double]

theorem star_sqPol_ne_gram (u : Word (Child b)) {d e : Child b} (h : d ≠ e) :
    sqPol (starPt u none) (starPt u (some d)) (starPt u (some e)) ≠
      gramG (starAddr u none) (starAddr u (some d)) (starAddr u (some e)) := by
  rw [star_sqPol u h, star_gram, delta_ne 𝟙 h]
  intro h'
  exact zero_ne_one (show (𝟘 : QStar) = 𝟙 by rw [← neg_neg (𝟙 : QStar), h', neg_zero])

/-! ## Task 34 Phase B controls (`b = 0, 1, 2, 3, 4`) -/

namespace Task34BTests

open BaryMetricExamples SComplex

/-- `b = 0`: there is no child, hence no nonroot vertex and no shell. -/
theorem test_b0_no_shell : Child TreeN.zero → False := Child.zero_empty

/-- `b = 1`: the shell of `w = u1 :: []` is `{[], [u1, u1]}`, at resistance `2`; its `1×1` Gram
entry is `2`. -/
theorem test_b1_shell :
    globalR (shellAddr [] u1 none) (shellAddr [] u1 (some u1)) = 𝟙 + 𝟙 ∧
      gramG (shellAddr [] u1 none) (shellAddr [] u1 (some u1)) (shellAddr [] u1 (some u1)) = 𝟙 + 𝟙 :=
  ⟨shell_globalR [] u1 (fun h => nomatch h), by rw [shell_gram, delta_self]⟩

/-- `b = 2`: the three-vertex shell is a regular triangle, Gram `I₂ + J₂`. -/
theorem test_b2_shell (v : Word (Child TreeN.two)) :
    globalR (shellAddr v d0 (some d0)) (shellAddr v d0 (some d1)) = 𝟙 + 𝟙 ∧
      gramG (shellAddr v d0 none) (shellAddr v d0 (some d0)) (shellAddr v d0 (some d1)) = 𝟙 :=
  ⟨shell_globalR v d0 (fun h => d0_ne_d1 (Option.some.inj h)),
    by rw [shell_gram, delta_ne 𝟙 d0_ne_d1, zero_add]⟩

/-- `b = 3`: the four-vertex shell (regular tetrahedron in the Gram sense). -/
theorem test_b3_shell (v : Word (Child three)) :
    globalR (shellAddr v t3a none) (shellAddr v t3a (some t3c)) = 𝟙 + 𝟙 ∧
      gramG (shellAddr v t3a none) (shellAddr v t3a (some t3b)) (shellAddr v t3a (some t3c)) = 𝟙 :=
  ⟨shell_globalR v t3a (fun h => nomatch h), by rw [shell_gram, delta_ne 𝟙 (by decide), zero_add]⟩

/-- `b = 4`, nonroot `w = h0 :: [h1]`: the five-neighbour shell, determinant `5`. -/
theorem test_b4_shell :
    globalR (shellAddr [h1] h0 none) (shellAddr [h1] h0 (some h1)) = 𝟙 + 𝟙 ∧
      globalR (shellAddr [h1] h0 (some h0)) (shellAddr [h1] h0 (some h1)) = 𝟙 + 𝟙 ∧
      detC4 (fun d e => gramG (shellAddr [h1] h0 none) (shellAddr [h1] h0 (some d))
        (shellAddr [h1] h0 (some e))) = natCast (TreeN.succ four) :=
  ⟨shell_globalR _ _ (fun h => nomatch h), shell_globalR _ _ (fun h => h0_ne_h1 (Option.some.inj h)),
    shell_gram_det _ _⟩

/-- `b = 4`, `w = h0 :: []` (child of the root): the parent is the root itself. -/
theorem test_b4_shell_root_parent :
    shellAddr [] h0 none = [] ∧ globalR (shellAddr [] h0 none) (shellAddr [] h0 (some h1)) = 𝟙 + 𝟙 :=
  ⟨rfl, shell_globalR _ _ (fun h => nomatch h)⟩

/-- Distinct reference choice: with the child `h0 :: h0 :: v` as reference, the Gram entries on the
parent and another child are again `1` (off-diagonal) and `2` (diagonal). -/
theorem test_b4_other_reference (v : Word (Child four)) :
    gramG (shellAddr v h0 (some h0)) (shellAddr v h0 none) (shellAddr v h0 (some h1)) = 𝟙 ∧
      gramG (shellAddr v h0 (some h0)) (shellAddr v h0 none) (shellAddr v h0 none) = 𝟙 + 𝟙 := by
  refine ⟨?_, ?_⟩
  · rw [shell_gram_any_ref v h0 (r := some h0) (x := none) (y := some h1) (fun h => nomatch h)
      (fun h => h0_ne_h1 (Option.some.inj h).symm), ite_eq_right (fun h => nomatch h)]
  · rw [shell_gram_any_ref v h0 (r := some h0) (x := none) (y := none) (fun h => nomatch h)
      (fun h => nomatch h), ite_eq_left rfl]

/-- Root star (`b = 4`, centre `[]`): Gram `I₄` (entries `1` and `0`). -/
theorem test_b4_star :
    gramG (starAddr [] none) (starAddr [] (some h0)) (starAddr [] (some h0)) = (𝟙 : QStar) ∧
      gramG (starAddr [] none) (starAddr [] (some h0)) (starAddr [] (some h1)) = (𝟘 : QStar) := by
  refine ⟨?_, ?_⟩
  · rw [star_gram, delta_self]
  · rw [star_gram, delta_ne 𝟙 h0_ne_h1]

/-- Metric-vs-Gram countercheck at `b = 4` (shell and root star). -/
theorem test_b4_metric_vs_gram (v : Word (Child four)) :
    sqPol (shellPt v h0 none) (shellPt v h0 (some h0)) (shellPt v h0 (some h1)) ≠
        gramG (shellAddr v h0 none) (shellAddr v h0 (some h0)) (shellAddr v h0 (some h1)) ∧
      sqPol (starPt [] none) (starPt [] (some h0)) (starPt [] (some h1)) ≠
        gramG (starAddr [] none) (starAddr [] (some h0)) (starAddr [] (some h1)) :=
  ⟨shell_sqPol_ne_gram v h0 h0_ne_h1, star_sqPol_ne_gram [] h0_ne_h1⟩

/-- The shell embedded in the completion (`b = 4`): completed distance `2`. -/
theorem test_b4_completion (v : Word (Child four)) :
    completedDist (embedBary (shellPt v h0 none)) (embedBary (shellPt v h0 (some h1))) =
      TreeR.ofQ (𝟙 + 𝟙) :=
  shell_completedDist v h0 (fun h => nomatch h)

/-- No label map transports root-star distances to shell distances (`b = 4`). -/
theorem test_b4_not_isometric (f : Option (Child four) → Option (Child four)) :
    ¬ ∀ x y, globalR (shellAddr [h1] h0 (f x)) (shellAddr [h1] h0 (f y)) =
      globalR (starAddr [] x) (starAddr [] y) :=
  no_isometry_star_to_shell [] [h1] h0 h0 f

end Task34BTests

end Shell
end LocalStar
end
