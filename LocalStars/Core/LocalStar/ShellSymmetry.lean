module

public import LocalStar.TwoStarSimplex
public import LocalStar.ComplexObstruction
public import LocalStar.ZornCoord

@[expose] public section

/-!
# Task 34, Phases B (labelled shell, zero-sum model), C (symmetry controls) and F (Coxeter element)

**Labelled shell.**  At a nonroot vertex `w = c :: v`: labels `Option (Child b)`, `none ↦ v`
(the parent), `some d ↦ d :: c :: v` (`shellAddr`); this is the existing two-star embedding on the
neighbours of `w` (`shellAddr_eq_uembed`).  `shell_globalR`: distinct shell vertices have
measured resistance `2` (via `nbr_globalR`).

**B5. Zero-sum model.**  `shellZ` sends parent-relative coordinates `a : Child b → QStar` to the
sum-zero vector on the `b + 1` labels; it is a linear bijection onto the sum-zero hyperplane and an
isometry from the Gram model `I + J` (`odot_shellZ`), which is the measured shell Gram
(`gramQuad_measured`).  Relative to the parent, the sum-zero child carrier `InS` (`T4` at `b = 4`)
is the Gram-orthogonal complement of the all-children direction `uDir`, with the coordinate dot
product as restricted form (`gramQuad_inS`, `gramQuad_inS_one`, `relative_decomp`,
`relative_decomp_unique`); the relative space has one more dimension than `InS`.

**C. Symmetry and nonselection** (labels of the `b = 4` shell; all actions are on the labels
`Option (Child four)` or on words):
* `cyc5` — an explicitly **chosen** five-cycle `none → q1 → q2 → q3 → q4 → none` on the labelled
  shell; `cyc5_pow5` (fifth power is the identity), `cyc5_order` (no smaller positive power is),
  `cyc5_isometry` (it preserves the measured shell resistances);
* reversal: `cyc5rev` (the reversed order) is the inverse `cyc5⁴` and differs from `cyc5`; another
  order `cyc5alt` gives a five-cycle outside the cyclic group of `cyc5` (`cyc5alt_not_power`): the
  five-cycle is a choice, not extracted from the unordered equidistant shell;
* parent-fixing label maps contain no element of order five: an injective label map fixing the
  parent with fifth power the identity is the identity (`fix_parent_order5`);
* **root-plus-four-children star**: every resistance-preserving label map fixes the centre
  (`star_isometry_fixes_center`), so its isometries have no element of order five
  (`star_isometry_order5`);
* **rooted tree maps** (`IsRootedTreeMap`: root fixed, children of `u` sent to children of the image
  of `u`, injective — satisfied by every root-preserving tree automorphism) preserve depth
  (`rootedTreeMap_depth`), hence never move the parent of a shell onto a child
  (`rootedTreeMap_shell_parent`), so `cyc5` does not extend (`cyc5_not_rooted`); at `b = 4` every
  rooted tree map with `φ⁵ = id` is the identity (`rooted_order5_trivial`, the stronger no-go).

**F. Reflections and the Coxeter element.**  On functions `Option (Child b) → QStar` with the
coordinate pairing `odot`, the reflection in `α` is `z ↦ z − (2⟨z,α⟩/⟨α,α⟩) α` (`reflectG`); for the
root `α = e_i − e_j` (`⟨α,α⟩ = 2`, `odot_root_root`) it is the coordinate transposition
(`reflectG_root`).  For the chosen order `(none, q1, q2, q3, q4)` the product of the four simple
reflections `cox` is the coordinate permutation by `cyc5⁻¹` (`cox_apply`), preserves the relative
(sum-zero) carrier (`osum_cox`), has fifth power the identity (`cox_pow5`) and exact order five
(`cox_order`); it realises the chosen five-cycle (`cox_cyc5`).
-/

open CSR CRing TField TOField FinSum
open ChildModule (dot InS coordSum)

namespace LocalStar
namespace Shell

open FTree

variable {b : TreeN}

/-! ## The labelled shell -/

/-- Shell addresses: `none ↦ v` (the parent of `w = c :: v`), `some d ↦ d :: c :: v`. -/
def shellAddr (v : Word (Child b)) (c : Child b) : Option (Child b) → Word (Child b)
  | none => v
  | some d => d :: c :: v

/-- The shell labels as neighbours in the existing two-star union carrier. -/
def shellUV : Option (Child b) → UV b
  | none => UV.left
  | some d => UV.right d

theorem shellAddr_eq_uembed (v : Word (Child b)) (c : Child b) (x : Option (Child b)) :
    shellAddr v c x = uembed v c (shellUV x) := by
  cases x <;> rfl

theorem shellUV_isNbr (x : Option (Child b)) : IsNbr (shellUV x) := by
  cases x <;> trivial

theorem shellUV_injective {x y : Option (Child b)} (h : shellUV x = shellUV y) : x = y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some _ => exact nomatch h
  | some d => cases y with
    | none => exact nomatch h
    | some e => cases h; rfl

/-- Distinct labels have distinct ambient addresses. -/
theorem shellAddr_injective (v : Word (Child b)) (c : Child b) {x y : Option (Child b)}
    (h : shellAddr v c x = shellAddr v c y) : x = y := by
  cases decEq x y with
  | isTrue e => exact e
  | isFalse ne =>
    rw [shellAddr_eq_uembed, shellAddr_eq_uembed] at h
    exact absurd h (nbr_addr_distinct v c (fun e => ne (shellUV_injective e)))

/-- **B1.** Every two distinct shell vertices have measured global resistance `2`. -/
theorem shell_globalR (v : Word (Child b)) (c : Child b) {x y : Option (Child b)} (h : x ≠ y) :
    globalR (shellAddr v c x) (shellAddr v c y) = 𝟙 + 𝟙 := by
  rw [shellAddr_eq_uembed, shellAddr_eq_uembed]
  exact nbr_globalR v c (shellUV_isNbr x) (shellUV_isNbr y) (fun e => h (shellUV_injective e))

/-- **B1 (`b = 4`).** The five-neighbour shell is equidistant with measured resistance `2`. -/
theorem shell4_globalR (v : Word (Child four)) (c : Child four) {x y : Option (Child four)}
    (h : x ≠ y) : globalR (shellAddr v c x) (shellAddr v c y) = 𝟙 + 𝟙 :=
  shell_globalR v c h

/-- **B2.** Parent-referenced Gram on the four (resp. `b`) children: `G(d,e) = δ_de + 1`. -/
theorem shell_gram (v : Word (Child b)) (c d e : Child b) :
    gramG (shellAddr v c none) (shellAddr v c (some d)) (shellAddr v c (some e)) =
      delta e 𝟙 d + 𝟙 :=
  nbr_gram v c d e


/-! ## B5. The zero-sum coordinate model and the transverse factor -/

/-- Coordinate sum over the `b + 1` shell labels. -/
def osum (z : Option (Child b) → QStar) : QStar := z none + sumC b (fun d => z (some d))

/-- The coordinate dot product on the `b + 1` shell labels. -/
def odot (z z' : Option (Child b) → QStar) : QStar := osum (fun x => z x * z' x)

/-- The parent-relative coordinates `a` (coefficients of `x_{some d} − x_{none}`) as a sum-zero
vector on the `b + 1` labels. -/
def shellZ (a : Child b → QStar) : Option (Child b) → QStar
  | none => -sumC b a
  | some d => a d

theorem osum_shellZ (a : Child b → QStar) : osum (shellZ a) = 𝟘 := neg_add_cancel _

theorem shellZ_add (a a' : Child b → QStar) (x : Option (Child b)) :
    shellZ (fun d => a d + a' d) x = shellZ a x + shellZ a' x := by
  cases x with
  | none => show -sumC b (fun d => a d + a' d) = -sumC b a + -sumC b a'; rw [sumC_add, neg_add]
  | some _ => rfl

theorem shellZ_smul (t : QStar) (a : Child b → QStar) (x : Option (Child b)) :
    shellZ (fun d => t * a d) x = t * shellZ a x := by
  cases x with
  | none => show -sumC b (fun d => t * a d) = t * -sumC b a; rw [sumC_mul_left, mul_neg]
  | some _ => rfl

theorem shellZ_injective {a a' : Child b → QStar} (h : shellZ a = shellZ a') : a = a' :=
  funext fun d => congrFun h (some d)

/-- Every sum-zero vector on the labels is in the image of `shellZ`. -/
theorem shellZ_of_osum {z : Option (Child b) → QStar} (h : osum z = 𝟘) :
    shellZ (fun d => z (some d)) = z := funext fun x => by
  cases x with
  | none =>
    have h' : z none + sumC b (fun d => z (some d)) = 𝟘 := h
    exact (add_eq_zero_iff_eq_neg h').symm
  | some _ => rfl

/-- The Gram model `I + J` on parent-relative coordinates. -/
def gramQuad (a a' : Child b → QStar) : QStar :=
  sumC b (fun d => a d * sumC b (fun e => (delta e 𝟙 d + 𝟙) * a' e))

/-- `⟨a, a'⟩_{I+J} = Σ a a' + (Σ a)(Σ a')`. -/
theorem gramQuad_eq (a a' : Child b → QStar) :
    gramQuad a a' = sumC b (fun d => a d * a' d) + sumC b a * sumC b a' := by
  unfold gramQuad
  rw [sumC_congr (g := fun d => a d * a' d + a d * sumC b a') (fun d => by
    rw [sumC_congr (g := fun e => delta d 𝟙 e * a' e + 𝟙 * a' e) (fun e => by
      rw [right_distrib, delta_comm]), sumC_add, sumC_delta_mul,
      sumC_congr (g := a') (fun e => one_mul _), left_distrib]), sumC_add]
  refine congrArg (HAdd.hAdd _) ?_
  rw [sumC_congr (g := fun d => sumC b a' * a d) (fun d => mul_comm _ _), sumC_mul_left, mul_comm]

/-- **B5. The zero-sum model is an isometry from the Gram model `I + J`.** -/
theorem odot_shellZ (a a' : Child b → QStar) : odot (shellZ a) (shellZ a') = gramQuad a a' := by
  rw [gramQuad_eq]
  show -sumC b a * -sumC b a' + sumC b (fun d => a d * a' d) = _
  rw [neg_mul_neg, add_comm]

/-- **B5. The Gram model is the measured shell Gram** (parent reference). -/
theorem gramQuad_measured (v : Word (Child b)) (c : Child b) (a a' : Child b → QStar) :
    gramQuad a a' = sumC b (fun d => a d * sumC b (fun e =>
      gramG (shellAddr v c none) (shellAddr v c (some d)) (shellAddr v c (some e)) * a' e)) :=
  sumC_congr fun d => congrArg (HMul.hMul _) (sumC_congr fun e => by rw [shell_gram])

/-- **B5. Vertex images.** The relative vector of the shell vertex `some d` is
`shellZ δ_d = e_{some d} − e_{none}`, and the pairing of two vertex images is the measured Gram. -/
theorem shellZ_vertex (d : Child b) (x : Option (Child b)) :
    shellZ (fun e => delta d 𝟙 e) x =
      (match x with | none => -𝟙 | some e => delta d 𝟙 e) := by
  cases x with
  | none => show -sumC b (delta d 𝟙) = -𝟙; rw [sumC_delta]
  | some _ => rfl

theorem odot_shellZ_vertex (v : Word (Child b)) (c d e : Child b) :
    odot (shellZ (fun f => delta d 𝟙 f)) (shellZ (fun f => delta e 𝟙 f)) =
      gramG (shellAddr v c none) (shellAddr v c (some d)) (shellAddr v c (some e)) := by
  rw [odot_shellZ, gramQuad_eq, sumC_congr (g := fun f => delta d 𝟙 f * delta e 𝟙 f) (fun _ => rfl),
    sumC_delta_mul, sumC_delta, sumC_delta, mul_one, shell_gram, delta_comm]

/-- **B5. Transverse factor.** On the sum-zero carrier `InS` (the existing `T4` at `b = 4`) the
Gram form is the coordinate dot product. -/
theorem gramQuad_inS {t t' : Child b → QStar} (ht : InS t) :
    gramQuad t t' = dot t t' := by
  rw [gramQuad_eq]
  have h0 : sumC b t = 𝟘 := ht
  rw [h0, zero_mul, add_zero]
  rfl

/-- The all-children direction `u = Σ_d (x_{some d} − x_{none})`. -/
def uDir : Child b → QStar := fun _ => 𝟙

/-- **B5.** `InS` is Gram-orthogonal to `u`. -/
theorem gramQuad_inS_one {t : Child b → QStar} (ht : InS t) : gramQuad t uDir = 𝟘 := by
  rw [gramQuad_eq]
  have h0 : sumC b t = 𝟘 := ht
  rw [h0, zero_mul, add_zero]
  show sumC b (fun d => t d * 𝟙) = 𝟘
  rw [sumC_congr (g := t) (fun d => mul_one _)]
  exact h0

/-- `G(u, u) = b + b²` (`20` at `b = 4`); in particular `u ∉ InS` for `b ≠ 0`. -/
theorem gramQuad_one_one : gramQuad (b := b) uDir uDir = natCast b + natCast b * natCast b := by
  rw [gramQuad_eq]
  show sumC b (fun _ => (𝟙 : QStar) * 𝟙) + sumC b (fun _ => (𝟙 : QStar)) * sumC b (fun _ => 𝟙) = _
  rw [sumC_congr (g := fun _ => 𝟙) (fun _ => mul_one _), sumC_one]

/-- **B5. Orthogonal decomposition** `a = t + s u` with `t ∈ InS` (explicit, for `b ≠ 0`). -/
theorem relative_decomp (hb : natCast (K := QStar) b ≠ 𝟘) (a : Child b → QStar) :
    InS (fun d => a d + -(inv (natCast (K := QStar) b) * sumC b a)) ∧
      ∀ d, a d = (a d + -(inv (natCast (K := QStar) b) * sumC b a)) + inv (natCast b) * sumC b a * uDir d := by
  refine ⟨?_, fun d => ?_⟩
  · show sumC b (fun d => a d + -(inv (natCast (K := QStar) b) * sumC b a)) = 𝟘
    rw [sumC_add, sumC_neg, sumC_congr (g := fun _ => 𝟙 * (inv (natCast (K := QStar) b) * sumC b a))
      (fun _ => (one_mul _).symm), sumC_mul_right, sumC_one, ← mul_assoc, mul_inv_cancel' hb, one_mul,
      add_neg_cancel]
  · unfold uDir
    rw [mul_one, add_assoc, neg_add_cancel, add_zero]

/-- **B5. Uniqueness of the decomposition** (for `b ≠ 0`). -/
theorem relative_decomp_unique (hb : natCast (K := QStar) b ≠ 𝟘) {t t' : Child b → QStar} {s s' : QStar}
    (ht : InS t) (ht' : InS t') (h : ∀ d, t d + s * uDir d = t' d + s' * uDir d) :
    s = s' ∧ ∀ d, t d = t' d := by
  have hs : sumC b (fun d => t d + s * uDir d) = sumC b (fun d => t' d + s' * uDir d) := sumC_congr h
  have h0 : sumC b t = 𝟘 := ht
  have h0' : sumC b t' = 𝟘 := ht'
  unfold uDir at hs
  rw [sumC_add, sumC_add, h0, h0', zero_add, zero_add, sumC_mul_left, sumC_mul_left, sumC_one] at hs
  have e : s = s' := by
    have h2 : s * natCast b * inv (natCast (K := QStar) b) = s' * natCast b * inv (natCast (K := QStar) b) := by
      rw [hs]
    rw [mul_assoc, mul_assoc, mul_inv_cancel' hb, mul_one, mul_one] at h2
    exact h2
  refine ⟨e, fun d => ?_⟩
  have := h d
  rw [e] at this
  exact add_right_cancel this


/-! ## B3. The root-plus-children star (definitions) -/

/-- Star addresses: `none ↦ u` (the centre), `some d ↦ d :: u`. -/
def starAddr (u : Word (Child b)) : Option (Child b) → Word (Child b)
  | none => u
  | some d => d :: u

/-- **B3.** The centre-referenced resistance Gram of an outward star is `δ_de` (`I_b`). -/
theorem star_gram (u : Word (Child b)) (d e : Child b) :
    gramG (starAddr u none) (starAddr u (some d)) (starAddr u (some e)) = delta e 𝟙 d := by
  cases Child.decEq d e with
  | isTrue h =>
    rw [h, delta_self]
    show gramG u (e :: u) (e :: u) = 𝟙
    rw [gramG_diag, globalR_parent_child]
  | isFalse h =>
    rw [delta_ne 𝟙 h]
    show inv (𝟙 + 𝟙) * (globalR u (d :: u) + globalR u (e :: u) + -globalR (d :: u) (e :: u)) = 𝟘
    rw [globalR_parent_child, globalR_parent_child, globalR_siblings u h, add_neg_cancel, mul_zero]

/-- The star has a centre–child pair at resistance `1`. -/
theorem star_globalR_center (u : Word (Child b)) (d : Child b) :
    globalR (starAddr u none) (starAddr u (some d)) = 𝟙 :=
  globalR_parent_child u d

theorem one_ne_two : (𝟙 : QStar) ≠ 𝟙 + 𝟙 := fun h =>
  zero_ne_one (add_left_cancel (show (𝟙 : QStar) + 𝟘 = 𝟙 + 𝟙 by rw [add_zero]; exact h))

/-! ## Shell isometries are exactly the injective label maps -/

/-- **C1.** A label map preserves all measured shell resistances iff it is injective: the isometry
group of the equidistant shell is the full permutation group of its `b + 1` labels. -/
theorem shell_isometry_iff (v : Word (Child b)) (c : Child b) (f : Option (Child b) → Option (Child b)) :
    (∀ x y, globalR (shellAddr v c (f x)) (shellAddr v c (f y)) = globalR (shellAddr v c x) (shellAddr v c y)) ↔
      (∀ x y, f x = f y → x = y) := by
  constructor
  · intro h x y hxy
    have e := h x y
    rw [hxy, globalR_self] at e
    exact shellAddr_injective v c ((globalR_eq_zero_iff _ _).mp e.symm)
  · intro hf x y
    cases decEq x y with
    | isTrue e => rw [e, globalR_self, globalR_self]
    | isFalse ne => rw [shell_globalR v c ne, shell_globalR v c (fun e => ne (hf x y e))]

/-! ## C2. A chosen five-cycle on the labelled shell (`b = 4`) -/

/-- The five shell labels at arity four. -/
abbrev L5 : Type := Option (Child four)

theorem L5_cases (x : L5) : x = none ∨ x = some q1 ∨ x = some q2 ∨ x = some q3 ∨ x = some q4 := by
  cases x with
  | none => exact Or.inl rfl
  | some d =>
    rcases four_cases d with h | h | h | h <;> rw [h]
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- **C2. The chosen five-cycle** `none → q1 → q2 → q3 → q4 → none` (an explicit choice of
labelling and order; not derived from the unordered response). -/
def cyc5 : L5 → L5
  | none => some q1
  | some d => if d = q1 then some q2 else if d = q2 then some q3 else if d = q3 then some q4 else none

/-- **C2.** `cyc5⁵ = id`. -/
theorem cyc5_pow5 (x : L5) : cyc5 (cyc5 (cyc5 (cyc5 (cyc5 x)))) = x := by
  rcases L5_cases x with h | h | h | h | h <;> rw [h] <;> decide

/-- **C2.** Exact order five: no positive power below five is the identity (all move `none`). -/
theorem cyc5_order :
    cyc5 none ≠ none ∧ cyc5 (cyc5 none) ≠ none ∧ cyc5 (cyc5 (cyc5 none)) ≠ none ∧
      cyc5 (cyc5 (cyc5 (cyc5 none))) ≠ none := by decide

theorem cyc5_injective {x y : L5} (h : cyc5 x = cyc5 y) : x = y := by
  rw [← cyc5_pow5 x, ← cyc5_pow5 y, h]

/-- **C2.** `cyc5` is an isometry of the measured shell resistances (at every nonroot `w`). -/
theorem cyc5_isometry (v : Word (Child four)) (c : Child four) (x y : L5) :
    globalR (shellAddr v c (cyc5 x)) (shellAddr v c (cyc5 y)) = globalR (shellAddr v c x) (shellAddr v c y) :=
  (shell_isometry_iff v c cyc5).mpr (fun _ _ => cyc5_injective) x y

/-- **C2 (reversal).** The reversed order `none → q4 → q3 → q2 → q1 → none`. -/
def cyc5rev : L5 → L5
  | none => some q4
  | some d => if d = q4 then some q3 else if d = q3 then some q2 else if d = q2 then some q1 else none

/-- The reversed order is the inverse `cyc5⁴`. -/
theorem cyc5rev_eq (x : L5) : cyc5rev x = cyc5 (cyc5 (cyc5 (cyc5 x))) := by
  rcases L5_cases x with h | h | h | h | h <;> rw [h] <;> decide

theorem cyc5rev_cyc5 (x : L5) : cyc5rev (cyc5 x) = x := by rw [cyc5rev_eq, cyc5_pow5]

theorem cyc5_cyc5rev (x : L5) : cyc5 (cyc5rev x) = x := by
  rcases L5_cases x with h | h | h | h | h <;> rw [h] <;> decide

theorem cyc5rev_pow5 (x : L5) : cyc5rev (cyc5rev (cyc5rev (cyc5rev (cyc5rev x)))) = x := by
  rcases L5_cases x with h | h | h | h | h <;> rw [h] <;> decide

/-- Reversing the chosen order changes the cycle. -/
theorem cyc5rev_ne : cyc5rev ≠ cyc5 := fun h => absurd (congrFun h none) (by decide)

/-- **C2 (another order).** `none → q2 → q1 → q3 → q4 → none`. -/
def cyc5alt : L5 → L5
  | none => some q2
  | some d => if d = q2 then some q1 else if d = q1 then some q3 else if d = q3 then some q4 else none

theorem cyc5alt_pow5 (x : L5) : cyc5alt (cyc5alt (cyc5alt (cyc5alt (cyc5alt x)))) = x := by
  rcases L5_cases x with h | h | h | h | h <;> rw [h] <;> decide

/-- **C2.** The other order gives a five-cycle that is not a power of `cyc5`: the cyclic group of a
five-cycle depends on the chosen order. -/
theorem cyc5alt_not_power :
    cyc5alt ≠ cyc5 ∧ cyc5alt ≠ (fun x => cyc5 (cyc5 x)) ∧ cyc5alt ≠ (fun x => cyc5 (cyc5 (cyc5 x))) ∧
      cyc5alt ≠ (fun x => cyc5 (cyc5 (cyc5 (cyc5 x)))) ∧ cyc5alt ≠ (fun x => x) :=
  ⟨fun h => absurd (congrFun h none) (by decide), fun h => absurd (congrFun h (some q2)) (by decide),
    fun h => absurd (congrFun h none) (by decide), fun h => absurd (congrFun h none) (by decide),
    fun h => absurd (congrFun h none) (by decide)⟩

/-! ## C1. Parent-fixing maps, the root star and rooted tree maps have no element of order five -/

/-- Pigeonhole for five children of a four-ary vertex. -/
theorem pigeon5 (a0 a1 a2 a3 a4 : Child four) :
    a0 = a1 ∨ a0 = a2 ∨ a0 = a3 ∨ a0 = a4 ∨ a1 = a2 ∨ a1 = a3 ∨ a1 = a4 ∨ a2 = a3 ∨ a2 = a4 ∨ a3 = a4 := by
  rcases four_cases a0 with rfl|rfl|rfl|rfl <;> rcases four_cases a1 with rfl|rfl|rfl|rfl <;>
  rcases four_cases a2 with rfl|rfl|rfl|rfl <;> rcases four_cases a3 with rfl|rfl|rfl|rfl <;>
  rcases four_cases a4 with rfl|rfl|rfl|rfl <;> decide

/-- A period argument: an injective map with a five-periodic orbit having a repetition among its
first five points fixes the starting point. -/
theorem period5 {α : Type} (f : α → α) (hf : ∀ a a', f a = f a' → a = a') (x0 x1 x2 x3 x4 : α)
    (e1 : f x0 = x1) (e2 : f x1 = x2) (e3 : f x2 = x3) (e4 : f x3 = x4) (e5 : f x4 = x0)
    (hp : x0 = x1 ∨ x0 = x2 ∨ x0 = x3 ∨ x0 = x4 ∨ x1 = x2 ∨ x1 = x3 ∨ x1 = x4 ∨ x2 = x3 ∨ x2 = x4 ∨
      x3 = x4) : x1 = x0 := by
  have c2 : x0 = x2 → x1 = x0 := fun h => by
    have h3 : x3 = x1 := by rw [← e3, ← h, e1]
    have h4 : x4 = x0 := by rw [← e4, h3, e2, h]
    rw [← e1, ← h4, e5]
    exact h4.symm
  have c3 : x0 = x3 → x1 = x0 := fun h => by
    have h4 : x4 = x1 := by rw [← e4, ← h, e1]
    exact c2 (by rw [← e5, h4, e2])
  have c4 : x0 = x4 → x1 = x0 := fun h => by rw [← e1, h, e5]; exact h
  rcases hp with h | h | h | h | h | h | h | h | h | h
  · exact h.symm
  · exact c2 h
  · exact c3 h
  · exact c4 h
  · exact (hf _ _ (by rw [e1, e2, h])).symm
  · exact c2 (hf _ _ (by rw [e1, e3, h]))
  · exact c3 (hf _ _ (by rw [e1, e4, h]))
  · exact (hf _ _ (hf _ _ (by rw [e1, e2, e3, h]))).symm
  · exact c2 (hf _ _ (hf _ _ (by rw [e1, e2, e3, e4, h])))
  · exact (hf _ _ (hf _ _ (hf _ _ (by rw [e1, e2, e3, e4, h])))).symm

/-- **C1. Parent-fixing label maps of the `b = 4` shell have no element of order five**: an
injective label map fixing the parent with `f⁵ = id` is the identity. -/
theorem fix_parent_order5 (f : L5 → L5) (hf : ∀ x y, f x = f y → x = y) (h0 : f none = none)
    (h5 : ∀ x, f (f (f (f (f x)))) = x) (x : L5) : f x = x := by
  cases x with
  | none => exact h0
  | some d =>
    have hs : ∀ e : Child four, ∃ e', f (some e) = some e' := fun e => by
      cases h : f (some e) with
      | none => exact absurd (hf _ _ (h.trans h0.symm)) (fun h' => nomatch h')
      | some e' => exact ⟨e', rfl⟩
    obtain ⟨d1, e1⟩ := hs d
    obtain ⟨d2, e2⟩ := hs d1
    obtain ⟨d3, e3⟩ := hs d2
    obtain ⟨d4, e4⟩ := hs d3
    have e5 : f (some d4) = some d := by rw [← e4, ← e3, ← e2, ← e1, h5]
    have hp : some d = some d1 ∨ some d = some d2 ∨ some d = some d3 ∨ some d = some d4 ∨
        some d1 = some d2 ∨ some d1 = some d3 ∨ some d1 = some d4 ∨ some d2 = some d3 ∨
        some d2 = some d4 ∨ some d3 = some d4 := by
      rcases pigeon5 d d1 d2 d3 d4 with h | h | h | h | h | h | h | h | h | h <;> rw [h]
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))
    rw [e1]
    exact period5 f hf _ _ _ _ _ e1 e2 e3 e4 e5 hp

/-- The parent label is the only one moved by every power of `cyc5`; in particular `cyc5` and its
powers `cyc5^k` (`1 ≤ k ≤ 4`) do not fix the parent. -/
theorem cyc5_moves_parent : cyc5 none ≠ none := cyc5_order.1

/-- In the root-plus-children star, only the centre is at resistance `1` from a child. -/
theorem star_dist_one {u : Word (Child b)} {d : Child b} {y : Option (Child b)}
    (h : globalR (starAddr u (some d)) (starAddr u y) = 𝟙) : y = none := by
  cases y with
  | none => rfl
  | some e =>
    show some e = none
    exfalso
    cases decEq d e with
    | isTrue de => rw [de] at h; rw [globalR_self] at h; exact zero_ne_one h
    | isFalse ne =>
      have h' : globalR (d :: u) (e :: u) = 𝟙 := h
      rw [globalR_siblings u ne] at h'
      exact one_ne_two h'.symm

/-- **C1. Every resistance-preserving label map of the root-plus-children star fixes the centre**
(arity with two distinct children). -/
theorem star_isometry_fixes_center (u : Word (Child b)) {c1 c2 : Child b} (h12 : c1 ≠ c2)
    (g : Option (Child b) → Option (Child b))
    (hg : ∀ x y, globalR (starAddr u (g x)) (starAddr u (g y)) = globalR (starAddr u x) (starAddr u y)) :
    g none = none := by
  cases hn : g none with
  | none => rfl
  | some d =>
    have a1 : g (some c1) = none := star_dist_one (d := d) (by rw [← hn, hg]; exact star_globalR_center u c1)
    have a2 : g (some c2) = none := star_dist_one (d := d) (by rw [← hn, hg]; exact star_globalR_center u c2)
    have e := hg (some c1) (some c2)
    rw [a1, a2, globalR_self] at e
    have e' : (𝟘 : QStar) = globalR (c1 :: u) (c2 :: u) := e
    rw [globalR_siblings u h12] at e'
    exact absurd e'.symm two_ne_zero'

/-- **C1. The isometries of the `b = 4` root-plus-four-children star have no element of order
five**: a resistance-preserving label map with fifth power the identity is the identity. -/
theorem star_isometry_order5 (u : Word (Child four)) (g : L5 → L5)
    (hg : ∀ x y, globalR (starAddr u (g x)) (starAddr u (g y)) = globalR (starAddr u x) (starAddr u y))
    (h5 : ∀ x, g (g (g (g (g x)))) = x) (x : L5) : g x = x := by
  have hinj : ∀ x y, g x = g y → x = y := fun x y h => by
    have e := hg x y
    rw [h, globalR_self] at e
    have e2 := (globalR_eq_zero_iff _ _).mp e.symm
    cases x with
    | none => cases y with
      | none => rfl
      | some _ => exact absurd e2 (fun h' => List.cons_ne_self _ _ h'.symm)
    | some d => cases y with
      | none => exact absurd e2 (fun h' => List.cons_ne_self _ _ h')
      | some e => exact congrArg some (List.cons.inj e2).1
  exact fix_parent_order5 g hinj (star_isometry_fixes_center u (c1 := q1) (c2 := q2) (by decide) g hg) h5 x

/-- **Rooted tree maps**: the root is fixed, the children of `u` are sent to children of the image
of `u`, and the map is injective.  Every root-preserving automorphism of the rooted `b`-ary word
tree satisfies these three conditions. -/
def IsRootedTreeMap (φ : Word (Child b) → Word (Child b)) : Prop :=
  φ [] = [] ∧ (∀ u c, ∃ c', φ (c :: u) = c' :: φ u) ∧ (∀ u u', φ u = φ u' → u = u')

/-- Example: every injective alphabet map acts as a rooted tree map (letterwise). -/
theorem alphabet_rootedTreeMap (σ : Child b → Child b) (hσ : ∀ c d, σ c = σ d → c = d) :
    IsRootedTreeMap (List.map σ) := by
  refine ⟨rfl, fun u c => ⟨σ c, rfl⟩, ?_⟩
  intro u
  induction u with
  | nil => intro u' h; cases u' with
    | nil => rfl
    | cons _ _ => exact nomatch h
  | cons c u ih => intro u' h; cases u' with
    | nil => exact nomatch h
    | cons c' u' =>
      have h' := List.cons.inj h
      rw [hσ c c' h'.1, ih u' h'.2]

/-- Rooted tree maps preserve depth. -/
theorem rootedTreeMap_depth {φ : Word (Child b) → Word (Child b)} (h : IsRootedTreeMap φ) :
    ∀ u, Word.depth (φ u) = Word.depth u
  | [] => by rw [h.1]
  | c :: u => by
    obtain ⟨c', hc⟩ := h.2.1 u c
    rw [hc]
    show TreeN.succ (Word.depth (φ u)) = TreeN.succ (Word.depth u)
    rw [rootedTreeMap_depth h u]

theorem ne_succ_succ : (n : TreeN) → n ≠ TreeN.succ (TreeN.succ n)
  | [], h => nomatch h
  | _ :: n, h => ne_succ_succ n (List.cons.inj h).2

/-- **C3.** A rooted tree map never sends the parent of a shell to a child of the shell. -/
theorem rootedTreeMap_shell_parent {φ : Word (Child b) → Word (Child b)} (h : IsRootedTreeMap φ)
    (v : Word (Child b)) (c : Child b) {y : Option (Child b)}
    (hy : φ (shellAddr v c none) = shellAddr v c y) : y = none := by
  cases y with
  | none => rfl
  | some d =>
    exfalso
    have e := rootedTreeMap_depth h v
    have hy' : φ v = d :: c :: v := hy
    rw [hy'] at e
    exact ne_succ_succ (Word.depth v) e.symm

/-- **C3.** The chosen order-five shell permutation does not extend to a rooted tree map (in
particular not to a root-preserving tree automorphism), at any nonroot `w = c :: v`. -/
theorem cyc5_not_rooted (v : Word (Child four)) (c : Child four) {φ : Word (Child four) → Word (Child four)}
    (h : IsRootedTreeMap φ) : ¬ ∀ x, φ (shellAddr v c x) = shellAddr v c (cyc5 x) := fun H =>
  nomatch rootedTreeMap_shell_parent h v c (H none)

/-- **C3 (stronger no-go, `b = 4`).** Every rooted tree map of the four-ary tree with `φ⁵ = id` is
the identity. -/
theorem rooted_order5_trivial {φ : Word (Child four) → Word (Child four)} (h : IsRootedTreeMap φ)
    (h5 : ∀ u, φ (φ (φ (φ (φ u)))) = u) : ∀ u, φ u = u
  | [] => h.1
  | c :: u => by
    have ih := rooted_order5_trivial h h5 u
    have hs : ∀ e : Child four, ∃ e', φ (e :: u) = e' :: u := fun e => by
      obtain ⟨e', he⟩ := h.2.1 u e
      exact ⟨e', by rw [he, ih]⟩
    obtain ⟨d1, e1⟩ := hs c
    obtain ⟨d2, e2⟩ := hs d1
    obtain ⟨d3, e3⟩ := hs d2
    obtain ⟨d4, e4⟩ := hs d3
    have e5 : φ (d4 :: u) = c :: u := by rw [← e4, ← e3, ← e2, ← e1, h5]
    have hw : ∀ {a a' : Child four}, a = a' → a :: u = a' :: u := fun h' => by rw [h']
    have hp : c :: u = d1 :: u ∨ c :: u = d2 :: u ∨ c :: u = d3 :: u ∨ c :: u = d4 :: u ∨
        d1 :: u = d2 :: u ∨ d1 :: u = d3 :: u ∨ d1 :: u = d4 :: u ∨ d2 :: u = d3 :: u ∨
        d2 :: u = d4 :: u ∨ d3 :: u = d4 :: u := by
      rcases pigeon5 c d1 d2 d3 d4 with h' | h' | h' | h' | h' | h' | h' | h' | h' | h'
      · exact Or.inl (hw h')
      · exact Or.inr (Or.inl (hw h'))
      · exact Or.inr (Or.inr (Or.inl (hw h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (hw h'))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hw h')))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hw h'))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hw h')))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hw h'))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (hw h')))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (hw h')))))))))
    rw [e1]
    exact period5 φ h.2.2 _ _ _ _ _ e1 e2 e3 e4 e5 hp

/-! ## F. Reflections in the zero-sum model and the Coxeter element -/

/-- Indicator vectors `e_x` on the `b + 1` labels. -/
def oind : Option (Child b) → Option (Child b) → QStar
  | none, none => 𝟙
  | none, some _ => 𝟘
  | some _, none => 𝟘
  | some e, some d => delta e 𝟙 d

theorem oind_self (x : Option (Child b)) : oind x x = 𝟙 := by
  cases x with
  | none => rfl
  | some e => exact delta_self e 𝟙

theorem oind_ne {x y : Option (Child b)} (h : x ≠ y) : oind x y = 𝟘 := by
  cases x with
  | none => cases y with
    | none => exact absurd rfl h
    | some _ => rfl
  | some e => cases y with
    | none => rfl
    | some d => exact delta_ne 𝟙 (fun h' => h (by rw [h']))

theorem osum_add (f g : Option (Child b) → QStar) :
    osum (fun x => f x + g x) = osum f + osum g := by
  show f none + g none + sumC b (fun d => f (some d) + g (some d)) =
    (f none + sumC b (fun d => f (some d))) + (g none + sumC b (fun d => g (some d)))
  rw [sumC_add, add_add_add_comm]

theorem osum_neg (f : Option (Child b) → QStar) : osum (fun x => -f x) = -osum f := by
  show -f none + sumC b (fun d => -f (some d)) = -(f none + sumC b (fun d => f (some d)))
  rw [sumC_neg, neg_add]

/-- `⟨z, e_x⟩ = z x`. -/
theorem odot_oind (z : Option (Child b) → QStar) (x : Option (Child b)) : odot z (oind x) = z x := by
  cases x with
  | none =>
    show z none * 𝟙 + sumC b (fun d => z (some d) * 𝟘) = z none
    rw [mul_one, sumC_congr (g := fun _ => 𝟘) (fun _ => mul_zero _), sumC_zero, add_zero]
  | some e =>
    show z none * 𝟘 + sumC b (fun d => z (some d) * delta e 𝟙 d) = z (some e)
    rw [mul_zero, zero_add]
    exact sumC_mul_delta e (fun d => z (some d))

/-- The root `e_i − e_j`. -/
def rootV (i j : Option (Child b)) : Option (Child b) → QStar := fun y => oind i y + -oind j y

theorem odot_rootV (z : Option (Child b) → QStar) (i j : Option (Child b)) :
    odot z (rootV i j) = z i + -z j := by
  show osum (fun x => z x * (oind i x + -oind j x)) = _
  rw [← odot_oind z i, ← odot_oind z j]
  unfold odot
  rw [← osum_neg, ← osum_add]
  refine congrArg osum (funext fun x => ?_)
  rw [left_distrib, mul_neg]

/-- **F.** `⟨α, α⟩ = 2` for the root `α = e_i − e_j`, `i ≠ j`. -/
theorem odot_root_root {i j : Option (Child b)} (h : i ≠ j) : odot (rootV i j) (rootV i j) = 𝟙 + 𝟙 := by
  rw [odot_rootV]
  show oind i i + -oind j i + -(oind i j + -oind j j) = 𝟙 + 𝟙
  rw [oind_self, oind_self, oind_ne (fun e => h e.symm), oind_ne h, neg_zero, add_zero, zero_add, neg_neg]

/-- **F. The reflection** in `α` for the quadratic pairing `odot`:
`z ↦ z − (2 ⟨z, α⟩ / ⟨α, α⟩) α`. -/
def reflectG (α z : Option (Child b) → QStar) : Option (Child b) → QStar :=
  fun y => z y + -(inv (odot α α) * ((𝟙 + 𝟙) * odot z α) * α y)

/-- The transposition of two labels. -/
def swapO (i j : Option (Child b)) (y : Option (Child b)) : Option (Child b) :=
  if y = i then j else if y = j then i else y

/-- **F.** The reflection in a root `e_i − e_j` is the coordinate transposition of `i` and `j`. -/
theorem reflectG_root {i j : Option (Child b)} (h : i ≠ j) (z : Option (Child b) → QStar) :
    reflectG (rootV i j) z = fun y => z (swapO i j y) := by
  funext y
  unfold reflectG
  rw [odot_root_root h, odot_rootV, ← mul_assoc, inv_mul_self two_ne_zero', one_mul]
  unfold swapO rootV
  cases decEq y i with
  | isTrue hy =>
    rw [ite_eq_left hy, hy, oind_self, oind_ne (fun e => h e.symm), neg_zero, add_zero, mul_one, neg_add,
      neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  | isFalse hy =>
    rw [ite_eq_right hy]
    cases decEq y j with
    | isTrue hy' =>
      rw [ite_eq_left hy', hy', oind_self, oind_ne h, zero_add, mul_neg, mul_one, neg_neg, add_comm,
        add_assoc, neg_add_cancel, add_zero]
    | isFalse hy' =>
      rw [ite_eq_right hy', oind_ne (fun e => hy e.symm), oind_ne (fun e => hy' e.symm), neg_zero, add_zero,
        mul_zero, neg_zero, add_zero]

/-- **F. The Coxeter element** of the chosen order `(none, q1, q2, q3, q4)`: the product
`s₁ s₂ s₃ s₄` of the simple reflections in `e_none − e_q1`, `e_q1 − e_q2`, `e_q2 − e_q3`,
`e_q3 − e_q4`. -/
def cox (z : L5 → QStar) : L5 → QStar :=
  reflectG (rootV none (some q1)) (reflectG (rootV (some q1) (some q2))
    (reflectG (rootV (some q2) (some q3)) (reflectG (rootV (some q3) (some q4)) z)))

theorem cox_perm (y : L5) :
    swapO (some q3) (some q4) (swapO (some q2) (some q3) (swapO (some q1) (some q2) (swapO none (some q1) y))) =
      cyc5rev y := by
  rcases L5_cases y with h | h | h | h | h <;> rw [h] <;> decide

/-- **F.** The Coxeter element is the coordinate permutation by `cyc5⁻¹ = cyc5rev`. -/
theorem cox_apply (z : L5 → QStar) (y : L5) : cox z y = z (cyc5rev y) := by
  unfold cox
  rw [reflectG_root (by decide), reflectG_root (by decide), reflectG_root (by decide),
    reflectG_root (by decide)]
  exact congrArg z (cox_perm y)

/-- **F.** It realises the chosen five-cycle: `(cox z)(cyc5 y) = z y`. -/
theorem cox_cyc5 (z : L5 → QStar) (y : L5) : cox z (cyc5 y) = z y := by
  rw [cox_apply, cyc5rev_cyc5]

/-- **F.** `cox⁵ = id`. -/
theorem cox_pow5 (z : L5 → QStar) : cox (cox (cox (cox (cox z)))) = z := by
  funext y
  rw [cox_apply, cox_apply, cox_apply, cox_apply, cox_apply, cyc5rev_pow5]

/-- **F. Exact order five**: `cox^k ≠ id` for `k = 1, 2, 3, 4` (witness: the indicator of the
parent label). -/
theorem cox_order :
    cox (oind none) ≠ oind none ∧ cox (cox (oind none)) ≠ oind none ∧
      cox (cox (cox (oind none))) ≠ oind none ∧ cox (cox (cox (cox (oind none)))) ≠ oind none := by
  have h10 : (𝟙 : QStar) ≠ 𝟘 := fun h => zero_ne_one h.symm
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have e := congrFun h (some q1)
    rw [cox_apply] at e
    exact h10 e
  · have e := congrFun h (some q2)
    rw [cox_apply, cox_apply] at e
    exact h10 e
  · have e := congrFun h (some q3)
    rw [cox_apply, cox_apply, cox_apply] at e
    exact h10 e
  · have e := congrFun h (some q4)
    rw [cox_apply, cox_apply, cox_apply, cox_apply] at e
    exact h10 e

open PolyId in
theorem c_sum5 : polyCheck (PE.var Zorn.i4 + (PE.zero + PE.var Zorn.i0 + PE.var Zorn.i1 + PE.var Zorn.i2 + PE.var Zorn.i3))
    (PE.var Zorn.i0 + (PE.zero + PE.var Zorn.i1 + PE.var Zorn.i2 + PE.var Zorn.i3 + PE.var Zorn.i4)) = true := by
  decide +kernel

/-- **F.** The Coxeter element preserves the relative (sum-zero) carrier: `osum (cox z) = osum z`. -/
theorem osum_cox (z : L5 → QStar) : osum (cox z) = osum z := by
  show cox z none + (𝟘 + cox z (some q1) + cox z (some q2) + cox z (some q3) + cox z (some q4)) =
    z none + (𝟘 + z (some q1) + z (some q2) + z (some q3) + z (some q4))
  rw [cox_apply, cox_apply, cox_apply, cox_apply, cox_apply]
  exact PolyId.polyCheck_sound (PolyId.lookup [z none, z (some q1), z (some q2), z (some q3), z (some q4)]) c_sum5

/-- **F.** The Coxeter element is an isometry of the coordinate pairing. -/
theorem odot_cox (z z' : L5 → QStar) : odot (cox z) (cox z') = odot z z' := by
  show osum (fun x => cox z x * cox z' x) = osum (fun x => z x * z' x)
  have e : (fun x => cox z x * cox z' x) = cox (fun x => z x * z' x) :=
    funext fun x => by rw [cox_apply, cox_apply, cox_apply]
  rw [e, osum_cox]

end Shell
end LocalStar
end
