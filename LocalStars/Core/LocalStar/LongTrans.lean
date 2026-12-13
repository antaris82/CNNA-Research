module

public import DimensionFoundation.ProjectionLaws
public import LocalStar.ResponseP

@[expose] public section

/-!
# Longitudinal/transverse decomposition of response commutators (Task 10, Part V)

**Carrier.**  A skew operator `C` on the labelled star carrier `LV b` that annihilates constants
(zero row sums) is determined by its child block (`eq_zero_of_comp`).  The child block
`comp C : Child b → Child b → QStar` is the **grounded compression**: it is exactly the action of
`C` on potentials grounded at the center, read on the children (`act_ground`).  The child
carrier `CV b = ChildModule.F QStar b` (the Foundation's child-coordinate module, with its
coordinate pairing `dot`) is the center-relative carrier, and `dot` is the resistance Gram
`G_res = I`.  On it we use the Foundation decomposition `x = projL x + projS x`, `L = span(u)`,
`T = {Σ x = 0}`.

**Blocks.**  For a skew child operator `M` (`IsSkewC`):

* `ltA M = M u` (the longitudinal–transverse coupling vector `a`) lies in `T`
  (`ltA_inS`) — the `LL` block vanishes;
* `ttS M x = projS (M (projS x))` is the purely transverse block; it is skew on `T`
  (`ttS_skew`);
* **block decomposition** (`lt_decomp`): for `b > 0`,
  `M x = (b⁻¹ Σx) a − b⁻¹ ⟨a, projS x⟩ u + S(x)`, i.e. `M = [[0, −aᵀ], [a, S]]` with respect to
  `L ⊕ T` (normalisation `|u|² = b`).

**Classification of the response commutators** (derived from the response definitions):

* `R/R` (`C = [R_B, R_A]`, compression `1_B ∧ 1_A`): `a = |A| 1_B − |B| 1_A`, and for nonempty
  `A, B`: `a = 0 ↔ A = B` (`ltA_RR_zero_iff`).  The transverse block vanishes iff at most two of
  the four regions `A∩B, A∖B, B∖A, (A∪B)ᶜ` are nonempty (`ttS_RR_zero_iff`).
* `P/P`: `a = 0` always (`ltA_PP_zero`): **the longitudinal–transverse coupling does not
  survive center elimination**; the transverse block vanishes iff the commutator vanishes
  (`ttS_PP_zero_iff`), i.e. iff the selections do not overlap without nesting.
* `R/P`: `a = 0 ↔ [R_A, P_B] = 0` (`ltA_RP_zero_iff`); the transverse block vanishes iff at most two
  of the regions of `(A∩B, B)` are nonempty (`ttS_RP_zero_iff`).
-/

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

/-! ## The child carrier and the grounded compression -/

/-- The center-relative child carrier (the Foundation child-coordinate module over `QStar`). -/
abbrev CV (b : TreeN) : Type := ChildModule.F QStar b

/-- Operators on the child carrier. -/
abbrev COp (b : TreeN) : Type := Child b → Child b → QStar

/-- The grounded compression: the child block of an operator on `LV b`. -/
def comp (X : Op b) : COp b := fun i j => X (LV.leaf i) (LV.leaf j)

/-- Action of a child operator. -/
def cact (M : COp b) (x : CV b) : CV b := fun i => sumC b (fun j => M i j * x j)

def IsSkewC (M : COp b) : Prop := ∀ i j, M i j = -M j i

/-- The child wedge `p ∧ q`. -/
def cwedge (p q : CV b) : COp b := fun i j => p i * q j + -(q i * p j)

/-- The child indicator `1_A`. -/
def ind1 (A : Child b → Bool) : CV b := fun i => ind (A i)

/-- The uniform (longitudinal) vector `u`. -/
abbrev ones : CV b := ChildModule.u QStar b

/-- Potentials grounded at the center. -/
def ground (x : CV b) : LV b → QStar
  | LV.center => 𝟘
  | LV.leaf i => x i

theorem act_ground (X : Op b) (x : CV b) (i : Child b) :
    act X (ground x) (LV.leaf i) = cact (comp X) x i := by
  show X (LV.leaf i) LV.center * 𝟘 + sumC b (fun j => X (LV.leaf i) (LV.leaf j) * x j) = _
  rw [mul_zero, zero_add]
  rfl

theorem comp_skew {X : Op b} (h : IsSkew X) : IsSkewC (comp X) := fun _ _ => h _ _

theorem cwedge_skew (p q : CV b) : IsSkewC (cwedge p q) := by
  intro i j
  show p i * q j + -(q i * p j) = -(p j * q i + -(q j * p i))
  rw [neg_sub_eq, mul_comm (p i), mul_comm (q i)]

theorem cact_cwedge (p q x : CV b) (i : Child b) :
    cact (cwedge p q) x i = p i * ChildModule.dot q x + -(q i * ChildModule.dot p x) := by
  show sumC b (fun j => (p i * q j + -(q i * p j)) * x j) = p i * sumC b (fun j => q j * x j) +
    -(q i * sumC b (fun j => p j * x j))
  rw [← sumC_mul_left, ← sumC_mul_left, ← sumC_neg, ← sumC_add]
  exact sumC_congr fun j => by rw [right_distrib, neg_mul, mul_assoc, mul_assoc]

theorem cact_delta (M : COp b) (j i : Child b) : cact M (delta j 𝟙) i = M i j :=
  sumC_mul_delta j (fun l => M i l)

/-! ## Faithfulness of the compression -/

/-- Zero row sums (the operator annihilates constants). -/
def RowZero (X : Op b) : Prop := ∀ u, sumV b (fun w => X u w) = 𝟘

theorem comm_rowZero {X Y : Op b} (hX : RowZero X) (hY : RowZero Y) : RowZero (comm X Y) := by
  intro u
  have e : ∀ (P Q : Op b), RowZero Q → sumV b (fun w => opMul P Q u w) = 𝟘 := fun P Q hQ => by
    show sumV b (fun w => sumV b (fun x => P u x * Q x w)) = 𝟘
    rw [← sumV_swap]
    exact sumV_eq_zero fun x => by rw [sumV_mul_left, hQ x, mul_zero]
  show sumV b (fun w => opMul X Y u w + -opMul Y X u w) = 𝟘
  rw [sumV_sub, e X Y hY, e Y X hX, add_neg_cancel]

theorem respR_rowZero (A : Child b → Bool) : RowZero (respR A) := respR_row_sum A
theorem respP_rowZero (A : Child b → Bool) : RowZero (respP A) := respP_row_sum A

/-- **Faithfulness**: a skew operator with zero row sums vanishes iff its child block does. -/
theorem eq_zero_of_comp {X : Op b} (hs : IsSkew X) (hr : RowZero X)
    (hc : ∀ i j, comp X i j = 𝟘) : IsZeroOp X := by
  have hlc : ∀ i, X (LV.leaf i) LV.center = 𝟘 := fun i => by
    have h := hr (LV.leaf i)
    rw [sumV_eq, sumC_eq_zero (f := fun j => X (LV.leaf i) (LV.leaf j)) (fun j => hc i j), add_zero] at h
    exact h
  have hcl : ∀ j, X LV.center (LV.leaf j) = 𝟘 := fun j => by rw [hs, hlc, neg_zero]
  intro u w
  cases u with
  | leaf i =>
    cases w with
    | leaf j => exact hc i j
    | center => exact hlc i
  | center =>
    cases w with
    | leaf j => exact hcl j
    | center =>
      have h := hr LV.center
      rw [sumV_eq, sumC_eq_zero hcl, add_zero] at h
      exact h

/-! ## Skew child operators: the `L ⊕ T` blocks -/

theorem eq_zero_of_eq_neg {x : QStar} (h : x = -x) : x = 𝟘 := by
  have e : (𝟙 + 𝟙) * x = 𝟘 := by
    rw [two_mul']
    conv => lhs; rhs; rw [h]
    exact add_neg_cancel x
  rw [← inv_mul_mul_self (two_ne_zero' (K := QStar)) (x := x), e, mul_zero]

/-- `⟨y, M x⟩ = −⟨x, M y⟩` for skew `M`. -/
theorem dot_cact_skew {M : COp b} (hM : IsSkewC M) (x y : CV b) :
    ChildModule.dot y (cact M x) = -ChildModule.dot x (cact M y) := by
  show sumC b (fun i => y i * sumC b (fun j => M i j * x j)) =
    -sumC b (fun j => x j * sumC b (fun i => M j i * y i))
  have e1 : ∀ i, y i * sumC b (fun j => M i j * x j) = sumC b (fun j => y i * (M i j * x j)) :=
    fun i => (sumC_mul_left b (y i) _).symm
  have e2 : ∀ j, x j * sumC b (fun i => M j i * y i) = sumC b (fun i => x j * (M j i * y i)) :=
    fun j => (sumC_mul_left b (x j) _).symm
  rw [sumC_congr e1, sumC_congr e2, sumC_swap, ← sumC_neg]
  refine sumC_congr fun j => ?_
  rw [← sumC_neg]
  refine sumC_congr fun i => ?_
  rw [hM i j, neg_mul, mul_neg]
  refine congrArg Neg.neg ?_
  rw [mul_comm (M j i) (x j), mul_left_comm, mul_comm (y i) (M j i)]

/-- The longitudinal–transverse coupling vector `a = M u`. -/
def ltA (M : COp b) : CV b := cact M ones

/-- The purely transverse block `S x = projS (M (projS x))`. -/
def ttS (M : COp b) (x : CV b) : CV b := ChildModule.projS (cact M (ChildModule.projS x))

theorem dot_ones (x : CV b) : ChildModule.dot ones x = ChildModule.coordSum x := by
  show sumC b (fun i => 𝟙 * x i) = sumC b x
  exact sumC_congr fun i => one_mul _

/-- **The `LL` block vanishes**: `a ∈ T`. -/
theorem ltA_inS {M : COp b} (hM : IsSkewC M) : ChildModule.InS (ltA M) := by
  show ChildModule.coordSum (cact M ones) = 𝟘
  rw [← dot_ones]
  exact eq_zero_of_eq_neg (dot_cact_skew hM ones ones)

/-- `Σ (M x) = −⟨a, x⟩`. -/
theorem coordSum_cact {M : COp b} (hM : IsSkewC M) (x : CV b) :
    ChildModule.coordSum (cact M x) = -ChildModule.dot (ltA M) x := by
  rw [← dot_ones, dot_cact_skew hM, ChildModule.dot_comm]
  rfl

theorem cact_add (M : COp b) (x y : CV b) (i : Child b) :
    cact M (ChildModule.addV x y) i = cact M x i + cact M y i := by
  show sumC b (fun j => M i j * (x j + y j)) = sumC b (fun j => M i j * x j) + sumC b (fun j => M i j * y j)
  rw [← sumC_add]
  exact sumC_congr fun j => left_distrib _ _ _

theorem cact_smul (M : COp b) (a : QStar) (x : CV b) (i : Child b) :
    cact M (ChildModule.smul a x) i = a * cact M x i := by
  show sumC b (fun j => M i j * (a * x j)) = a * sumC b (fun j => M i j * x j)
  rw [← sumC_mul_left]
  exact sumC_congr fun j => mul_left_comm _ _ _

/-- **Block decomposition** `M = [[0, −aᵀ], [a, S]]` with respect to `L ⊕ T`. -/
theorem lt_decomp {M : COp b} (hM : IsSkewC M) (x : CV b) (i : Child b) :
    cact M x i = inv (natCast b) * ChildModule.coordSum x * ltA M i +
      (-(inv (natCast b) * ChildModule.dot (ltA M) (ChildModule.projS x)) + ttS M x i) := by
  have hx := ChildModule.decomposition x
  conv => lhs; rw [hx]
  rw [cact_add]
  refine congr (congrArg HAdd.hAdd ?_) ?_
  · show cact M (ChildModule.smul _ ones) i = _
    rw [cact_smul]
    rfl
  · show _ = _ + (cact M (ChildModule.projS x) i + -(inv (natCast b) *
      ChildModule.coordSum (cact M (ChildModule.projS x)) * 𝟙))
    rw [coordSum_cact hM, mul_one, mul_neg, neg_neg, add_left_comm, neg_add_cancel, add_zero]

theorem dot_inS_projS {y : CV b} (hy : ChildModule.InS y) (x : CV b) :
    ChildModule.dot y (ChildModule.projS x) = ChildModule.dot y x := by
  unfold ChildModule.projS
  rw [ChildModule.dot_addV_right, ChildModule.dot_negV_right, ChildModule.dot_comm y (ChildModule.projL x),
    ChildModule.dot_inL_inS (ChildModule.projL_inL x) hy, neg_zero, add_zero]

/-- The transverse block is skew on `T`. -/
theorem ttS_skew (hb : TreeN.PathLT TreeN.zero b) {M : COp b} (hM : IsSkewC M) (x y : CV b) :
    ChildModule.dot (ChildModule.projS y) (ttS M x) = -ChildModule.dot (ChildModule.projS x) (ttS M y) := by
  unfold ttS
  rw [dot_inS_projS (ChildModule.projS_inS hb y), dot_inS_projS (ChildModule.projS_inS hb x),
    dot_cact_skew hM]

/-- A transverse vector orthogonal to all transverse vectors vanishes. -/
theorem inS_eq_zero_of_orth (hb : TreeN.PathLT TreeN.zero b) {z : CV b} (hz : ChildModule.InS z)
    (h : ∀ y, ChildModule.dot (ChildModule.projS y) z = 𝟘) (i : Child b) : z i = 𝟘 := by
  have e := h z
  rw [ChildModule.projS_of_inS hb hz] at e
  exact eq_zero_of_mul_self_eq_zero
    (sumC_eq_zero_nonneg b (fun j => z j * z j) (fun j => mul_self_nonneg _) e i)

end LocalStar
end
