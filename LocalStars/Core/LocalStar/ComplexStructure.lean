module

public import LocalStar.ChildPerm
public import LocalStar.SkewSectors
public import LocalStar.Transitions

@[expose] public section

/-!
# Complex structures associated with the response geometry (Task 10, §§14–15, Map F)

A complex structure on a carrier `W ⊆ CV b` (or on `LV b`) is a linear operator `J` with
`J² = −I` on `W`; skew-symmetry alone is not enough.

**Construction from a wedge.**  For `M = p ∧ q` on the child carrier, with
`D = ⟨p,p⟩⟨q,q⟩ − ⟨p,q⟩²`, the plane `W = span{p, q}` is invariant (`cwedge_range_plane`) and
`M² = −D · I` on `W` (`cwedge_sq_plane`).  If `D = s²` with `s ≠ 0` in `QStar`, then
`J = s⁻¹ M` satisfies `J² = −I` on `W` (`cwedge_normalized`); conversely a scalar multiple
`λ M` squares to `−I` on `W` only if `D` is a nonzero square (`cwedge_normalization_needs_square`).
No square root is introduced.

**Response instances.**  For distinct children `i ≠ j` (any `b`), the compressed mandatory
transition commutator `M = comp [R_{i,j}, R_i]` has `D = 1`, so `M² = −I` on the coordinate plane
`span{e_i, e_j}` (`mandatory_complex_plane`), and `M` is metric compatible there
(`skew_sq_neg_isometry`).  For `b = 2` this plane is the whole center-relative child carrier
(`mandatory_complex_b2`).

**Obstructions.**
* A skew operator with zero row sums on `LV b` is never a complex structure on `LV b`
  (`no_complex_rowZero`): constants are in its kernel.  This covers all response commutators.
* A compressed `P/P` commutator is never a complex structure on the child carrier
  (`no_complex_PP`): its longitudinal column vanishes.
* **Parity obstruction in dimension one**: the center-eliminated relative carrier of the
  `b = 2` star (the transverse line `T₂`) carries no `J` with `J² = −I` (`no_complex_T2`).
* **Canonicality obstruction**: no complex structure on the child carrier `CV b` (`b ≥ 1`)
  commutes with all transpositions of children (`no_canonical_complex`).
* **Preservation obstruction under center elimination**: no complex structure on `CV b`
  descends through the transverse reduction `projS` (kernel `L = span(u)`), i.e. there is no `J'`
  with `projS ∘ J = J' ∘ projS` (`no_descent_projS`).

The general odd-dimensional obstruction (e.g. the three-dimensional transverse carrier at
`b = 4`) needs a determinant or dimension theory that is not available in the existing
interfaces; it is recorded as NOT FORMALIZED, not claimed.
-/

open CSR CRing TField TOField FinSum
open ChildModule (dot projS InS coordSum)

namespace LocalStar

variable {b : TreeN}

/-! ## Scalar identities -/

theorem cancel_mid (x y z : QStar) : x + y + -(z + y) = x + -z := by
  rw [neg_add, add_assoc, add_left_comm y (-z) (-y), add_neg_cancel, add_zero]

theorem cancel_front (x y z : QStar) : y + x + -(y + z) = x + -z := by
  rw [add_comm y x, add_comm y z, cancel_mid]

theorem sq_e1 (a c d α β : QStar) :
    c * (α * c + β * d) + -(d * (α * a + β * c)) = -(a * d + -(c * c)) * α := by
  have h1 : c * (β * d) = d * (β * c) := by
    rw [mul_left_comm c β d, mul_left_comm d β c, mul_comm c d]
  rw [left_distrib, left_distrib, h1, cancel_mid, neg_mul, right_distrib, neg_mul,
    neg_sub_eq]
  refine congr (congrArg HAdd.hAdd ?_) ?_
  · rw [mul_comm α c, ← mul_assoc]
  · refine congrArg Neg.neg ?_
    rw [mul_comm α a, ← mul_assoc, mul_comm d a]

theorem sq_e2 (a c d α β : QStar) :
    a * (α * c + β * d) + -(c * (α * a + β * c)) = (a * d + -(c * c)) * β := by
  have h2 : a * (α * c) = c * (α * a) := by
    rw [mul_left_comm a α c, mul_left_comm c α a, mul_comm a c]
  rw [left_distrib, left_distrib, h2, cancel_front, right_distrib, neg_mul]
  refine congr (congrArg HAdd.hAdd ?_) ?_
  · rw [mul_comm β d, ← mul_assoc]
  · refine congrArg Neg.neg ?_
    rw [mul_comm β c, ← mul_assoc]

theorem not_sq_eq_neg_one (x : QStar) : x * x ≠ -𝟙 := by
  intro h
  have h0 := mul_self_nonneg x
  rw [h] at h0
  have h1 := add_le_add_left 𝟙 h0
  rw [add_zero, add_neg_cancel] at h1
  exact one_ne_zero' (TOField.le_antisymm h1 zero_le_one)

/-! ## Wedges on the child carrier: invariant plane and square -/

theorem dot_lin2 (y x z : CV b) (α β : QStar) :
    dot y (fun j => α * x j + β * z j) = α * dot y x + β * dot y z := by
  show sumC b (fun j => y j * (α * x j + β * z j)) = α * sumC b (fun j => y j * x j) + β * sumC b (fun j => y j * z j)
  rw [← sumC_mul_left, ← sumC_mul_left, ← sumC_add]
  exact sumC_congr fun j => by rw [left_distrib, mul_left_comm (y j), mul_left_comm (y j) β]

/-- The Gram determinant `D = ⟨p,p⟩⟨q,q⟩ − ⟨p,q⟩²`. -/
def gramDet (p q : CV b) : QStar := dot p p * dot q q + -(dot p q * dot p q)

/-- The range of `p ∧ q` lies in the plane `span{p, q}`. -/
theorem cwedge_range_plane (p q x : CV b) (i : Child b) :
    cact (cwedge p q) x i = dot q x * p i + -dot p x * q i := by
  rw [cact_cwedge, neg_mul, mul_comm (p i), mul_comm (q i)]

/-- **`M² = −D · I` on `span{p, q}`.** -/
theorem cwedge_sq_plane (p q : CV b) (α β : QStar) (i : Child b) :
    cact (cwedge p q) (cact (cwedge p q) (fun j => α * p j + β * q j)) i =
      -gramDet p q * (α * p i + β * q i) := by
  rw [cact_cwedge p q _ i, dot_cact_cwedge q p q, dot_cact_cwedge p p q, dot_lin2, dot_lin2,
    ChildModule.dot_comm q p]
  unfold gramDet
  rw [sq_e1, sq_e2, left_distrib]
  refine congr (congrArg HAdd.hAdd ?_) ?_
  · rw [neg_mul, neg_mul, mul_neg, mul_comm (p i), mul_assoc]
  · rw [neg_mul, mul_comm (q i), mul_assoc]

theorem cact_smul_op (k : QStar) (M : COp b) (x : CV b) (i : Child b) :
    cact (fun l m => k * M l m) x i = k * cact M x i := by
  show sumC b (fun j => k * M i j * x j) = k * sumC b (fun j => M i j * x j)
  rw [← sumC_mul_left]
  exact sumC_congr fun j => mul_assoc _ _ _

theorem cact_congr_vec (M : COp b) {x y : CV b} (h : ∀ j, x j = y j) (i : Child b) :
    cact M x i = cact M y i := sumC_congr fun j => by rw [h j]

theorem cact_smul_op_sq (M : COp b) (k : QStar) (y : CV b) (i : Child b) :
    cact (fun l m => k * M l m) (cact (fun l m => k * M l m) y) i = k * k * cact M (cact M y) i := by
  rw [cact_smul_op, cact_congr_vec M (fun j => cact_smul_op k M y j), mul_assoc]
  exact congrArg (k * ·) (cact_smul M k (cact M y) i)

/-- **Normalization**: if `D = s²`, `s ≠ 0`, then `J = s⁻¹ (p ∧ q)` satisfies `J² = −I` on
`span{p, q}`. -/
theorem cwedge_normalized (p q : CV b) {s : QStar} (hs : s ≠ 𝟘) (hD : gramDet p q = s * s)
    (α β : QStar) (i : Child b) :
    cact (fun l m => inv s * cwedge p q l m) (cact (fun l m => inv s * cwedge p q l m)
      (fun j => α * p j + β * q j)) i = -(α * p i + β * q i) := by
  rw [cact_smul_op_sq, cwedge_sq_plane, hD, neg_mul, mul_neg]
  refine congrArg Neg.neg ?_
  rw [mul_assoc (inv s) (inv s), mul_assoc s s, inv_mul_mul_self hs, inv_mul_mul_self hs]

/-- A scalar normalization of `p ∧ q` exists on its plane only if `D` is a nonzero square. -/
theorem cwedge_normalization_needs_square (p q : CV b) {i0 : Child b} (hp : p i0 ≠ 𝟘) {k : QStar}
    (h : ∀ α β i, cact (fun l m => k * cwedge p q l m) (cact (fun l m => k * cwedge p q l m)
      (fun j => α * p j + β * q j)) i = -(α * p i + β * q i)) :
    ∃ s, s ≠ 𝟘 ∧ gramDet p q = s * s := by
  have e := h 𝟙 𝟘 i0
  rw [cact_smul_op_sq, cwedge_sq_plane] at e
  have e1 : k * k * (gramDet p q * p i0) = p i0 := by
    have hx : 𝟙 * p i0 + 𝟘 * q i0 = p i0 := by rw [one_mul, zero_mul, add_zero]
    rw [hx, neg_mul, mul_neg] at e
    rw [← neg_neg (k * k * (gramDet p q * p i0)), e, neg_neg]
  rw [← mul_assoc (k * k)] at e1
  have e5 : k * k * gramDet p q = 𝟙 := by
    calc k * k * gramDet p q = k * k * gramDet p q * (p i0 * inv (p i0)) := by
          rw [mul_inv_self hp, mul_one]
      _ = k * k * gramDet p q * p i0 * inv (p i0) := by rw [mul_assoc (k * k * gramDet p q)]
      _ = p i0 * inv (p i0) := by rw [e1]
      _ = 𝟙 := mul_inv_self hp
  have hk : k ≠ 𝟘 := fun hk0 => by
    rw [hk0, zero_mul, zero_mul] at e5
    exact one_ne_zero' e5.symm
  refine ⟨inv k, inv_ne_zero hk, ?_⟩
  have e6 : inv k * inv k * (k * k * gramDet p q) = gramDet p q := by
    rw [mul_assoc (inv k) (inv k), mul_assoc k k, inv_mul_mul_self hk, inv_mul_mul_self hk]
  rw [e5, mul_one] at e6
  exact e6.symm

/-- A skew operator squaring to `−I` on a vector pair is an isometry there. -/
theorem skew_sq_neg_isometry {M : COp b} (hM : IsSkewC M) {x y : CV b}
    (hy : ∀ i, cact M (cact M y) i = -y i) : dot (cact M x) (cact M y) = dot x y := by
  rw [ChildModule.dot_comm, dot_cact_skew hM, show cact M (cact M y) = ChildModule.negV y from
    funext hy, ChildModule.dot_negV_right, neg_neg]

/-! ## The mandatory transition commutator as a complex structure on a coordinate plane -/

theorem ind_pairSel {i j : Child b} (hij : i ≠ j) (l : Child b) :
    ind (K := QStar) (pairSel i j l) = delta i 𝟙 l + delta j 𝟙 l := by
  show ind (single i l || single j l) = _
  cases Child.decEq l i with
  | isTrue e =>
    rw [e, single_self, delta_self, delta_ne _ hij]
    exact (add_zero _).symm
  | isFalse n =>
    rw [single_ne n, delta_ne _ n, zero_add]
    exact ind_single j l

theorem dot_ind_single (i : Child b) (y : CV b) : dot (ind1 (single i)) y = y i := by
  show sumC b (fun l => ind (single i l) * y l) = y i
  rw [sumC_congr (fun l => by rw [ind_single]), sumC_delta_mul]

theorem dot_ind_pairSel {i j : Child b} (hij : i ≠ j) (y : CV b) :
    dot (ind1 (pairSel i j)) y = y i + y j := by
  show sumC b (fun l => ind (pairSel i j l) * y l) = y i + y j
  rw [sumC_congr (fun l => by rw [ind_pairSel hij, right_distrib]), sumC_add, sumC_delta_mul,
    sumC_delta_mul]

theorem gramDet_mandatory {i j : Child b} (hij : i ≠ j) :
    gramDet (ind1 (pairSel i j)) (ind1 (single i)) = 𝟙 := by
  unfold gramDet
  rw [dot_ind_pairSel hij, dot_ind_pairSel hij, dot_ind_single]
  show (ind (pairSel i j i) + ind (pairSel i j j)) * ind (single i i) +
    -((ind (single i i) + ind (single i j)) * (ind (single i i) + ind (single i j))) = 𝟙
  have h1 : pairSel i j i = true := single_sub_pairSel i j i (single_self i)
  have h2 : pairSel i j j = true := by
    show (single i j || single j j) = true
    rw [single_self]
    cases single i j <;> rfl
  rw [h1, h2, single_self, single_ne (fun e => hij e.symm)]
  show (𝟙 + 𝟙) * 𝟙 + -((𝟙 + 𝟘) * (𝟙 + 𝟘)) = (𝟙 : QStar)
  rw [mul_one, add_zero, mul_one, add_assoc, add_neg_cancel, add_zero]

theorem coord_plane {i j : Child b} (hij : i ≠ j) (x : CV b)
    (hx : ∀ l, l ≠ i → l ≠ j → x l = 𝟘) (l : Child b) :
    x l = x j * ind1 (pairSel i j) l + (x i + -x j) * ind1 (single i) l := by
  show x l = x j * ind (pairSel i j l) + (x i + -x j) * ind (single i l)
  rw [ind_pairSel hij, ind_single]
  cases Child.decEq l i with
  | isTrue e =>
    rw [e, delta_self, delta_ne _ hij, add_zero, mul_one, mul_one, add_left_comm, add_neg_cancel, add_zero]
  | isFalse n =>
    rw [delta_ne _ n, zero_add, mul_zero, add_zero]
    cases Child.decEq l j with
    | isTrue e => rw [e, delta_self, mul_one]
    | isFalse n' => rw [delta_ne _ n', mul_zero, hx l n n']

/-- **The mandatory transition commutator is a complex structure on the coordinate plane**:
for `i ≠ j` (any `b`), `M = comp [R_{i,j}, R_i]` satisfies `M² x = −x` for every `x` supported on
`{i, j}`. -/
theorem mandatory_complex_plane {i j : Child b} (hij : i ≠ j) (x : CV b)
    (hx : ∀ l, l ≠ i → l ≠ j → x l = 𝟘) (l : Child b) :
    cact (comp (comm (respR (pairSel i j)) (respR (single i))))
      (cact (comp (comm (respR (pairSel i j)) (respR (single i)))) x) l = -x l := by
  rw [comp_RR_eq]
  have hx' : ∀ m, x m = (fun m => x j * ind1 (pairSel i j) m + (x i + -x j) * ind1 (single i) m) m :=
    coord_plane hij x hx
  rw [show x = fun m => x j * ind1 (pairSel i j) m + (x i + -x j) * ind1 (single i) m from funext hx',
    cwedge_sq_plane, gramDet_mandatory hij, neg_mul, one_mul]

/-- **`b = 2`**: the mandatory commutator is a complex structure on the whole two-dimensional
center-relative child carrier. -/
theorem mandatory_complex_b2 {i j : Child TreeN.two} (hij : i ≠ j) (x : CV TreeN.two)
    (l : Child TreeN.two) :
    cact (comp (comm (respR (pairSel i j)) (respR (single i))))
      (cact (comp (comm (respR (pairSel i j)) (respR (single i)))) x) l = -x l := by
  apply mandatory_complex_plane hij x _ l
  intro m hmi hmj
  exfalso
  cases Child.two_cases m with
  | inl hm =>
    cases Child.two_cases i with
    | inl hi => exact hmi (hm.trans hi.symm)
    | inr hi =>
      cases Child.two_cases j with
      | inl hj => exact hmj (hm.trans hj.symm)
      | inr hj => exact hij (hi.trans hj.symm)
  | inr hm =>
    cases Child.two_cases i with
    | inr hi => exact hmi (hm.trans hi.symm)
    | inl hi =>
      cases Child.two_cases j with
      | inr hj => exact hmj (hm.trans hj.symm)
      | inl hj => exact hij (hi.trans hj.symm)

/-! ## Obstructions -/

/-- **No response commutator is a complex structure on the full star carrier**: a skew operator
with zero row sums annihilates constants. -/
theorem no_complex_rowZero {C : Op b} (hr : RowZero C) :
    ¬ ∀ f x, act C (act C f) x = -f x := by
  intro h
  have e := h (fun _ => 𝟙) LV.center
  have hz : act C (fun _ => (𝟙 : QStar)) = fun _ => 𝟘 := funext fun x => by
    show sumV b (fun w => C x w * 𝟙) = 𝟘
    rw [sumV_congr (fun w => mul_one _)]
    exact hr x
  rw [hz] at e
  have e2 : act C (fun _ => (𝟘 : QStar)) LV.center = 𝟘 := sumV_eq_zero fun _ => mul_zero _
  rw [e2] at e
  exact one_ne_zero' (by rw [← neg_neg (𝟙 : QStar), ← e, neg_zero])

/-- **No compressed `P/P` commutator is a complex structure on the child carrier** (`b ≥ 1`). -/
theorem no_complex_PP (A B : Child b → Bool) (i0 : Child b) :
    ¬ ∀ x i, cact (comp (comm (respP B) (respP A))) (cact (comp (comm (respP B) (respP A))) x) i = -x i := by
  intro h
  have e := h ones i0
  have hz : cact (comp (comm (respP B) (respP A))) ones = fun _ => 𝟘 := funext (ltA_PP_zero A B)
  rw [hz, show cact (comp (comm (respP B) (respP A))) (fun _ => (𝟘 : QStar)) i0 = 𝟘 from
    sumC_eq_zero fun _ => mul_zero _] at e
  exact one_ne_zero' (by rw [← neg_neg (𝟙 : QStar)]; exact (congrArg (fun z => -z) e).symm.trans neg_zero)

/-- **Parity obstruction on the one-dimensional transverse carrier `T₂`** (center-eliminated
relative carrier of the `b = 2` star): no operator preserving `T₂` squares to `−I` on it. -/
theorem no_complex_T2 (J : COp TreeN.two) (hJ : ∀ x, InS x → InS (cact J x)) :
    ¬ ∀ x, InS x → ∀ l, cact J (cact J x) l = -x l := by
  intro h
  let a : Child TreeN.two := Child.first (TreeN.zero_lt_succ TreeN.one)
  let c : Child TreeN.two := Child.second (TreeN.lt_succ_self TreeN.one)
  have hac : a ≠ c := Child.first_ne_second _ _
  have hsum : ∀ y : CV TreeN.two, sumC TreeN.two y = y a + y c := fun y => by
    show sumC TreeN.one (fun i => y (Child.incl _ i)) + y (Child.last _ _) = _
    show (𝟘 + y (Child.incl _ (Child.last _ _))) + y (Child.last _ _) = _
    rw [zero_add]
    rfl
  have hline : ∀ y : CV TreeN.two, InS y → ∀ l, y l = y a * ediffC a c l := fun y hy l => by
    have hyc : y c = -y a := by
      have e : y a + y c = 𝟘 := (hsum y).symm.trans hy
      exact add_eq_zero_iff_eq_neg (by rw [add_comm]; exact e)
    show y l = y a * (delta a 𝟙 l + -delta c 𝟙 l)
    cases Child.two_cases l with
    | inl hl =>
      rw [hl, delta_self, delta_ne _ hac, neg_zero, add_zero, mul_one]
    | inr hl =>
      rw [hl, delta_self, delta_ne _ (fun e => hac e.symm), zero_add, mul_neg, mul_one]
      exact hyc
  have ht := ediffC_inS a c
  have hJt := hJ _ ht
  have e1 : ∀ l, cact J (ediffC a c) l = cact J (ediffC a c) a * ediffC a c l := hline _ hJt
  have e2 : cact J (cact J (ediffC a c)) a = cact J (ediffC a c) a * cact J (ediffC a c) a := by
    rw [cact_congr_vec J e1]
    exact cact_smul J _ (ediffC a c) a
  have e3 := h _ ht a
  rw [e2] at e3
  have hta : ediffC a c a = 𝟙 := by
    show delta a 𝟙 a + -delta c 𝟙 a = 𝟙
    rw [delta_self, delta_ne _ hac, neg_zero, add_zero]
  rw [hta] at e3
  exact not_sq_eq_neg_one _ e3

/-- **Canonicality obstruction**: no complex structure on the child carrier `CV b` (`b ≥ 1`)
commutes with all transpositions of children. -/
theorem no_canonical_complex (M : COp b) (i0 : Child b)
    (heq : ∀ i j l m, M (swapC i j l) (swapC i j m) = M l m) :
    ¬ ∀ x l, cact M (cact M x) l = -x l := by
  intro h
  have hinv : ∀ i j l, cact M ones (swapC i j l) = cact M ones l := fun i j l => by
    show sumC b (fun m => M (swapC i j l) m * 𝟙) = sumC b (fun m => M l m * 𝟙)
    rw [← sumC_perm (swapC i j) (swapC i j) (swapC_invol i j) (swapC_invol i j)
      (fun m => M (swapC i j l) m * 𝟙)]
    exact sumC_congr fun m => by rw [heq]
  have hconst : ∀ l, cact M ones l = cact M ones i0 := fun l => by
    rw [← hinv i0 l i0, swapC_left]
  have e := h ones i0
  have e2 : cact M (cact M ones) i0 = cact M ones i0 * cact M ones i0 := by
    rw [cact_congr_vec M (fun l => (hconst l).trans (mul_one _).symm)]
    show sumC b (fun m => M i0 m * (cact M ones i0 * 𝟙)) = _
    rw [sumC_congr (fun m => mul_left_comm _ _ _), sumC_mul_left]
    rfl
  rw [e2] at e
  exact not_sq_eq_neg_one _ e

/-- **Preservation obstruction under center elimination**: no complex structure on the
center-relative child carrier descends through the transverse reduction `projS`. -/
theorem no_descent_projS (hb : TreeN.PathLT TreeN.zero b) (M J' : COp b) (i0 : Child b)
    (hM : ∀ x l, cact M (cact M x) l = -x l)
    (hdesc : ∀ x l, projS (cact M x) l = cact J' (projS x) l) : False := by
  have hu : projS (ones (b := b)) = fun _ => 𝟘 :=
    ChildModule.projS_of_inL hb (ChildModule.inL_u)
  have hz : ∀ l, projS (cact M ones) l = 𝟘 := fun l => by
    rw [hdesc, hu]
    exact sumC_eq_zero fun _ => mul_zero _
  have hdec : ∀ l, cact M ones l = ChildModule.projL (cact M ones) l := fun l => by
    have e := congrFun (ChildModule.decomposition (cact M ones)) l
    show cact M ones l = ChildModule.projL (cact M ones) l
    rw [e]
    show ChildModule.projL (cact M ones) l + projS (cact M ones) l = _
    rw [hz l, add_zero]
  obtain ⟨K, hK⟩ : ∃ K, ∀ l, cact M ones l = K * 𝟙 := ⟨_, fun l => hdec l⟩
  have e := hM ones i0
  have e2 : cact M (cact M ones) i0 = K * K := by
    rw [cact_congr_vec M hK]
    rw [show cact M (fun l => K * 𝟙) i0 = K * cact M ones i0 from cact_smul M K ones i0, hK i0, mul_one]
  rw [e2] at e
  exact not_sq_eq_neg_one K e

end LocalStar
end
