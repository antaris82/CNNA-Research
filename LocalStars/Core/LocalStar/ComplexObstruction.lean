module

public import LocalStar.SkewSectors
public import LocalStar.SpectralClassification

@[expose] public section

/-!
# Part III — the universal three-dimensional complex-structure obstruction (`b = 4`)

**Carrier.**  `T₄ = {x : Child four → QStar | Σ x = 0}` (`InS`, the Foundation's sum-zero child
module) — the center-eliminated relative carrier of the four retained children.  It is *exactly*
the carrier intended by the existing definitions (`T4_carrier`): a potential `f` on the labelled
star `LV four` lies in the transverse carrier `T_A` of the full selection `A = all` iff
`f_r = 0` and its child part lies in `T₄`, and `T_A` is precisely the eigenvalue-`1` eigenspace of
`P_A` (`respP_eig_one_iff`).  It has dimension `3`: the vectors `p_a = e_a − e_{q₄}`, `a = q₁,q₂,q₃`,
lie in `T₄`, span it (`t4_expand`) and are independent (`t4_coord`).

**Theorem** (`no_complex_T4`).  *No* map `J : T₄ → T₄` that is `QStar`-linear on `T₄` satisfies
`J² = −I` on `T₄`.  The hypothesis is only linearity on the carrier (`IsLinS`); `J` is arbitrary
outside `T₄`, so this covers every linear endomorphism of `T₄` (not only response commutators).

**Proof (no determinant library).**  Put `k(x, y) = ⟨x, J y⟩ − ⟨J x, y⟩`, an alternating bilinear
form on `T₄` (`⟨·,·⟩` = the coordinate dot product).
1. If `k(x, J x) = 0` for some `x ∈ T₄`, then `−⟨x,x⟩ = ⟨x, J²x⟩ = ⟨Jx, Jx⟩`, so `x = 0`
   (`kf_self_J_zero`) — this uses only the order of `QStar`.
2. In dimension three an alternating form has an explicit radical vector
   `ω = k₂₃ p₁ + k₃₁ p₂ + k₁₂ p₃` (`kf_omega_zero`); by 1, `ω = 0`, so `k₁₂ = k₂₃ = k₃₁ = 0`.
3. Then `k(p₁, ·) ≡ 0`, in particular `k(p₁, J p₁) = 0`, so `p₁ = 0` by 1 — a contradiction.

This is the odd-dimensional obstruction `(det J)² = det(−I₃) = −1` made explicit without
determinants.

**Distinctions kept** (see also `ComplexStructure`):
* *general nonexistence* on the whole three-dimensional relative carrier — `no_complex_T4`,
  `no_complex_T4_matrix` (this module);
* *nonexistence inside an operator family* — `no_complex_PP` (`P/P` commutators on the full child
  carrier), `no_complex_rowZero`;
* *failure of descent* — `no_descent_projS`;
* *existence on invariant planes* — `mandatory_complex_plane`, `cwedge_normalized`; and, for the
  even-dimensional relative carrier `T₃` (`b = 3`), an explicit complex structure
  `jT3` (`complex_T3`).
-/

open CSR CRing TField TOField FinSum
open ChildModule (dot InS coordSum)

namespace LocalStar

/-! ## The four children and the carrier `T₄` -/

def q4 : Child four := Child.last _ three
def q3 : Child four := Child.incl _ (Child.last _ TreeN.two)
def q2 : Child four := Child.incl _ (Child.incl _ (Child.last _ TreeN.one))
def q1 : Child four := Child.incl _ (Child.incl _ (Child.incl _ (Child.last _ TreeN.zero)))

theorem four_cases (i : Child four) : i = q1 ∨ i = q2 ∨ i = q3 ∨ i = q4 :=
  match Child.decomp (b := three) UnitChild.only i with
  | .new e => Or.inr (Or.inr (Or.inr e))
  | .old y e =>
    match Child.decomp (b := TreeN.two) UnitChild.only y with
    | .new e2 => Or.inr (Or.inr (Or.inl (by rw [e, e2]; rfl)))
    | .old y2 e2 =>
      match Child.decomp (b := TreeN.one) UnitChild.only y2 with
      | .new e3 => Or.inr (Or.inl (by rw [e, e2, e3]; rfl))
      | .old y3 e3 =>
        match Child.decomp (b := TreeN.zero) UnitChild.only y3 with
        | .new e4 => Or.inl (by rw [e, e2, e3, e4]; rfl)
        | .old y4 _ => (Child.zero_empty y4).elim

theorem sum4 (x : CV four) : sumC four x = 𝟘 + x q1 + x q2 + x q3 + x q4 := rfl

theorem dot4 (x y : CV four) :
    dot x y = 𝟘 + x q1 * y q1 + x q2 * y q2 + x q3 * y q3 + x q4 * y q4 := rfl

/-- The relative basis vectors `p_a = e_a − e_{q₄}`. -/
def p4 (a : Child four) : CV four := ediffC a q4

theorem p4_inS (a : Child four) : InS (p4 a) := ediffC_inS a q4

theorem delta4 {a l : Child four} (h : a ≠ l) : delta (K := QStar) a 𝟙 l = 𝟘 :=
  delta_ne _ (fun e => h e.symm)

theorem p4_at (a l : Child four) : p4 a l = delta a 𝟙 l + -delta q4 𝟙 l := rfl

theorem p4_ne4 (a l : Child four) (hl : q4 ≠ l) : p4 a l = delta a 𝟙 l := by
  rw [p4_at, delta4 hl, neg_zero, add_zero]

theorem p4_at4 (a : Child four) (ha : a ≠ q4) : p4 a q4 = -𝟙 := by
  rw [p4_at, delta4 ha, delta_self, zero_add]

/-- **Spanning**: every `y ∈ T₄` is `y = y₁ p₁ + y₂ p₂ + y₃ p₃`. -/
theorem t4_expand {y : CV four} (hy : InS y) (l : Child four) :
    y l = y q1 * p4 q1 l + y q2 * p4 q2 l + y q3 * p4 q3 l := by
  have hs : 𝟘 + y q1 + y q2 + y q3 + y q4 = 𝟘 := hy
  rw [zero_add] at hs
  have h4 : y q4 = -(y q1 + y q2 + y q3) := by
    rw [add_comm] at hs
    exact add_eq_zero_iff_eq_neg hs
  rcases four_cases l with h | h | h | h <;> rw [h]
  · rw [p4_ne4 q1 q1 (by decide), p4_ne4 q2 q1 (by decide), p4_ne4 q3 q1 (by decide), delta_self,
      delta4 (by decide : q2 ≠ q1), delta4 (by decide : q3 ≠ q1), mul_one, mul_zero, mul_zero,
      add_zero, add_zero]
  · rw [p4_ne4 q1 q2 (by decide), p4_ne4 q2 q2 (by decide), p4_ne4 q3 q2 (by decide), delta_self,
      delta4 (by decide : q1 ≠ q2), delta4 (by decide : q3 ≠ q2), mul_one, mul_zero, mul_zero,
      zero_add, add_zero]
  · rw [p4_ne4 q1 q3 (by decide), p4_ne4 q2 q3 (by decide), p4_ne4 q3 q3 (by decide), delta_self,
      delta4 (by decide : q1 ≠ q3), delta4 (by decide : q2 ≠ q3), mul_one, mul_zero, mul_zero,
      zero_add, zero_add]
  · rw [p4_at4 q1 (by decide), p4_at4 q2 (by decide), p4_at4 q3 (by decide), mul_neg, mul_neg,
      mul_neg, mul_one, mul_one, mul_one, h4, neg_add, neg_add]

/-- **Independence** (coordinates): `(a p₁ + b p₂ + c p₃)(q₁, q₂, q₃) = (a, b, c)`. -/
theorem t4_coord (a c d : QStar) :
    a * p4 q1 q1 + c * p4 q2 q1 + d * p4 q3 q1 = a ∧
    a * p4 q1 q2 + c * p4 q2 q2 + d * p4 q3 q2 = c ∧
    a * p4 q1 q3 + c * p4 q2 q3 + d * p4 q3 q3 = d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [p4_ne4 q1 q1 (by decide), p4_ne4 q2 q1 (by decide), p4_ne4 q3 q1 (by decide), delta_self,
      delta4 (by decide : q2 ≠ q1), delta4 (by decide : q3 ≠ q1), mul_one, mul_zero, mul_zero,
      add_zero, add_zero]
  · rw [p4_ne4 q1 q2 (by decide), p4_ne4 q2 q2 (by decide), p4_ne4 q3 q2 (by decide), delta_self,
      delta4 (by decide : q1 ≠ q2), delta4 (by decide : q3 ≠ q2), mul_one, mul_zero, mul_zero,
      zero_add, add_zero]
  · rw [p4_ne4 q1 q3 (by decide), p4_ne4 q2 q3 (by decide), p4_ne4 q3 q3 (by decide), delta_self,
      delta4 (by decide : q1 ≠ q3), delta4 (by decide : q2 ≠ q3), mul_one, mul_zero, mul_zero,
      zero_add, zero_add]

/-- **The carrier is the intended one**: for the full selection `A = all` of the four children, a
potential `f` on `LV four` lies in the transverse carrier `T_A` (= eigenvalue-`1` eigenspace of
`P_A`) iff `f_r = 0` and its child part lies in `T₄`; and `dim T_A = 3`. -/
theorem T4_carrier (f : LV four → QStar) :
    (InT (fun _ => true) f ↔ f LV.center = 𝟘 ∧ InS (fun i => f (LV.leaf i))) ∧
    (IsEigen (respP (fun _ => true)) 𝟙 f ↔ InT (fun _ => true) f) ∧
    cnt four (removeSel (fun _ => true) q4) + TreeN.one = four := by
  refine ⟨⟨fun h => And.intro h.center h.total, fun h => InT.mk h.1 (fun _ e => nomatch e) h.2⟩,
    respP_eig_one_iff _ f, ?_⟩
  exact cnt_remove (fun _ => true) rfl

/-! ## Linear maps on `T₄` and the alternating form `k` -/

/-- `J` is `QStar`-linear on the carrier `T₄` and maps it into itself. -/
structure IsLinS (J : CV four → CV four) : Prop where
  maps : ∀ x, InS x → InS (J x)
  add : ∀ x y, InS x → InS y → ∀ i, J (fun l => x l + y l) i = J x i + J y i
  smul : ∀ (a : QStar) x, InS x → ∀ i, J (fun l => a * x l) i = a * J x i

/-- Linear combination of three vectors. -/
def comb3 (a c d : QStar) (u v w : CV four) : CV four := fun l => a * u l + c * v l + d * w l

theorem inS_comb3 (a c d : QStar) {u v w : CV four} (hu : InS u) (hv : InS v) (hw : InS w) :
    InS (comb3 a c d u v w) := by
  show sumC four (fun l => a * u l + c * v l + d * w l) = 𝟘
  rw [sumC_add, sumC_add, sumC_mul_left, sumC_mul_left, sumC_mul_left]
  have hu' : sumC four u = 𝟘 := hu
  have hv' : sumC four v = 𝟘 := hv
  have hw' : sumC four w = 𝟘 := hw
  rw [hu', hv', hw', mul_zero, mul_zero, mul_zero, add_zero, add_zero]

theorem IsLinS.comb3 {J : CV four → CV four} (hJ : IsLinS J) (a c d : QStar) {u v w : CV four}
    (hu : InS u) (hv : InS v) (hw : InS w) (i : Child four) :
    J (comb3 a c d u v w) i = comb3 a c d (J u) (J v) (J w) i := by
  have h1 : InS (fun l => a * u l) := ChildModule.inS_smul a hu
  have h2 : InS (fun l => c * v l) := ChildModule.inS_smul c hv
  have h3 : InS (fun l => d * w l) := ChildModule.inS_smul d hw
  have h12 : InS (fun l => a * u l + c * v l) := ChildModule.inS_addV h1 h2
  show J (fun l => (fun l => a * u l + c * v l) l + (fun l => d * w l) l) i = _
  rw [hJ.add _ _ h12 h3, hJ.add _ _ h1 h2, hJ.smul a u hu, hJ.smul c v hv, hJ.smul d w hw]
  rfl

theorem dot_comb3_right (x : CV four) (a c d : QStar) (u v w : CV four) :
    dot x (comb3 a c d u v w) = a * dot x u + c * dot x v + d * dot x w := by
  show sumC four (fun l => x l * (a * u l + c * v l + d * w l)) = _
  rw [sumC_congr (fun l => by rw [left_distrib, left_distrib, mul_left_comm (x l) a,
    mul_left_comm (x l) c, mul_left_comm (x l) d]), sumC_add, sumC_add, sumC_mul_left,
    sumC_mul_left, sumC_mul_left]
  rfl

theorem dot_comb3_left (y : CV four) (a c d : QStar) (u v w : CV four) :
    dot (comb3 a c d u v w) y = a * dot u y + c * dot v y + d * dot w y := by
  rw [ChildModule.dot_comm, dot_comb3_right, ChildModule.dot_comm y u, ChildModule.dot_comm y v,
    ChildModule.dot_comm y w]

theorem dot_congr_right (x : CV four) {y z : CV four} (h : ∀ i, y i = z i) : dot x y = dot x z :=
  sumC_congr fun i => by rw [h i]

theorem dot_congr_left (x : CV four) {y z : CV four} (h : ∀ i, y i = z i) : dot y x = dot z x :=
  sumC_congr fun i => by rw [h i]

/-- The alternating form `k(x, y) = ⟨x, J y⟩ − ⟨J x, y⟩`. -/
def kf (J : CV four → CV four) (x y : CV four) : QStar := dot x (J y) + -dot (J x) y

theorem kf_self (J : CV four → CV four) (x : CV four) : kf J x x = 𝟘 := by
  unfold kf
  rw [ChildModule.dot_comm, add_neg_cancel]

theorem kf_swap (J : CV four → CV four) (x y : CV four) : kf J y x = -kf J x y := by
  unfold kf
  rw [neg_sub_eq, ChildModule.dot_comm y, ChildModule.dot_comm (J y)]

theorem comb_sub (a c d X1 X2 X3 Y1 Y2 Y3 : QStar) :
    a * X1 + c * X2 + d * X3 + -(a * Y1 + c * Y2 + d * Y3) =
      a * (X1 + -Y1) + c * (X2 + -Y2) + d * (X3 + -Y3) := by
  rw [mul_sub, mul_sub, mul_sub, ← sub_add_sub_comm, ← sub_add_sub_comm]

/-- `k` is linear in its second argument on `T₄`, via the basis expansion. -/
theorem kf_expand_right {J : CV four → CV four} (hJ : IsLinS J) (x : CV four) {y : CV four}
    (hy : InS y) :
    kf J x y = y q1 * kf J x (p4 q1) + y q2 * kf J x (p4 q2) + y q3 * kf J x (p4 q3) := by
  have hc : ∀ l, y l = comb3 (y q1) (y q2) (y q3) (p4 q1) (p4 q2) (p4 q3) l := t4_expand hy
  have hyf : y = comb3 (y q1) (y q2) (y q3) (p4 q1) (p4 q2) (p4 q3) := funext hc
  have hJy : ∀ i, J y i = comb3 (y q1) (y q2) (y q3) (J (p4 q1)) (J (p4 q2)) (J (p4 q3)) i :=
    fun i => (congrArg (fun z => J z i) hyf).trans
      (hJ.comb3 _ _ _ (p4_inS q1) (p4_inS q2) (p4_inS q3) i)
  unfold kf
  rw [dot_congr_right x hJy, dot_congr_right (J x) hc, dot_comb3_right, dot_comb3_right, comb_sub]

/-- `k` is linear in its first argument on combinations of the basis. -/
theorem kf_comb_left {J : CV four → CV four} (hJ : IsLinS J) (a c d : QStar) (y : CV four) :
    kf J (comb3 a c d (p4 q1) (p4 q2) (p4 q3)) y =
      a * kf J (p4 q1) y + c * kf J (p4 q2) y + d * kf J (p4 q3) y := by
  unfold kf
  rw [dot_congr_left y (hJ.comb3 a c d (p4_inS q1) (p4_inS q2) (p4_inS q3)), dot_comb3_left,
    dot_comb3_left, comb_sub]

/-- **Step 1** (order argument): `k(x, J x) = 0` forces `x = 0` on `T₄`. -/
theorem kf_self_J_zero {J : CV four → CV four} (hsq : ∀ x, InS x → ∀ i, J (J x) i = -x i)
    {x : CV four} (hx : InS x) (h : kf J x (J x) = 𝟘) (i : Child four) : x i = 𝟘 := by
  unfold kf at h
  rw [dot_congr_right x (hsq x hx)] at h
  have e : dot x (fun i => -x i) = -dot x x := by
    show sumC four (fun i => x i * -x i) = -sumC four (fun i => x i * x i)
    rw [← sumC_neg]
    exact sumC_congr fun i => mul_neg _ _
  rw [e, ← neg_add] at h
  have h2 := neg_eq_zero' h
  have hn1 : 𝟘 ≤ dot x x := sumC_nonneg four _ (fun i => mul_self_nonneg (x i))
  have hn2 : 𝟘 ≤ dot (J x) (J x) := sumC_nonneg four _ (fun i => mul_self_nonneg (J x i))
  have h3 := eq_zero_of_add_eq_zero_nonneg hn1 hn2 h2
  exact eq_zero_of_mul_self_eq_zero
    (sumC_eq_zero_nonneg four (fun i => x i * x i) (fun i => mul_self_nonneg (x i)) h3 i)

/-- The explicit radical vector of `k`. -/
def omegaK (J : CV four → CV four) : CV four :=
  comb3 (kf J (p4 q2) (p4 q3)) (kf J (p4 q3) (p4 q1)) (kf J (p4 q1) (p4 q2)) (p4 q1) (p4 q2) (p4 q3)

theorem cross_cancel (x y : QStar) : x * -y + y * x = 𝟘 := by
  rw [mul_neg, mul_comm, neg_add_cancel]

/-- **Step 2**: `ω` is in the radical of `k` on `T₄`. -/
theorem kf_omega_zero {J : CV four → CV four} (hJ : IsLinS J) {y : CV four} (hy : InS y) :
    kf J (omegaK J) y = 𝟘 := by
  unfold omegaK
  rw [kf_expand_right hJ _ hy, kf_comb_left hJ, kf_comb_left hJ, kf_comb_left hJ]
  have s11 := kf_self J (p4 q1)
  have s22 := kf_self J (p4 q2)
  have s33 := kf_self J (p4 q3)
  have w21 := kf_swap J (p4 q1) (p4 q2)
  have w31 := kf_swap J (p4 q1) (p4 q3)
  have w32 := kf_swap J (p4 q2) (p4 q3)
  have w13 := kf_swap J (p4 q3) (p4 q1)
  rw [s11, s22, s33, w21, w32, w13, mul_zero, mul_zero, mul_zero, zero_add, add_zero, add_zero,
    cross_cancel, cross_cancel, add_comm (kf J (p4 q2) (p4 q3) * kf J (p4 q1) (p4 q2)), cross_cancel,
    mul_zero, mul_zero, mul_zero, add_zero, add_zero]

/-- **Universal three-dimensional obstruction.**  No `QStar`-linear endomorphism `J` of the
center-eliminated relative carrier `T₄` (`b = 4`) satisfies `J² = −I` on `T₄`. -/
theorem no_complex_T4 (J : CV four → CV four) (hJ : IsLinS J) :
    ¬ ∀ x, InS x → ∀ i, J (J x) i = -x i := by
  intro hsq
  have hω : InS (omegaK J) := inS_comb3 _ _ _ (p4_inS q1) (p4_inS q2) (p4_inS q3)
  have hωz : ∀ i, omegaK J i = 𝟘 :=
    kf_self_J_zero hsq hω (kf_omega_zero hJ (hJ.maps _ hω))
  obtain ⟨c1, c2, c3⟩ := t4_coord (kf J (p4 q2) (p4 q3)) (kf J (p4 q3) (p4 q1)) (kf J (p4 q1) (p4 q2))
  have k23 : kf J (p4 q2) (p4 q3) = 𝟘 := c1.symm.trans (hωz q1)
  have k31 : kf J (p4 q3) (p4 q1) = 𝟘 := c2.symm.trans (hωz q2)
  have k12 : kf J (p4 q1) (p4 q2) = 𝟘 := c3.symm.trans (hωz q3)
  have k13 : kf J (p4 q1) (p4 q3) = 𝟘 := by rw [kf_swap, k31, neg_zero]
  have hk1 : kf J (p4 q1) (J (p4 q1)) = 𝟘 := by
    rw [kf_expand_right hJ _ (hJ.maps _ (p4_inS q1)), kf_self, k12, k13, mul_zero, mul_zero,
      mul_zero, add_zero, add_zero]
  have hp := kf_self_J_zero hsq (p4_inS q1) hk1 q1
  have e : p4 q1 q1 = 𝟙 := by
    rw [p4_at, delta_self, delta4 (by decide : q4 ≠ q1), neg_zero, add_zero]
  rw [e] at hp
  exact one_ne_zero' hp

/-- Matrix form: no child operator preserving `T₄` squares to `−I` on `T₄`. -/
theorem no_complex_T4_matrix (M : COp four) (hM : ∀ x, InS x → InS (cact M x)) :
    ¬ ∀ x, InS x → ∀ i, cact M (cact M x) i = -x i := by
  apply no_complex_T4 (cact M)
  refine ⟨hM, fun x y _ _ i => ?_, fun a x _ i => ?_⟩
  · show sumC four (fun j => M i j * (x j + y j)) = sumC four (fun j => M i j * x j) +
      sumC four (fun j => M i j * y j)
    rw [← sumC_add]
    exact sumC_congr fun j => left_distrib _ _ _
  · show sumC four (fun j => M i j * (a * x j)) = a * sumC four (fun j => M i j * x j)
    rw [← sumC_mul_left]
    exact sumC_congr fun j => mul_left_comm _ _ _

/-! ## Contrast: the even-dimensional relative carrier `T₃` (`b = 3`) carries a complex structure -/

def t3c : Child three := Child.last _ TreeN.two
def t3b : Child three := Child.incl _ (Child.last _ TreeN.one)
def t3a : Child three := Child.incl _ (Child.incl _ (Child.last _ TreeN.zero))

theorem sum3 (x : CV three) : sumC three x = 𝟘 + x t3a + x t3b + x t3c := rfl

/-- `J(x) = (−x_b, x_a, x_b − x_a)` in coordinates `(a, b, c)`: on `T₃` it sends
`p_a ↦ p_b ↦ −p_a` (`p = e − e_c`). -/
def jT3 (x : CV three) : CV three := fun l =>
  match Child.decEq l t3a with
  | isTrue _ => -x t3b
  | isFalse _ =>
    match Child.decEq l t3b with
    | isTrue _ => x t3a
    | isFalse _ => x t3b + -x t3a

theorem jT3_a (x : CV three) : jT3 x t3a = -x t3b := rfl
theorem jT3_b (x : CV three) : jT3 x t3b = x t3a := rfl
theorem jT3_c (x : CV three) : jT3 x t3c = x t3b + -x t3a := rfl

theorem three_cases (i : Child three) : i = t3a ∨ i = t3b ∨ i = t3c :=
  match Child.decomp (b := TreeN.two) UnitChild.only i with
  | .new e => Or.inr (Or.inr e)
  | .old y e =>
    match Child.decomp (b := TreeN.one) UnitChild.only y with
    | .new e2 => Or.inr (Or.inl (by rw [e, e2]; rfl))
    | .old y2 e2 =>
      match Child.decomp (b := TreeN.zero) UnitChild.only y2 with
      | .new e3 => Or.inl (by rw [e, e2, e3]; rfl)
      | .old y3 _ => (Child.zero_empty y3).elim

/-- **Existence in even dimension**: `jT3` maps `T₃` to itself, is linear, and `J² = −I` on `T₃`. -/
theorem complex_T3 :
    (∀ x, InS x → InS (jT3 x)) ∧ (∀ x, InS x → ∀ i, jT3 (jT3 x) i = -x i) := by
  refine ⟨fun x _ => ?_, fun x hx i => ?_⟩
  · show sumC three (jT3 x) = 𝟘
    rw [sum3, jT3_a, jT3_b, jT3_c, zero_add, add_assoc, ← add_assoc (x t3a),
      add_comm (x t3a) (x t3b), add_assoc, add_neg_cancel, add_zero, neg_add_cancel]
  · have hs : 𝟘 + x t3a + x t3b + x t3c = 𝟘 := hx
    rw [zero_add, add_comm] at hs
    have hc : x t3c = -(x t3a + x t3b) := add_eq_zero_iff_eq_neg hs
    rcases three_cases i with h | h | h <;> rw [h]
    · rw [jT3_a, jT3_b]
    · rw [jT3_b, jT3_a]
    · rw [jT3_c, jT3_b, jT3_a, hc, neg_neg, neg_neg]

end LocalStar
end
