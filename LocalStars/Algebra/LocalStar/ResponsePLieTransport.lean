module

public import LocalStar.ResponsePLieBasis
public import LocalStar.HistProjection

@[expose] public section

/-!
# Task 40, Phase C — restriction to the child sum-zero carrier, `gl₃(QStar)`, unit, projection gate

**Carriers.**  `Op four` with `PCarrier` (Phase A); the leaf block `comp X : COp four` with the
existing child product `HistLie.cmulC` / commutator `HistLie.ccommC`; the existing three-dimensional
child sum-zero carrier `Zorn.TT` (`InS`: zero coordinate sum) with its genuine linear maps
`Zorn.LinT`, composition `compL`, bracket `commL`, and the existing transverse block
`Zorn.ttT M = projS ∘ M ∘ projS`; the existing `3 × 3` matrices `M3 QStar` with the *ordinary*
product `mmulG` / commutator `mcommG`, reached through the existing `Zorn.mat` (matrix in the
transverse basis `fT j = e_{j+1} − e_0`) and its inverse `Zorn.linOfMat`.

**The P-only restriction** `PhiT X = ttT (comp X)`.  For `X` in the carrier the leaf block has zero
row sums, so it annihilates the longitudinal constants and `projL` contributes nothing:

* the Task-38 projection defect vanishes for **every** pair of the P-only algebra
  (`defect_pCarrier`), hence `PhiT [X, Y] = [PhiT X, PhiT Y]` (`PhiT_comm`, through the existing
  `HistLie.proj_defect`), and even `PhiT (X Y) = PhiT X ∘ PhiT Y` (`PhiT_mul`);
* `PhiT` is additive and `QStar`-linear (existing `ttT_opAdd`, `ttT_opSmul`);
* it is a bijection from the carrier onto **all** of `LinT`: the inverse `opOfLin S` has leaf
  entries `(S (projS e_j))_i` and zero center row/column (`PhiT_opOfLin`, `opOfLin_PhiT`,
  `PhiT_injective`); the key computation `ttT_pe` reads every entry `M_ij` back from `ttT M`.

Composed with `mat` this is an associative-algebra and Lie isomorphism onto `M3 QStar` with the
ordinary matrix product (`gl3_iso`).  Since `mat` is the matrix of a linear map in a basis of `T`,
no Gram factor enters (unlike the grounded coordinates of Task 39, whose product is `K G L`).

**Skew part versus Task 38.**  For `X` in the carrier, `IsSkew X ↔ SkewT (PhiT X)`
(`skew_iff_skewT`); the image of the skew part is exactly `SkewT`, which Task 38 identified with
the Lie algebra `HistLieGenT` (`skew_iff_histLieGenT`); `PhiT P₁₂ ∉ SkewT`, so this three-dimensional
image is a proper part of the nine-dimensional algebra (`P12_not_skewT`).

**Unit.**  `Pfull = respP (all four children)` is the symmetric idempotent projector onto the child
sum-zero potentials and a two-sided unit of the P-only associative algebra (`pFull_mul`,
`mul_pFull`); it is **not** a unit of the Task-39 `DoubleZero` algebra (`pFull_not_unit_doubleZero`).
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace PLie

open PolyId Zorn Origin HistLie Quat

/-! ## The leaf block of center-zero operators is multiplicative -/

theorem comp_opMul_cz {X : Op four} (hX : CenterZero X) (Y : Op four) :
    comp (opMul X Y) = cmulC (comp X) (comp Y) :=
  funext fun i => funext fun j => by
    show X (LV.leaf i) LV.center * Y LV.center (LV.leaf j) +
        sumC four (fun l => X (LV.leaf i) (LV.leaf l) * Y (LV.leaf l) (LV.leaf j)) =
      sumC four (fun l => X (LV.leaf i) (LV.leaf l) * Y (LV.leaf l) (LV.leaf j))
    rw [hX.2 (LV.leaf i), zero_mul, zero_add]

theorem comp_comm_cz {X Y : Op four} (hX : CenterZero X) (hY : CenterZero Y) :
    comp (comm X Y) = ccommC (comp X) (comp Y) :=
  funext fun i => funext fun j => by
    show opMul X Y (LV.leaf i) (LV.leaf j) + -opMul Y X (LV.leaf i) (LV.leaf j) = _
    rw [show opMul X Y (LV.leaf i) (LV.leaf j) = cmulC (comp X) (comp Y) i j from
        congrFun (congrFun (comp_opMul_cz hX Y) i) j,
      show opMul Y X (LV.leaf i) (LV.leaf j) = cmulC (comp Y) (comp X) i j from
        congrFun (congrFun (comp_opMul_cz hY X) i) j]
    rfl

theorem comp_row {X : Op four} (hX : PCarrier X) (i : Child four) : sumC four (fun j => comp X i j) = 𝟘 := by
  have h := hX.1.1 (LV.leaf i)
  rw [sumV_eq, hX.2.2 (LV.leaf i), zero_add] at h
  exact h

theorem comp_col {X : Op four} (hX : PCarrier X) (j : Child four) : sumC four (fun i => comp X i j) = 𝟘 := by
  have h := hX.1.2 (LV.leaf j)
  rw [sumV_eq, hX.2.1 (LV.leaf j), zero_add] at h
  exact h

/-- A child matrix with zero row sums annihilates every constant vector. -/
theorem cact_const_zero {M : COp four} (hr : ∀ i, sumC four (fun j => M i j) = 𝟘) (c : QStar) :
    cact M (fun _ => c) = zeroV :=
  funext fun i => by
    show sumC four (fun j => M i j * c) = 𝟘
    rw [sumC_mul_right, hr i, zero_mul]

theorem zero_addV' (x : CV four) : addV zeroV x = x := funext fun _ => zero_add _

/-! ## The projection gate: the Task-38 defect vanishes on the whole P-only algebra -/

theorem blockLT_zero {M : COp four} (hr : ∀ i, sumC four (fun j => M i j) = 𝟘) (N : COp four) :
    blockLT M N = zeroL :=
  LinT_ext fun x => Subtype.ext (by
    show projS (cact M (fun _ => inv (natCast four) * coordSum (cact N x.1) * 𝟙)) = zeroV
    rw [cact_const_zero hr]
    exact projS_of_inS lt04' inS_zero)

/-- **The projected commutator defect vanishes for every pair of the P-only carrier.** -/
theorem defect_pCarrier {X Y : Op four} (hX : PCarrier X) (hY : PCarrier Y) :
    defectL (comp X) (comp Y) = zeroL := by
  unfold defectL
  rw [blockLT_zero (comp_row hX), blockLT_zero (comp_row hY)]
  exact LinT_ext fun x => TT_ext fun i => by
    show (𝟘 : QStar) + -𝟘 = 𝟘
    rw [neg_zero, add_zero]

/-- The restriction of a P-only operator to the child sum-zero carrier `T`. -/
def PhiT (X : Op four) : LinT := ttT (comp X)

/-- **Brackets are preserved** (from the existing exact defect formula `proj_defect`). -/
theorem PhiT_comm {X Y : Op four} (hX : PCarrier X) (hY : PCarrier Y) :
    PhiT (comm X Y) = commL (PhiT X) (PhiT Y) := by
  unfold PhiT
  rw [comp_comm_cz hX.2 hY.2, proj_defect, defect_pCarrier hX hY]
  exact LinT_ext fun x => TT_ext fun i => add_zero _

/-- **Products are preserved**: `PhiT (X Y) = PhiT X ∘ PhiT Y` (the restriction to the invariant
carrier `T`). -/
theorem PhiT_mul {X : Op four} (hX : PCarrier X) (Y : Op four) :
    PhiT (opMul X Y) = compL (PhiT X) (PhiT Y) := by
  unfold PhiT
  rw [comp_opMul_cz hX.2 Y]
  apply LinT_ext
  intro x
  apply Subtype.ext
  show projS (cact (cmulC (comp X) (comp Y)) (projS x.1)) =
    projS (cact (comp X) (projS (projS (cact (comp Y) (projS x.1)))))
  rw [projS_idem lt04', cact_cmulC]
  conv => lhs; rw [decomposition (cact (comp Y) (projS x.1))]
  rw [cact_addV]
  rw [show cact (comp X) (projL (cact (comp Y) (projS x.1))) = zeroV from
    cact_const_zero (comp_row hX) _, zero_addV']

theorem PhiT_add (X Y : Op four) : PhiT (opAdd X Y) = addL (PhiT X) (PhiT Y) := ttT_opAdd (comp X) (comp Y)

theorem PhiT_smul (c : QStar) (X : Op four) : PhiT (opSmul c X) = smulL c (PhiT X) := ttT_opSmul c (comp X)

/-! ## Reading the entries back and the inverse map -/

/-- The projected basis vector `projS e_j = e_j − ¼ (1,1,1,1)` as an element of `T`. -/
def pe (j : Child four) : TT := ⟨projS (delta j 𝟙), projS_inS lt04' _⟩

/-- **Entries from the restriction**: for a child matrix with zero row and column sums,
`((ttT M) (projS e_j))_i = M_ij`. -/
theorem ttT_pe {M : COp four} (hr : ∀ i, sumC four (fun j => M i j) = 𝟘)
    (hc : ∀ j, sumC four (fun i => M i j) = 𝟘) (i j : Child four) :
    ((ttT M).fn (pe j)).1 i = M i j := by
  show projS (cact M (projS (projS (delta j 𝟙)))) i = M i j
  rw [projS_idem lt04']
  have e : cact M (projS (delta j 𝟙)) = fun i => M i j := by
    show cact M (addV (delta j 𝟙) (negV (projL (delta j 𝟙)))) = _
    rw [cact_addV]
    funext i
    show cact M (delta j 𝟙) i +
      cact M (fun _ => -(inv (natCast four) * coordSum (delta (K := QStar) j 𝟙) * 𝟙)) i = M i j
    rw [cact_delta, cact_const_zero hr]
    exact add_zero _
  rw [e]
  exact congrFun (projS_of_inS lt04' (hc j)) i

/-- The inverse map: leaf entries `(S (projS e_j))_i`, zero center row and column. -/
def opOfLin (S : LinT) : Op four
  | LV.leaf i, LV.leaf j => (S.fn (pe j)).1 i
  | LV.center, _ => 𝟘
  | LV.leaf _, LV.center => 𝟘

theorem fn_zeroT (S : LinT) : S.fn zeroT = zeroT := by
  have h := S.map_smul 𝟘 zeroT
  have e1 : smulT 𝟘 zeroT = zeroT := TT_ext fun _ => zero_mul _
  have e2 : smulT 𝟘 (S.fn zeroT) = zeroT := TT_ext fun _ => zero_mul _
  rw [e1, e2] at h
  exact h

theorem sum_delta_four (l : Child four) :
    addV (addV (addV (delta q1 𝟙) (delta q2 𝟙)) (delta q3 𝟙)) (delta (K := QStar) q4 𝟙) l = 𝟙 := by
  have h := sumC_delta_mul' (K := QStar) l (fun _ => 𝟙)
  change 𝟘 + delta q1 𝟙 l * 𝟙 + delta q2 𝟙 l * 𝟙 + delta q3 𝟙 l * 𝟙 + delta q4 𝟙 l * 𝟙 = 𝟙 at h
  rw [mul_one, mul_one, mul_one, mul_one, zero_add] at h
  exact h

/-- The four projected basis vectors sum to zero. -/
theorem pe_sum : addT (addT (addT (pe q1) (pe q2)) (pe q3)) (pe q4) = zeroT := by
  have hu : addV (addV (addV (delta q1 𝟙) (delta q2 𝟙)) (delta q3 𝟙)) (delta q4 𝟙) = u QStar four :=
    funext sum_delta_four
  have hz : addV (addV (addV (projS (delta q1 𝟙)) (projS (delta q2 𝟙))) (projS (delta q3 𝟙)))
      (projS (delta (K := QStar) q4 𝟙)) = zeroV := by
    rw [← projS_addV, ← projS_addV, ← projS_addV, hu]
    show addV (u QStar four) (negV (projL (u QStar four))) = zeroV
    rw [projL_of_inL lt04' (x := u QStar four) ⟨𝟙, funext fun _ => (mul_one _).symm⟩]
    exact funext fun _ => add_neg_cancel _
  exact TT_ext fun l => congrFun hz l

/-- Every `x ∈ T` is `Σ_j x_j · projS e_j`. -/
theorem expand_pe (x : TT) :
    x = addT (addT (addT (smulT (x.1 q1) (pe q1)) (smulT (x.1 q2) (pe q2))) (smulT (x.1 q3) (pe q3)))
      (smulT (x.1 q4) (pe q4)) := by
  have hx : addV (addV (addV (smul (x.1 q1) (delta q1 𝟙)) (smul (x.1 q2) (delta q2 𝟙)))
      (smul (x.1 q3) (delta q3 𝟙))) (smul (x.1 q4) (delta q4 𝟙)) = x.1 := funext fun l => by
    have h := sumC_mul_delta' (K := QStar) l x.1
    change 𝟘 + x.1 q1 * delta q1 𝟙 l + x.1 q2 * delta q2 𝟙 l + x.1 q3 * delta q3 𝟙 l +
      x.1 q4 * delta q4 𝟙 l = x.1 l at h
    rw [zero_add] at h
    exact h
  apply TT_ext
  intro l
  show x.1 l = addV (addV (addV (smul (x.1 q1) (projS (delta q1 𝟙))) (smul (x.1 q2) (projS (delta q2 𝟙))))
      (smul (x.1 q3) (projS (delta q3 𝟙)))) (smul (x.1 q4) (projS (delta q4 𝟙))) l
  rw [← projS_smul, ← projS_smul, ← projS_smul, ← projS_smul, ← projS_addV, ← projS_addV, ← projS_addV, hx,
    projS_of_inS lt04' x.2]

theorem c_lin4 : polyCheck ((((PE.zero + vv i0 * vv i4) + vv i1 * vv i5) + vv i2 * vv i6) + vv i3 * vv i7)
    (((vv i4 * vv i0 + vv i5 * vv i1) + vv i6 * vv i2) + vv i7 * vv i3) = true := by decide +kernel

/-- **Surjectivity**: `PhiT (opOfLin S) = S` for every linear map `S` of `T`. -/
theorem PhiT_opOfLin (S : LinT) : PhiT (opOfLin S) = S := by
  apply LinT_ext
  intro x
  apply Subtype.ext
  show projS (cact (comp (opOfLin S)) (projS x.1)) = (S.fn x).1
  rw [projS_of_inS lt04' x.2]
  have e : cact (comp (opOfLin S)) x.1 = (S.fn x).1 := by
    funext i
    conv => rhs; rw [expand_pe x]
    rw [S.map_add, S.map_add, S.map_add, S.map_smul, S.map_smul, S.map_smul, S.map_smul]
    exact polyCheck_sound (lookup [(S.fn (pe q1)).1 i, (S.fn (pe q2)).1 i, (S.fn (pe q3)).1 i,
      (S.fn (pe q4)).1 i, x.1 q1, x.1 q2, x.1 q3, x.1 q4]) c_lin4
  rw [e]
  exact projS_of_inS lt04' (S.fn x).2

theorem opOfLin_pCarrier (S : LinT) : PCarrier (opOfLin S) := by
  refine ⟨⟨fun u => ?_, fun w => ?_⟩, ⟨fun u => rfl, fun u => by cases u <;> rfl⟩⟩
  · cases u with
    | center => exact sumV_eq_zero fun _ => rfl
    | leaf i =>
      have h : (S.fn (addT (addT (addT (pe q1) (pe q2)) (pe q3)) (pe q4))).1 i = 𝟘 := by
        rw [pe_sum, fn_zeroT]
        rfl
      rw [S.map_add, S.map_add, S.map_add] at h
      show 𝟘 + (𝟘 + (S.fn (pe q1)).1 i + (S.fn (pe q2)).1 i + (S.fn (pe q3)).1 i + (S.fn (pe q4)).1 i) = 𝟘
      rw [zero_add, zero_add]
      exact h
  · cases w with
    | center => exact sumV_eq_zero fun u => by cases u <;> rfl
    | leaf j => exact (zero_add _).trans (S.fn (pe j)).2

/-- **Left inverse** on the carrier. -/
theorem opOfLin_PhiT {X : Op four} (hX : PCarrier X) : opOfLin (PhiT X) = X := by
  funext u w
  cases u with
  | center => exact (hX.2.1 w).symm
  | leaf i =>
    cases w with
    | center => exact (hX.2.2 (LV.leaf i)).symm
    | leaf j => exact ttT_pe (comp_row hX) (comp_col hX) i j

/-- **Injectivity** on the carrier. -/
theorem PhiT_injective {X Y : Op four} (hX : PCarrier X) (hY : PCarrier Y) (h : PhiT X = PhiT Y) : X = Y := by
  rw [← opOfLin_PhiT hX, h, opOfLin_PhiT hY]

/-! ## The isomorphism with `gl₃(QStar)` -/

/-- The `3 × 3` matrix (transverse basis) of the restriction. -/
def PhiM (X : Op four) : M3 QStar := mat (PhiT X)

/-- The inverse: the carrier operator with restriction `linOfMat m`. -/
def PsiM (m : M3 QStar) : Op four := opOfLin (linOfMat m)

/-- **`LieGen PFam`-carrier `≅ gl₃(QStar)`**: `PhiM` is additive, `QStar`-linear, turns the
existing product `opMul` into the ordinary matrix product `mmulG` and `comm` into the ordinary
matrix commutator `mcommG` on the carrier, and `PsiM` is a two-sided inverse with values in the
carrier. -/
theorem gl3_iso :
    (∀ X Y : Op four, PhiM (opAdd X Y) = maddG (PhiM X) (PhiM Y)) ∧
    (∀ (c : QStar) (X : Op four), PhiM (opSmul c X) = msmulG c (PhiM X)) ∧
    (∀ X Y : Op four, PCarrier X → PCarrier Y → PhiM (opMul X Y) = mmulG (PhiM X) (PhiM Y)) ∧
    (∀ X Y : Op four, PCarrier X → PCarrier Y → PhiM (comm X Y) = mcommG (PhiM X) (PhiM Y)) ∧
    (∀ m : M3 QStar, PCarrier (PsiM m) ∧ PhiM (PsiM m) = m) ∧
    (∀ X : Op four, PCarrier X → PsiM (PhiM X) = X) :=
  ⟨fun X Y => by unfold PhiM; rw [PhiT_add]; rfl,
   fun c X => by unfold PhiM; rw [PhiT_smul]; rfl,
   fun X Y hX _ => by unfold PhiM; rw [PhiT_mul hX Y, mat_compL],
   fun X Y hX hY => by unfold PhiM; rw [PhiT_comm hX hY, mat_commL],
   fun m => ⟨opOfLin_pCarrier _, by unfold PhiM PsiM; rw [PhiT_opOfLin, mat_linOfMat]⟩,
   fun X hX => by
    unfold PsiM PhiM
    rw [LinT_ext_mat (mat_linOfMat (mat (PhiT X))), opOfLin_PhiT hX]⟩

/-- The linear-map form of the isomorphism (onto **all** `QStar`-linear maps of `T`). -/
theorem linT_iso :
    (∀ X Y : Op four, PCarrier X → PCarrier Y → PhiT (opMul X Y) = compL (PhiT X) (PhiT Y)) ∧
    (∀ X Y : Op four, PCarrier X → PCarrier Y → PhiT (comm X Y) = commL (PhiT X) (PhiT Y)) ∧
    (∀ S : LinT, PCarrier (opOfLin S) ∧ PhiT (opOfLin S) = S) ∧
    (∀ X : Op four, PCarrier X → opOfLin (PhiT X) = X) :=
  ⟨fun _ Y hX _ => PhiT_mul hX Y, fun _ _ hX hY => PhiT_comm hX hY,
   fun S => ⟨opOfLin_pCarrier S, PhiT_opOfLin S⟩, fun _ hX => opOfLin_PhiT hX⟩

/-! ## The skew part and Task 38's `SkewT` -/

theorem dot_pe (v : TT) (i : Child four) : dot (pe i).1 v.1 = v.1 i := by
  show sumC four (fun l => (delta i 𝟙 l + -(inv (natCast four) * coordSum (delta (K := QStar) i 𝟙) * 𝟙)) * v.1 l) =
    v.1 i
  have hv : sumC four (fun l => v.1 l) = 𝟘 := v.2
  rw [sumC_congr (fun l => right_distrib (delta (K := QStar) i 𝟙 l) _ (v.1 l)), sumC_add, sumC_delta_mul i v.1,
    sumC_congr (fun l => neg_mul (inv (natCast four) * coordSum (delta (K := QStar) i 𝟙) * 𝟙) (v.1 l)),
    sumC_neg, sumC_mul_left, hv, mul_zero, neg_zero, add_zero]

/-- The inverse image of a skew-adjoint map of `T` is skew. -/
theorem opOfLin_skew {S : LinT} (hS : SkewT S) : IsSkew (opOfLin S) := by
  have z : (𝟘 : QStar) = -𝟘 := neg_zero.symm
  intro u w
  cases u with
  | center => cases w <;> exact z
  | leaf i =>
    cases w with
    | center => exact z
    | leaf j =>
      show (S.fn (pe j)).1 i = -(S.fn (pe i)).1 j
      rw [← dot_pe (S.fn (pe j)) i, dot_comm, hS (pe j) (pe i), dot_pe]

/-- **Skew part = `SkewT`**: on the carrier, `X` is skew iff its restriction is skew-adjoint. -/
theorem skew_iff_skewT {X : Op four} (hX : PCarrier X) : IsSkew X ↔ SkewT (PhiT X) :=
  ⟨fun hk => ttT_skew (fun i j => hk (LV.leaf i) (LV.leaf j)), fun h => by
    rw [← opOfLin_PhiT hX]
    exact opOfLin_skew h⟩

/-- **Comparison with Task 38**: on the carrier, the restriction lies in the three-dimensional Lie
algebra `HistLieGenT` (generated after projection by the historical `ttT (histJ i j)`) iff `X` is
skew. -/
theorem skew_iff_histLieGenT {X : Op four} (hX : PCarrier X) : IsSkew X ↔ HistLieGenT (PhiT X) :=
  (skew_iff_skewT hX).trans (histLieGenT_iff _).symm

/-- The image of the skew part of the carrier is exactly `SkewT`. -/
theorem skewT_image (S : LinT) : SkewT S ↔ ∃ X : Op four, PCarrier X ∧ IsSkew X ∧ PhiT X = S :=
  ⟨fun h => ⟨opOfLin S, opOfLin_pCarrier S, opOfLin_skew h, PhiT_opOfLin S⟩, fun ⟨X, hX, hk, e⟩ => by
    rw [← e]
    exact (skew_iff_skewT hX).mp hk⟩

theorem P12_offdiag : P12 (LV.leaf q1) (LV.leaf q2) = -hf := pP_offdiag q12

/-- **Properness**: the restriction of the actual pair response `P₁₂` is not skew-adjoint, so the
Task-38 skew algebra is a proper part of the nine-dimensional P-only algebra. -/
theorem P12_not_skewT : ¬ SkewT (PhiT P12) := fun h => by
  have hk := (skew_iff_skewT (pP_pCarrier q1 q2)).mpr h
  have hz := symm_skew_zero (pP_symm q1 q2) hk (LV.leaf q1) (LV.leaf q2)
  apply hf_ne_zero
  rw [← neg_neg hf, ← P12_offdiag]
  exact (congrArg (fun t => -t) hz).trans neg_zero

/-! ## The P-only unit -/

/-- The center-eliminated response of the full selection. -/
def Pfull : Op four := respP (fun _ => true)

theorem pFull_pCarrier : PCarrier Pfull := respP_pCarrier _

theorem colSum_leaf {X : Op four} (hX : PCarrier X) (w : LV four) :
    sumC four (fun j => ind (K := QStar) true * X (LV.leaf j) w) = 𝟘 := by
  rw [sumC_congr (fun j => by rw [ind_true, one_mul] : ∀ j, ind (K := QStar) true * X (LV.leaf j) w = X (LV.leaf j) w)]
  have h := hX.1.2 w
  rw [sumV_eq, hX.2.1 w, zero_add] at h
  exact h

theorem rowSum_leaf {X : Op four} (hX : PCarrier X) (u : LV four) :
    sumC four (fun j => ind (K := QStar) true * X u (LV.leaf j)) = 𝟘 := by
  rw [sumC_congr (fun j => by rw [ind_true, one_mul] : ∀ j, ind (K := QStar) true * X u (LV.leaf j) = X u (LV.leaf j))]
  have h := hX.1.1 u
  rw [sumV_eq, hX.2.2 u, zero_add] at h
  exact h

/-- **Left unit** on the carrier. -/
theorem pFull_mul {X : Op four} (hX : PCarrier X) : opMul Pfull X = X := by
  funext u w
  show act (respP (fun _ => true)) (fun x => X x w) u = X u w
  cases u with
  | center => rw [act_respP_center]; exact (hX.2.1 w).symm
  | leaf i =>
    rw [act_respP_leaf]
    show ind true * (X (LV.leaf i) w + -(inv (card four (fun _ => true)) *
      sumC four (fun j => ind (K := QStar) true * X (LV.leaf j) w))) = X (LV.leaf i) w
    rw [colSum_leaf hX w, mul_zero, sub_zero', ind_true, one_mul]

/-- **Right unit** on the carrier. -/
theorem mul_pFull {X : Op four} (hX : PCarrier X) : opMul X Pfull = X := by
  funext u w
  show sumV four (fun x => X u x * respP (fun _ : Child four => true) x w) = X u w
  rw [sumV_congr (fun x => by rw [respP_symm _ x w, mul_comm])]
  show act (respP (fun _ => true)) (fun x => X u x) w = X u w
  cases w with
  | center => rw [act_respP_center]; exact (hX.2.2 u).symm
  | leaf j =>
    rw [act_respP_leaf]
    show ind true * (X u (LV.leaf j) + -(inv (card four (fun _ => true)) *
      sumC four (fun l => ind (K := QStar) true * X u (LV.leaf l)))) = X u (LV.leaf j)
    rw [rowSum_leaf hX u, mul_zero, sub_zero', ind_true, one_mul]

theorem pFull_idem : opMul Pfull Pfull = Pfull := pFull_mul pFull_pCarrier

theorem pFull_symm : IsSymm Pfull := respP_symm _

/-- `Pfull` fixes the child sum-zero potentials with zero center value. -/
theorem pFull_fix (g : LV four → QStar) (hc : g LV.center = 𝟘) (hs : sumV four g = 𝟘) (u : LV four) :
    act Pfull g u = g u := by
  show act (respP (fun _ => true)) g u = g u
  cases u with
  | center => rw [act_respP_center, hc]
  | leaf i =>
    rw [act_respP_leaf]
    have h : sumC four (fun j => ind (K := QStar) true * g (LV.leaf j)) = 𝟘 := by
      rw [sumC_congr (fun j => by rw [ind_true, one_mul] : ∀ j, ind (K := QStar) true * g (LV.leaf j) = g (LV.leaf j))]
      rw [sumV_eq, hc, zero_add] at hs
      exact hs
    show ind true * (g (LV.leaf i) + -(inv (card four (fun _ => true)) *
      sumC four (fun j => ind (K := QStar) true * g (LV.leaf j)))) = g (LV.leaf i)
    rw [h, mul_zero, sub_zero', ind_true, one_mul]

/-- `Pfull` annihilates exactly the potentials constant on the four children (the center value is
unconstrained). -/
theorem pFull_kernel (f : LV four → QStar) :
    (∀ u, act Pfull f u = 𝟘) ↔ ∀ i j : Child four, f (LV.leaf i) = f (LV.leaf j) :=
  (respP_kernel _ f).trans ⟨fun h i j => h i j rfl rfl, fun h i j _ _ => h i j⟩

theorem card_single_one (i : Child four) : card (K := QStar) four (single i) = 𝟙 := by
  unfold card
  rw [cnt_single, natCast_one]

/-- **`Pfull` is not the unit of the Task-39 algebra**: the singleton response `respR {q1}` has
two-sided zero sums (it lies in Task 39's `DoubleZero` algebra), but `Pfull · respR {q1}` differs from
it at the center (`0` versus `1`). -/
theorem pFull_not_unit_doubleZero :
    RowZero (respR (single q1)) ∧ ColSumZero (respR (single q1)) ∧
      opMul Pfull (respR (single q1)) LV.center LV.center = 𝟘 ∧
      respR (single q1) LV.center LV.center = 𝟙 ∧
      opMul Pfull (respR (single q1)) ≠ respR (single q1) := by
  have h1 : opMul Pfull (respR (single q1)) LV.center LV.center = 𝟘 :=
    act_respP_center _ (fun x => respR (single q1) x LV.center)
  have h2 : respR (single q1) LV.center LV.center = 𝟙 := card_single_one q1
  refine ⟨respR_rowZero _, fun w => ?_, h1, h2, fun e => ?_⟩
  · rw [sumV_congr (fun u => respR_symm _ u w)]
    exact respR_rowZero _ w
  · have e2 := congrFun (congrFun e LV.center) LV.center
    rw [h1, h2] at e2
    exact zero_ne_one e2

end PLie
end LocalStar

end
