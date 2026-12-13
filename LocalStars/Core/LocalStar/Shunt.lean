module

public import LocalStar.TreeSchur

@[expose] public section

/-!
# Task 04 — The finite Kirchhoff operator with a diagonal grounding shunt

On a finite addressed subtree `T : FTree b` a **shunt** `s : Word (Child b) → QStar` (nonnegative on
the vertices of `T`, `ShuntNonneg T s`) adds, at each vertex `x`, a conductance `s x` from `x` to
the grounded (zero-potential) counterelectrode.  The operator is the Task 03 Kirchhoff operator
plus a diagonal (no new matrix carrier):

* `shD T s x = [x ∈ V] · s x`; `lapS T s x y = L_T(x, y) + δ_{xy} shD T s x`;
  `actS T s U x = (L_T U)(x) + shD T s x · U x` (`actS_eq_sum`: the action of `lapS`);
* `ebilS`, `energyS T s U = E_T(U) + Σ_{x∈V} s x U(x)²`, Green identity `greenS`;
* `IsHarmS T s B f U` — `U = f` on `B ∩ V` and zero shunted Kirchhoff current at the other vertices;
  uniqueness `harmS_unique`, constructive existence `extS`/`harmS_spec` (pivots `> 0`,
  `pivotS_pos`), energy splitting `harmS_energy_split`, Dirichlet principle `harmS_energy_min`;
* `dtnS`, `dtnMatS` — the shunted DtN response and its matrix; zero rows/columns off `B ∩ V`,
  representation `dtnS_repr'`, symmetry `dtnMatS_symm`, energy identity `dtnS_energy`,
  positivity `dtnS_pos_of_shunt`;
* Schur layer: `dtnS_schur_step`, `schurSeqS_dtn`, `dtnMatS_full` (`I = ∅` gives `lapS`),
  `schurS_eq_dtnS` (iterated Schur complement of `lapS` along any valid schedule = `dtnMatS`),
  `schurS_order_independent`, `schurS_pivots_pos`;
* **maximum principle** `harmS_bounds` (data in `[0,1]` ⇒ potential in `[0,1]`), by truncation and
  the energy splitting;
* **shunt variation formula** `dtnMatS_sub`:
  `Λ_{s₁}(x,y) − Λ_{s₂}(x,y) = Σ_{v∈V} (s₁ v − s₂ v) · U^{x}_{s₂}(v) · U^{y}_{s₁}(v)`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace Shunt

open FTree

variable {b : TreeN}

/-! ## The shunted operator -/

/-- The shunt diagonal, restricted to the vertices of `T`. -/
def shD (T : FTree b) (s : Word (Child b) → QStar) (x : Word (Child b)) : QStar := ind (memV T x) * s x

/-- **The shunted Kirchhoff operator** `L_T + diag(s)` on the ambient carrier. -/
def lapS (T : FTree b) (s : Word (Child b) → QStar) (x y : Word (Child b)) : QStar :=
  lapT T x y + pt x y * shD T s x

/-- Its action on a potential. -/
def actS (T : FTree b) (s : Word (Child b) → QStar) (U : Word (Child b) → QStar) (x : Word (Child b)) :
    QStar :=
  actT T U x + shD T s x * U x

/-- Nonnegative shunt on the vertices. -/
def ShuntNonneg (T : FTree b) (s : Word (Child b) → QStar) : Prop := ∀ x, InL x T.verts → 𝟘 ≤ s x

/-- Bilinear energy form and energy. -/
def ebilS (T : FTree b) (s : Word (Child b) → QStar) (U W : Word (Child b) → QStar) : QStar :=
  ebilT T U W + sumL T.verts (fun x => s x * (U x * W x))

def energyS (T : FTree b) (s : Word (Child b) → QStar) (U : Word (Child b) → QStar) : QStar :=
  ebilS T s U U

theorem shD_mem (T : FTree b) (s : Word (Child b) → QStar) {x : Word (Child b)} (hx : InL x T.verts) :
    shD T s x = s x := by
  unfold shD memV
  rw [memB_true hx, ind_true, one_mul]

theorem shD_out (T : FTree b) (s : Word (Child b) → QStar) {x : Word (Child b)}
    (hx : ¬ InL x T.verts) : shD T s x = 𝟘 := by
  unfold shD memV
  rw [memB_false hx, ind_false, zero_mul]

theorem shD_mul_congr (T : FTree b) (s : Word (Child b) → QStar) {U U' : Word (Child b) → QStar}
    (h : ∀ y, InL y T.verts → U y = U' y) (x : Word (Child b)) :
    shD T s x * U x = shD T s x * U' x := by
  cases hm : memB x T.verts with
  | true => rw [h x ((memB_iff _ _).mp hm)]
  | false => rw [shD_out T s ((memB_false_iff _ _).mp hm), zero_mul, zero_mul]

theorem actS_eq_sum (T : FTree b) (s : Word (Child b) → QStar) (U : Word (Child b) → QStar)
    (x : Word (Child b)) : actS T s U x = sumL T.verts (fun y => lapS T s x y * U y) := by
  unfold lapS
  rw [sumL_congr (g := fun y => lapT T x y * U y + pt x y * (shD T s x * U y)) (fun y _ => by
    rw [right_distrib, mul_assoc]), sumL_add, sumL_pt T.nodup]
  unfold actS
  refine congrArg _ ?_
  cases hm : memB x T.verts with
  | true => rw [ind_true, one_mul]
  | false => rw [ind_false, zero_mul, shD_out T s ((memB_false_iff _ _).mp hm), zero_mul]

theorem lapS_symm (T : FTree b) (s : Word (Child b) → QStar) (x y : Word (Child b)) :
    lapS T s x y = lapS T s y x := by
  unfold lapS
  rw [lapT_symm]
  match decEq x y with
  | isTrue e => rw [e]
  | isFalse ne => rw [pt_ne (fun e => ne e.symm), pt_ne ne, zero_mul, zero_mul]

theorem actS_congr (T : FTree b) (s : Word (Child b) → QStar) {U U' : Word (Child b) → QStar}
    (h : ∀ y, InL y T.verts → U y = U' y) (x : Word (Child b)) : actS T s U x = actS T s U' x := by
  unfold actS
  rw [actT_congr T h, shD_mul_congr T s h]

theorem actS_add (T : FTree b) (s : Word (Child b) → QStar) (U W : Word (Child b) → QStar)
    (x : Word (Child b)) : actS T s (fun y => U y + W y) x = actS T s U x + actS T s W x := by
  unfold actS
  rw [actT_add, left_distrib, add_add_add_comm]

theorem actS_smul (T : FTree b) (s : Word (Child b) → QStar) (t : QStar) (U : Word (Child b) → QStar)
    (x : Word (Child b)) : actS T s (fun y => t * U y) x = t * actS T s U x := by
  unfold actS
  rw [actT_smul, left_distrib, mul_left_comm]

theorem actS_neg (T : FTree b) (s : Word (Child b) → QStar) (U : Word (Child b) → QStar)
    (x : Word (Child b)) : actS T s (fun y => -U y) x = -actS T s U x := by
  unfold actS
  rw [actT_neg, mul_neg, neg_add]

theorem actS_sub (T : FTree b) (s : Word (Child b) → QStar) (U W : Word (Child b) → QStar)
    (x : Word (Child b)) : actS T s (fun y => U y + -W y) x = actS T s U x + -actS T s W x := by
  rw [actS_add T s U (fun y => -W y), actS_neg]

theorem actS_sumL {ι : Type} (T : FTree b) (s : Word (Child b) → QStar) (l : List ι)
    (F : ι → Word (Child b) → QStar) (x : Word (Child b)) :
    actS T s (fun y => sumL l (fun i => F i y)) x = sumL l (fun i => actS T s (F i) x) := by
  unfold actS
  rw [actT_sumL, ← sumL_mul_left, ← sumL_add]

theorem actS_out (T : FTree b) (s : Word (Child b) → QStar) (U : Word (Child b) → QStar)
    {x : Word (Child b)} (hx : ¬ InL x T.verts) : actS T s U x = 𝟘 := by
  unfold actS
  rw [actT_out T U hx, shD_out T s hx, zero_mul, add_zero]

theorem actS_zero (T : FTree b) (s : Word (Child b) → QStar) (x : Word (Child b)) :
    actS T s (fun _ => 𝟘) x = 𝟘 := by
  unfold actS
  rw [actT_const, mul_zero, add_zero]

/-- **Green identity** for the shunted operator. -/
theorem greenS (T : FTree b) (s : Word (Child b) → QStar) (W U : Word (Child b) → QStar) :
    pairT T W (actS T s U) = ebilS T s W U := by
  unfold pairT actS ebilS
  rw [sumL_congr (g := fun x => W x * actT T U x + W x * (shD T s x * U x)) (fun x _ =>
    left_distrib _ _ _), sumL_add]
  have h1 := green T W U
  unfold pairT at h1
  rw [h1]
  refine congrArg _ (sumL_congr fun x hx => ?_)
  show W x * (shD T s x * U x) = s x * (W x * U x)
  rw [shD_mem T s hx, mul_left_comm]

theorem ebilS_comm (T : FTree b) (s : Word (Child b) → QStar) (U W : Word (Child b) → QStar) :
    ebilS T s U W = ebilS T s W U := by
  unfold ebilS
  rw [ebilT_comm]
  exact congrArg _ (sumL_congr fun x _ => by rw [mul_comm (U x)])

theorem pair_self_eq_energyS (T : FTree b) (s : Word (Child b) → QStar) (U : Word (Child b) → QStar) :
    pairT T U (actS T s U) = energyS T s U := greenS T s U U

theorem shunt_sum_nonneg {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    (U : Word (Child b) → QStar) : 𝟘 ≤ sumL T.verts (fun x => s x * (U x * U x)) :=
  sumL_nonneg fun x hx => mul_nonneg (hs x hx) (mul_self_nonneg _)

theorem energyS_nonneg {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    (U : Word (Child b) → QStar) : 𝟘 ≤ energyS T s U := by
  have h := add_le_add (energyT_nonneg T U) (shunt_sum_nonneg hs U)
  rw [add_zero] at h
  exact h

theorem energyT_le_energyS {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    (U : Word (Child b) → QStar) : energyT T U ≤ energyS T s U :=
  le_add_of_nonneg_right (shunt_sum_nonneg hs U)

/-- A vanishing shunted energy forces zero edge energy and zero shunt terms. -/
theorem energyS_eq_zero {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {U : Word (Child b) → QStar} (h : energyS T s U = 𝟘) :
    energyT T U = 𝟘 ∧ ∀ x, InL x T.verts → s x * (U x * U x) = 𝟘 := by
  have h1 := eq_zero_of_add_eq_zero_nonneg (energyT_nonneg T U) (shunt_sum_nonneg hs U) h
  have h2 := eq_zero_of_add_eq_zero_nonneg' (energyT_nonneg T U) (shunt_sum_nonneg hs U) h
  exact ⟨h1, sumL_eq_zero_nonneg (fun x hx => mul_nonneg (hs x hx) (mul_self_nonneg _)) h2⟩

/-! ## The shunted Dirichlet problem -/

/-- `U` is a shunted-harmonic extension of the terminal data `f`. -/
def IsHarmS (T : FTree b) (s : Word (Child b) → QStar) (B : Word (Child b) → Bool)
    (f U : Word (Child b) → QStar) : Prop :=
  (∀ x, InL x T.verts → B x = true → U x = f x) ∧
    (∀ x, InL x T.verts → B x = false → actS T s U x = 𝟘)

theorem harmS_zero_unique {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {D : Word (Child b) → QStar} (h1 : ∀ x, InL x T.verts → B x = true → D x = 𝟘)
    (h2 : ∀ x, InL x T.verts → B x = false → actS T s D x = 𝟘) : ∀ x, InL x T.verts → D x = 𝟘 := by
  have hE : energyS T s D = 𝟘 := by
    rw [← pair_self_eq_energyS]
    refine sumL_eq_zero fun x hx => ?_
    cases hb : B x with
    | true => rw [h1 x hx hb, zero_mul]
    | false => rw [h2 x hx hb, mul_zero]
  obtain ⟨g, hg, hgB⟩ := hB
  intro x hx
  rw [eq_of_energy_zero T (energyS_eq_zero hs hE).1 hx hg]
  exact h1 g hg hgB

/-- **Uniqueness of the shunted harmonic extension** (nonempty terminal set). -/
theorem harmS_unique {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f U U' : Word (Child b) → QStar} (hU : IsHarmS T s B f U) (hU' : IsHarmS T s B f U') :
    ∀ x, InL x T.verts → U x = U' x := by
  intro x hx
  apply eq_of_add_neg_eq_zero
  refine harmS_zero_unique hs hB (D := fun y => U y + -U' y) (fun y hy hb => ?_)
    (fun y hy hb => ?_) x hx
  · show U y + -U' y = 𝟘
    rw [hU.1 y hy hb, hU'.1 y hy hb, add_neg_cancel]
  · rw [actS_sub, hU.2 y hy hb, hU'.2 y hy hb, add_neg_cancel]

theorem pivotS_eq_energy (T : FTree b) (s : Word (Child b) → QStar) {S : Word (Child b) → Bool}
    {v : Word (Child b)} (hv : InL v T.verts) {P : Word (Child b) → QStar}
    (hP : IsHarmS T s S (pt v) P) : actS T s P v = energyS T s P := by
  rw [← pair_self_eq_energyS]
  unfold pairT
  rw [sumL_congr (g := fun x => pt v x * actS T s P x) (fun x hx => by
    show P x * actS T s P x = pt v x * actS T s P x
    cases hb : S x with
    | true => rw [hP.1 x hx hb]
    | false => rw [hP.2 x hx hb, mul_zero, mul_zero]), sumL_pt_mem T.nodup hv]

/-- **Pivot positivity** for the shunted operator (another terminal present). -/
theorem pivotS_pos {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {S : Word (Child b) → Bool} {v g : Word (Child b)}
    (hv : InL v T.verts) (hvS : S v = true) (hg : InL g T.verts) (hgS : S g = true) (hgv : g ≠ v)
    {P : Word (Child b) → QStar} (hP : IsHarmS T s S (pt v) P) : 𝟘 < actS T s P v := by
  rw [pivotS_eq_energy T s hv hP]
  refine lt_of_lt_of_le (energyT_grounded_pos T hg (by rw [hP.1 g hg hgS, pt_ne hgv]) hv ?_)
    (energyT_le_energyS hs P)
  rw [hP.1 v hv hvS, pt_self]
  exact one_ne_zero'

/-- **Constructive shunted harmonic extension by successive elimination.** -/
def extS (T : FTree b) (s : Word (Child b) → QStar) : List (Word (Child b)) →
    (Word (Child b) → Bool) → (Word (Child b) → QStar) → Word (Child b) → QStar
  | [], _, f => f
  | v :: l, B, f =>
    match B v with
    | true => extS T s l B f
    | false =>
      extS T s l (addB B v) (upd f v (-(actS T s (extS T s l (addB B v) (upd f v 𝟘)) v *
        inv (actS T s (extS T s l (addB B v) (pt v)) v))))

theorem harmS_affine {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {v : Word (Child b)} {f G0 P Gt : Word (Child b) → QStar} {t : QStar}
    (h0 : IsHarmS T s B (upd f v 𝟘) G0) (hP : IsHarmS T s B (pt v) P)
    (ht : IsHarmS T s B (upd f v t) Gt) :
    ∀ x, InL x T.verts → Gt x = G0 x + t * P x := by
  refine harmS_unique hs hB ht ⟨fun x hx hb => ?_, fun x hx hb => ?_⟩
  · show G0 x + t * P x = upd f v t x
    rw [h0.1 x hx hb, hP.1 x hx hb]
    match decEq x v with
    | isTrue e => rw [e, upd_self, upd_self, pt_self, zero_add, mul_one]
    | isFalse ne => rw [upd_ne f t ne, upd_ne f 𝟘 ne, pt_ne ne, mul_zero, add_zero]
  · rw [actS_add, actS_smul, h0.2 x hx hb, hP.2 x hx hb, mul_zero, add_zero]

/-- **Existence of the shunted harmonic extension.** -/
theorem extS_spec {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s) :
    ∀ (l : List (Word (Child b))) (B : Word (Child b) → Bool)
    (f : Word (Child b) → QStar), (∀ x, InL x T.verts → B x = false → InL x l) →
    BNonempty T B → IsHarmS T s B f (extS T s l B f)
  | [], _, f, hcov, _ => ⟨fun _ _ _ => rfl, fun x hx hb => (hcov x hx hb).elim⟩
  | v :: l, B, f, hcov, hB => by
    cases hBv : B v with
    | true =>
      have e : extS T s (v :: l) B f = extS T s l B f := by
        show (match B v with
          | true => extS T s l B f
          | false => _) = _
        rw [hBv]
      rw [e]
      refine extS_spec hs l B f (fun x hx hb => ?_) hB
      cases hcov x hx hb with
      | inl h => rw [h, hBv] at hb; exact nomatch hb
      | inr h => exact h
    | false =>
      have e : extS T s (v :: l) B f = extS T s l (addB B v) (upd f v (-(actS T s (extS T s l
          (addB B v) (upd f v 𝟘)) v * inv (actS T s (extS T s l (addB B v) (pt v)) v)))) := by
        show (match B v with
          | true => _
          | false => _) = _
        rw [hBv]
      rw [e]
      have hB' := bnonempty_addB hB v
      have hcov' : ∀ x, InL x T.verts → addB B v x = false → InL x l := fun x hx hb => by
        match decEq x v with
        | isTrue ex => rw [ex, addB_self] at hb; exact nomatch hb
        | isFalse ne =>
          rw [addB_ne B ne] at hb
          cases hcov x hx hb with
          | inl h => exact absurd h ne
          | inr h => exact h
      have IH := fun g => extS_spec hs l (addB B v) g hcov' hB'
      have hG := IH (upd f v (-(actS T s (extS T s l (addB B v) (upd f v 𝟘)) v *
          inv (actS T s (extS T s l (addB B v) (pt v)) v))))
      refine ⟨fun x hx hb => ?_, fun x hx hb => ?_⟩
      · have hxv : x ≠ v := fun ex => by rw [ex, hBv] at hb; exact nomatch hb
        rw [hG.1 x hx (addB_of v hb), upd_ne f _ hxv]
      · match decEq x v with
        | isFalse ne => exact hG.2 x hx (by rw [addB_ne B ne]; exact hb)
        | isTrue ex =>
          rw [ex] at hx ⊢
          obtain ⟨g, hg, hgB⟩ := hB
          have hgv : g ≠ v := fun eg => by rw [eg, hBv] at hgB; exact nomatch hgB
          have hpos := pivotS_pos hs hx (addB_self B v) hg (addB_of v hgB) hgv (IH (pt v))
          rw [actS_congr T s (harmS_affine hs hB' (IH (upd f v 𝟘)) (IH (pt v)) hG),
            actS_add, actS_smul, neg_mul, mul_assoc, inv_mul_self (ne_zero_of_pos hpos), mul_one,
            add_neg_cancel]

/-- **The shunted harmonic extension.** -/
def harmS (T : FTree b) (s : Word (Child b) → QStar) (B : Word (Child b) → Bool)
    (f : Word (Child b) → QStar) : Word (Child b) → QStar :=
  extS T s T.verts B f

theorem harmS_spec {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B) (f : Word (Child b) → QStar) :
    IsHarmS T s B f (harmS T s B f) :=
  extS_spec hs T.verts B f (fun _ hx _ => hx) hB

theorem harmS_eq {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f U : Word (Child b) → QStar} (hU : IsHarmS T s B f U) :
    ∀ x, InL x T.verts → harmS T s B f x = U x :=
  harmS_unique hs hB (harmS_spec hs hB f) hU

theorem harmS_of_data_zero {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f : Word (Child b) → QStar} (hf : ∀ x, InL x T.verts → B x = true → f x = 𝟘) :
    ∀ x, InL x T.verts → harmS T s B f x = 𝟘 :=
  harmS_eq hs hB (U := fun _ => 𝟘) ⟨fun x hx hb => (hf x hx hb).symm, fun x _ _ => actS_zero T s x⟩

theorem harmS_congr_data {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f f' : Word (Child b) → QStar} (h : ∀ x, InL x T.verts → B x = true → f x = f' x) :
    ∀ x, InL x T.verts → harmS T s B f x = harmS T s B f' x :=
  harmS_eq hs hB ⟨fun x hx hb => ((harmS_spec hs hB f').1 x hx hb).trans (h x hx hb).symm,
    (harmS_spec hs hB f').2⟩

theorem harmS_congr_B {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B B' : Word (Child b) → Bool} (hB : BNonempty T B)
    (h : ∀ x, InL x T.verts → B x = B' x) (f : Word (Child b) → QStar) :
    ∀ x, InL x T.verts → harmS T s B f x = harmS T s B' f x := by
  have hB' : BNonempty T B' := match hB with | ⟨g, hg, hgB⟩ => ⟨g, hg, (h g hg).symm.trans hgB⟩
  exact harmS_eq hs hB ⟨fun x hx hb => (harmS_spec hs hB' f).1 x hx ((h x hx).symm.trans hb),
    fun x hx hb => (harmS_spec hs hB' f).2 x hx ((h x hx).symm.trans hb)⟩

/-- Energy of a sum, for the shunted form. -/
theorem energyS_add (T : FTree b) (s : Word (Child b) → QStar) (U W : Word (Child b) → QStar) :
    energyS T s (fun y => U y + W y) =
      energyS T s U + (𝟙 + 𝟙) * ebilS T s U W + energyS T s W := by
  unfold energyS ebilS
  have h1 := energyT_add T U W
  unfold energyT at h1
  rw [h1, sumL_congr (g := fun x => s x * (U x * U x) + (𝟙 + 𝟙) * (s x * (U x * W x)) +
    s x * (W x * W x)) (fun x _ => by
      show s x * ((U x + W x) * (U x + W x)) = _
      rw [add_mul_self, left_distrib, left_distrib, mul_left_comm (s x) (𝟙 + 𝟙)]),
    sumL_add, sumL_add, sumL_mul_left, left_distrib]
  have k : ∀ a b' c d e f' : QStar, a + b' + c + (d + e + f') = a + d + (b' + e) + (c + f') :=
    fun a b' c d e f' => by rw [add_add_add_comm (a + b') c (d + e) f', add_add_add_comm a b' d e]
  exact k _ _ _ _ _ _

/-- **Energy splitting**: for a shunted-harmonic `U` and any `W` with the same terminal values,
`E_s(W) = E_s(U) + E_s(W − U)`. -/
theorem harmS_energy_split {T : FTree b} {s : Word (Child b) → QStar}
    {B : Word (Child b) → Bool} {f U : Word (Child b) → QStar} (hU : IsHarmS T s B f U)
    (W : Word (Child b) → QStar) (hW : ∀ x, InL x T.verts → B x = true → W x = f x) :
    energyS T s W = energyS T s U + energyS T s (fun y => W y + -U y) := by
  have hcross : ebilS T s U (fun y => W y + -U y) = 𝟘 := by
    rw [ebilS_comm, ← greenS]
    refine sumL_eq_zero fun x hx => ?_
    cases hb : B x with
    | true =>
      show (W x + -U x) * actS T s U x = 𝟘
      rw [hW x hx hb, hU.1 x hx hb, add_neg_cancel, zero_mul]
    | false => exact (congrArg _ (hU.2 x hx hb)).trans (mul_zero _)
  have e : energyS T s W = energyS T s (fun y => U y + (W y + -U y)) := by
    unfold energyS ebilS
    have k : ∀ y, U y + (W y + -U y) = W y := fun y => by
      rw [add_left_comm, add_neg_cancel, add_zero]
    have e1 : (fun y => U y + (W y + -U y)) = W := funext k
    rw [e1]
  rw [e, energyS_add, hcross, mul_zero, add_zero]

/-- **Dirichlet principle** for the shunted energy. -/
theorem harmS_energy_min {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f W : Word (Child b) → QStar) (hW : ∀ x, InL x T.verts → B x = true → W x = f x) :
    energyS T s (harmS T s B f) ≤ energyS T s W := by
  rw [harmS_energy_split (harmS_spec hs hB f) W hW]
  have h2 := add_le_add_left (energyS T s (harmS T s B f)) (energyS_nonneg hs (fun y => W y + -harmS T s B f y))
  rw [add_zero] at h2
  exact h2

/-! ## The shunted DtN response -/

/-- **The shunted DtN response**: the currents (including shunt currents) of the extension. -/
def dtnS (T : FTree b) (s : Word (Child b) → QStar) (B : Word (Child b) → Bool)
    (f : Word (Child b) → QStar) (x : Word (Child b)) : QStar :=
  actS T s (harmS T s B f) x

/-- Its matrix on the ambient carrier. -/
def dtnMatS (T : FTree b) (s : Word (Child b) → QStar) (B : Word (Child b) → Bool)
    (x y : Word (Child b)) : QStar :=
  dtnS T s B (pt y) x

theorem dtnS_eq_of_harm {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f U : Word (Child b) → QStar} (hU : IsHarmS T s B f U) (x : Word (Child b)) :
    dtnS T s B f x = actS T s U x :=
  actS_congr T s (harmS_eq hs hB hU) x

theorem dtnS_int {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) {x : Word (Child b)} (hx : InL x T.verts) (hb : B x = false) :
    dtnS T s B f x = 𝟘 :=
  (harmS_spec hs hB f).2 x hx hb

theorem dtnMatS_row_zero {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {x : Word (Child b)} (hx : InL x T.verts → B x = false) (y : Word (Child b)) :
    dtnMatS T s B x y = 𝟘 := by
  cases hm : memB x T.verts with
  | true => exact dtnS_int hs hB _ ((memB_iff _ _).mp hm) (hx ((memB_iff _ _).mp hm))
  | false => exact actS_out T s _ ((memB_false_iff _ _).mp hm)

theorem dtnMatS_col_zero {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {y : Word (Child b)} (hy : InL y T.verts → B y = false) (x : Word (Child b)) :
    dtnMatS T s B x y = 𝟘 := by
  unfold dtnMatS dtnS
  rw [actS_congr T s (harmS_of_data_zero hs hB (f := pt y) (fun z hz hb => pt_ne (fun e => by
    rw [e] at hz hb
    rw [hy hz] at hb
    exact nomatch hb)))]
  exact actS_zero T s x

/-- **Matrix representation** of the shunted response. -/
theorem dtnS_repr {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) (x : Word (Child b)) :
    dtnS T s B f x = sumL T.verts (fun y => ind (B y) * (f y * dtnMatS T s B x y)) := by
  have hW : IsHarmS T s B f
      (fun z => sumL T.verts (fun y => ind (B y) * (f y * harmS T s B (pt y) z))) := by
    refine ⟨fun z hz hb => ?_, fun z hz hb => ?_⟩
    · show sumL T.verts (fun y => ind (B y) * (f y * harmS T s B (pt y) z)) = f z
      rw [sumL_congr (g := fun y => pt z y * (ind (B y) * f y)) (fun y _ => by
        show ind (B y) * (f y * harmS T s B (pt y) z) = pt z y * (ind (B y) * f y)
        rw [(harmS_spec hs hB (pt y)).1 z hz hb, pt_comm, mul_comm (pt z y), mul_assoc]),
        sumL_pt_mem T.nodup hz, hb, ind_true, one_mul]
    · rw [actS_sumL]
      refine sumL_eq_zero fun y _ => ?_
      rw [actS_smul, actS_smul, (harmS_spec hs hB (pt y)).2 z hz hb, mul_zero, mul_zero]
  rw [dtnS_eq_of_harm hs hB hW, actS_sumL]
  refine sumL_congr fun y _ => ?_
  rw [actS_smul, actS_smul]
  rfl

theorem dtnS_repr' {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) (x : Word (Child b)) :
    dtnS T s B f x = sumL T.verts (fun y => dtnMatS T s B x y * f y) := by
  rw [dtnS_repr hs hB]
  refine sumL_congr fun y _ => ?_
  cases hb : B y with
  | true => rw [ind_true, one_mul, mul_comm]
  | false => rw [ind_false, zero_mul, dtnMatS_col_zero hs hB (fun _ => hb), zero_mul]

/-- Pairing an extended point datum (for any shunt `s'`) with currents vanishing off `B`. -/
theorem pair_harmS_pt {T : FTree b} {s' : Word (Child b) → QStar} (hs' : ShuntNonneg T s')
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {x : Word (Child b)} (hx : InL x T.verts) {J : Word (Child b) → QStar}
    (hJ : ∀ z, InL z T.verts → B z = false → J z = 𝟘) :
    pairT T (harmS T s' B (pt x)) J = J x := by
  unfold pairT
  rw [sumL_congr (g := fun z => pt x z * J z) (fun z hz => by
    show harmS T s' B (pt x) z * J z = pt x z * J z
    cases hb : B z with
    | true => rw [(harmS_spec hs' hB (pt x)).1 z hz hb]
    | false => rw [hJ z hz hb, mul_zero, mul_zero]), sumL_pt_mem T.nodup hx]

theorem dtnMatS_gram {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {x : Word (Child b)} (hx : InL x T.verts) (y : Word (Child b)) :
    dtnMatS T s B x y = ebilS T s (harmS T s B (pt x)) (harmS T s B (pt y)) := by
  rw [← greenS, pair_harmS_pt hs hB hx (harmS_spec hs hB (pt y)).2]
  rfl

/-- **Symmetry of the shunted DtN matrix.** -/
theorem dtnMatS_symm {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (x y : Word (Child b)) : dtnMatS T s B x y = dtnMatS T s B y x := by
  cases in_cases T B x with
  | inr hx => rw [dtnMatS_row_zero hs hB hx, dtnMatS_col_zero hs hB hx]
  | inl hx =>
    cases in_cases T B y with
    | inr hy => rw [dtnMatS_col_zero hs hB hy, dtnMatS_row_zero hs hB hy]
    | inl hy => rw [dtnMatS_gram hs hB hx.1, dtnMatS_gram hs hB hy.1, ebilS_comm]

/-- **Boundary energy identity**. -/
theorem dtnS_energy {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) :
    sumL T.verts (fun x => ind (B x) * (f x * dtnS T s B f x)) = energyS T s (harmS T s B f) := by
  rw [← pair_self_eq_energyS]
  refine sumL_congr fun x hx => ?_
  cases hb : B x with
  | true =>
    show 𝟙 * (f x * dtnS T s B f x) = harmS T s B f x * actS T s (harmS T s B f) x
    rw [one_mul, (harmS_spec hs hB f).1 x hx hb]
    rfl
  | false =>
    show 𝟘 * (f x * dtnS T s B f x) = harmS T s B f x * actS T s (harmS T s B f) x
    rw [zero_mul, (harmS_spec hs hB f).2 x hx hb, mul_zero]

theorem dtnS_psd {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B) (f : Word (Child b) → QStar) :
    𝟘 ≤ sumL T.verts (fun x => ind (B x) * (f x * dtnS T s B f x)) := by
  rw [dtnS_energy hs hB]
  exact energyS_nonneg hs _

/-- **Strict positivity with a positive shunt**: if some vertex carries a strictly positive shunt,
nonzero terminal data have strictly positive boundary energy (no grounded terminal needed). -/
theorem dtnS_pos_of_shunt {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {v : Word (Child b)} (hv : InL v T.verts) (hsv : 𝟘 < s v)
    {f : Word (Child b) → QStar} {x : Word (Child b)} (hx : InL x T.verts) (hxB : B x = true)
    (hne : f x ≠ 𝟘) : 𝟘 < sumL T.verts (fun z => ind (B z) * (f z * dtnS T s B f z)) := by
  rw [dtnS_energy hs hB]
  refine lt_of_le_of_ne (energyS_nonneg hs _) (fun e => hne ?_)
  obtain ⟨h1, h2⟩ := energyS_eq_zero hs e.symm
  have hv0 : harmS T s B f v = 𝟘 := by
    have h3 := congrArg (fun z => inv (s v) * z) (h2 v hv)
    have h4 : inv (s v) * (s v * (harmS T s B f v * harmS T s B f v)) = inv (s v) * 𝟘 := h3
    rw [← mul_assoc, inv_mul_self (ne_zero_of_pos hsv), one_mul, mul_zero] at h4
    exact eq_zero_of_mul_self_eq_zero h4
  rw [← (harmS_spec hs hB f).1 x hx hxB, eq_of_energy_zero T h1 hx hv, hv0]

/-! ## Schur reduction of the shunted operator -/

theorem dtnS_pivot_pos {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {S S' : Word (Child b) → Bool} {v : Word (Child b)}
    (hv : InL v T.verts) (hSv : S v = true) (hS'v : S' v = false)
    (hSS' : ∀ z, InL z T.verts → z ≠ v → S z = S' z) (hB' : BNonempty T S') :
    𝟘 < dtnMatS T s S v v := by
  obtain ⟨g, hg, hgS'⟩ := hB'
  have hgv : g ≠ v := fun e => by rw [e, hS'v] at hgS'; exact nomatch hgS'
  have hB : BNonempty T S := ⟨v, hv, hSv⟩
  exact pivotS_pos hs hv hSv hg ((hSS' g hg hgv).trans hgS') hgv (harmS_spec hs hB (pt v))

/-- **The semantic Schur step** for the shunted response. -/
theorem dtnS_schur_step {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {S S' : Word (Child b) → Bool} {v : Word (Child b)}
    (hv : InL v T.verts) (hSv : S v = true) (hS'v : S' v = false)
    (hSS' : ∀ z, InL z T.verts → z ≠ v → S z = S' z) (hB' : BNonempty T S') (x y : Word (Child b)) :
    dtnMatS T s S' x y = schurStep (dtnMatS T s S) v x y := by
  have hB : BNonempty T S := ⟨v, hv, hSv⟩
  have hp := ne_zero_of_pos (dtnS_pivot_pos hs hv hSv hS'v hSS' hB')
  unfold schurStep
  cases in_cases T S' y with
  | inr hy =>
    rw [dtnMatS_col_zero hs hB' hy]
    match decEq y v with
    | isTrue e =>
      rw [e, mul_assoc, mul_inv_self hp, mul_one, add_neg_cancel]
    | isFalse ne =>
      have hyS : InL y T.verts → S y = false := fun h => (hSS' y h ne).trans (hy h)
      rw [dtnMatS_col_zero hs hB hyS, dtnMatS_col_zero hs hB hyS, mul_zero, zero_mul, neg_zero,
        add_zero]
  | inl hy =>
    have hyv : y ≠ v := fun e => by rw [e, hS'v] at hy; exact nomatch hy.2
    have hsp := harmS_spec hs hB' (pt y)
    have hU : IsHarmS T s S (harmS T s S' (pt y)) (harmS T s S' (pt y)) :=
      ⟨fun _ _ _ => rfl, fun z hz hb => hsp.2 z hz (by
        have hzv : z ≠ v := fun e => by rw [e, hSv] at hb; exact nomatch hb
        rw [← hSS' z hz hzv]; exact hb)⟩
    have key : ∀ x', actS T s (harmS T s S' (pt y)) x' =
        dtnMatS T s S x' y + harmS T s S' (pt y) v * dtnMatS T s S x' v := by
      intro x'
      rw [← dtnS_eq_of_harm hs hB hU, dtnS_repr hs hB,
        sumL_congr (g := fun z => pt y z * dtnMatS T s S x' z +
          pt v z * (harmS T s S' (pt y) v * dtnMatS T s S x' z)) (fun z hz => by
          show ind (S z) * (harmS T s S' (pt y) z * dtnMatS T s S x' z) =
            pt y z * dtnMatS T s S x' z + pt v z * (harmS T s S' (pt y) v * dtnMatS T s S x' z)
          match decEq z v with
          | isTrue e =>
            rw [e, hSv, ind_true, one_mul, pt_ne hyv.symm, zero_mul, zero_add, pt_self, one_mul]
          | isFalse ne =>
            rw [pt_ne ne, zero_mul, add_zero, hSS' z hz ne]
            cases hb : S' z with
            | true => rw [hsp.1 z hz hb, ind_true, one_mul]
            | false =>
              have hzy : z ≠ y := fun e => by rw [e, hy.2] at hb; exact nomatch hb
              rw [ind_false, zero_mul, pt_ne hzy, zero_mul]),
        sumL_add, sumL_pt_mem T.nodup hy.1, sumL_pt_mem T.nodup hv]
    have h0 : dtnMatS T s S v y + harmS T s S' (pt y) v * dtnMatS T s S v v = 𝟘 := by
      rw [← key v]
      exact hsp.2 v hv hS'v
    have ht := solve_lin hp h0
    show actS T s (harmS T s S' (pt y)) x = _
    rw [key x, ht, neg_mul, mul_comm (dtnMatS T s S v y * inv (dtnMatS T s S v v)), ← mul_assoc]

theorem dtnMatS_congr_B {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B B' : Word (Child b) → Bool} (hB : BNonempty T B)
    (h : ∀ x, InL x T.verts → B x = B' x) (x y : Word (Child b)) :
    dtnMatS T s B x y = dtnMatS T s B' x y :=
  actS_congr T s (harmS_congr_B hs hB h (pt y)) x

/-- **Iterated Schur reduction of shunted responses.** -/
theorem schurSeqS_dtn {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s) :
    ∀ (l : List (Word (Child b))) (B : Word (Child b) → Bool),
    NodupL l → (∀ v, InL v l → InL v T.verts ∧ B v = false) → BNonempty T B →
    ∀ x y, schurSeq (dtnMatS T s (addL B l)) l x y = dtnMatS T s B x y
  | [], B, _, _, hB => fun x y =>
    (dtnMatS_congr_B hs (B := B) hB (fun z _ => by
      show B z = (B z || false)
      cases B z <;> rfl) x y).symm
  | v :: l, B, hnd, hl, hB => by
    obtain ⟨hv, hBv⟩ := hl v (Or.inl rfl)
    have hvl : memB v l = false := memB_false hnd.1
    have hS'v : addL B l v = false := by
      show (B v || memB v l) = false
      rw [hBv, hvl]
      rfl
    have hSv : addL B (v :: l) v = true := by
      show (B v || (decide (v = v) || memB v l)) = true
      rw [decide_eq_true rfl]
      cases B v <;> rfl
    have hSS' : ∀ z, InL z T.verts → z ≠ v → addL B (v :: l) z = addL B l z := fun z _ hz => by
      show (B z || (decide (z = v) || memB z l)) = (B z || memB z l)
      rw [decide_eq_false hz]
      rfl
    have hB' : BNonempty T (addL B l) := match hB with
      | ⟨g, hg, hgB⟩ => ⟨g, hg, by show (B g || memB g l) = true; rw [hgB]; rfl⟩
    intro x y
    show schurSeq (schurStep (dtnMatS T s (addL B (v :: l))) v) l x y = _
    rw [schurSeq_congr l (K' := dtnMatS T s (addL B l))
      (fun x y => (dtnS_schur_step hs hv hSv hS'v hSS' hB' x y).symm)]
    exact schurSeqS_dtn hs l B hnd.2 (fun u hu => hl u (Or.inr hu)) hB x y

/-- **Empty interior**: with every vertex a terminal, the shunted response is `lapS` itself. -/
theorem dtnMatS_full {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hfull : ∀ x, InL x T.verts → B x = true)
    (x y : Word (Child b)) : dtnMatS T s B x y = lapS T s x y := by
  have hB : BNonempty T B := ⟨T.anchor, T.anchor_mem, hfull _ T.anchor_mem⟩
  unfold dtnMatS dtnS
  rw [actS_congr T s (harmS_eq hs hB (U := pt y) ⟨fun _ _ _ => rfl, fun z hz hb => by
    rw [hfull z hz] at hb; exact nomatch hb⟩), actS_eq_sum]
  cases hm : memB y T.verts with
  | true => exact sumL_mul_pt T.nodup ((memB_iff _ _).mp hm) _
  | false =>
    have hy := (memB_false_iff _ _).mp hm
    unfold lapS
    rw [lapT_out_right T x hy, zero_add]
    rw [sumL_eq_zero fun z hz => by rw [pt_ne (a := y) (x := z) (fun e => hy (e ▸ hz)), mul_zero]]
    match decEq x y with
    | isTrue e => rw [e, shD_out T s hy, mul_zero]
    | isFalse ne => rw [pt_ne (fun e => ne e.symm), zero_mul]

/-- **Schur = shunted DtN**: for every valid schedule of interior eliminations, the iterated Schur
complement of `lapS` equals the shunted DtN response. -/
theorem schurS_eq_dtnS {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {l : List (Word (Child b))} (hl : ValidSchedule T B l) (x y : Word (Child b)) :
    schurSeq (lapS T s) l x y = dtnMatS T s B x y := by
  rw [schurSeq_congr l (K' := dtnMatS T s (addL B l))
    (fun x y => (dtnMatS_full hs (addL_full T hl) x y).symm)]
  exact schurSeqS_dtn hs l B hl.1 (fun v hv => (hl.2 v).mp hv) hB x y

/-- **Order independence** of the shunted Schur reduction. -/
theorem schurS_order_independent {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {l₁ l₂ : List (Word (Child b))} (h₁ : ValidSchedule T B l₁) (h₂ : ValidSchedule T B l₂)
    (x y : Word (Child b)) : schurSeq (lapS T s) l₁ x y = schurSeq (lapS T s) l₂ x y := by
  rw [schurS_eq_dtnS hs hB h₁, schurS_eq_dtnS hs hB h₂]

/-- **Every pivot met along a valid schedule is strictly positive** (shunted operator). -/
theorem schurS_pivots_pos {T : FTree b} {s : Word (Child b) → QStar} (hs : ShuntNonneg T s)
    {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {p q : List (Word (Child b))} {v : Word (Child b)} (hl : ValidSchedule T B (appL p (v :: q))) :
    𝟘 < schurSeq (lapS T s) p v v := by
  obtain ⟨hnp, hnm, hdisj⟩ := nodup_appL_parts p (v :: q) hl.1
  have hmem : ∀ u, InL u (appL p (v :: q)) → InL u T.verts ∧ B u = false := fun u hu => (hl.2 u).mp hu
  have hv := hmem v (inL_appL_right p (Or.inl rfl))
  let B' := addL B (v :: q)
  have hfull : ∀ x, InL x T.verts → addL B' p x = true := by
    intro x hx
    show (B x || (decide (x = v) || memB x q) || memB x p) = true
    cases hb : B x with
    | true => rfl
    | false =>
      have hxl := (hl.2 x).mpr ⟨hx, hb⟩
      cases inL_appL_cases p (v :: q) hxl with
      | inl h => rw [memB_true h]; cases (decide (x = v) || memB x q) <;> rfl
      | inr h =>
        cases h with
        | inl e => rw [decide_eq_true e]; rfl
        | inr h => rw [memB_true h]; cases decide (x = v) <;> rfl
  have hB'p : ∀ u, InL u p → InL u T.verts ∧ B' u = false := fun u hu => by
    obtain ⟨h1, h2⟩ := hmem u (inL_appL_left _ hu)
    refine ⟨h1, ?_⟩
    show (B u || memB u (v :: q)) = false
    rw [h2, memB_false (hdisj u hu)]
    rfl
  have hB' : BNonempty T B' := match hB with
    | ⟨g, hg, hgB⟩ => ⟨g, hg, by show (B g || memB g (v :: q)) = true; rw [hgB]; rfl⟩
  rw [schurSeq_congr p (K' := dtnMatS T s (addL B' p)) (fun x y => (dtnMatS_full hs hfull x y).symm),
    schurSeqS_dtn hs p B' hnp hB'p hB']
  have hvq : memB v q = false := memB_false hnm.1
  refine dtnS_pivot_pos hs (S' := addL B q) hv.1 ?_ ?_ (fun z _ hz => ?_) ?_
  · show (B v || (decide (v = v) || memB v q)) = true
    rw [decide_eq_true rfl]
    cases B v <;> rfl
  · show (B v || memB v q) = false
    rw [hv.2, hvq]
    rfl
  · show (B z || (decide (z = v) || memB z q)) = (B z || memB z q)
    rw [decide_eq_false hz]
    rfl
  · exact match hB with
      | ⟨g, hg, hgB⟩ => ⟨g, hg, by show (B g || memB g q) = true; rw [hgB]; rfl⟩

end Shunt

end LocalStar
end
