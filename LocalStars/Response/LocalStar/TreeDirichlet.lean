module

public import LocalStar.TreeLaplacian

@[expose] public section

/-!
# Task 03 — C7–C8. The finite Dirichlet problem and the DtN response of a subtree

`T : FTree b` is a finite addressed subtree; a terminal set is a Boolean predicate
`B : Word (Child b) → Bool` on ambient words; only its values on the vertices of `T` matter.
`BNonempty T B` — some vertex of `T` is a terminal.  The interior is `I = V \ B`.

* `IsHarm T B f U` — `U` agrees with the data `f` at every terminal vertex and satisfies the
  zero-current Kirchhoff equation `(L_T U)(x) = 0` at **every** interior vertex.
* `harm_zero_unique` / `harm_unique` — **uniqueness** (energy argument, nonempty terminal set).
* `pivot_pos` — the grounded-energy pivot lemma: for a harmonic extension `P` of the point data
  `δ_v` (with another terminal present), `(L_T P)(v) = E_T(P) > 0`.
* `ext T l B f` — an explicit constructive solution, by eliminating the interior vertices listed
  in `l` one at a time, solving the single linear Kirchhoff equation at each eliminated vertex
  (pivot `> 0` by `pivot_pos`); `ext_spec` — **existence**.
* `harm T B f` — the harmonic extension (`ext` along the vertex list); `harm_spec`.
* `harm_energy_min` — **Dirichlet principle**: `harm` minimizes the energy among all potentials
  with the same terminal values.
* `dtn T B f = L_T (harm T B f)` — the DtN response (currents of the harmonic extension);
  `dtnMat T B x y = dtn T B δ_y x` — its matrix, on the ambient carrier.
* `dtnMat_out_row` / `dtnMat_int_row` / `dtnMat_out_col` — `dtnMat` vanishes off `B ∩ V`, so it
  **is** its own zero extension; `dtn_repr` — `dtn f = Σ_{y ∈ B∩V} dtnMat(·, y) f(y)`;
  `dtn_terminal_carrier` — the same response on the smaller carrier of an enumeration of `B ∩ V`.
* `dtnMat_symm`, `dtnMat_row_sum`, `dtn_energy` (boundary energy = `E_T(harm f)`), `dtn_psd`,
  `dtn_kernel` (exact constant kernel on the retained carrier `B ∩ V`),
  `dtn_grounded_pos`, `dtnMat_singleton` (singleton terminal set ⇒ zero), `dtnMat_full`
  (`I = ∅` ⇒ `dtnMat = L_T`), `dtnMat_congr_verts` (enumeration invariance).
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace FTree

variable {b : TreeN}

/-- Some vertex of `T` is a terminal. -/
def BNonempty (T : FTree b) (B : Word (Child b) → Bool) : Prop := ∃ x, InL x T.verts ∧ B x = true

/-- `U` is a harmonic extension of the terminal data `f`: it agrees with `f` at the terminal
vertices and carries zero Kirchhoff current at every interior vertex. -/
def IsHarm (T : FTree b) (B : Word (Child b) → Bool) (f U : Word (Child b) → QStar) : Prop :=
  (∀ x, InL x T.verts → B x = true → U x = f x) ∧
    (∀ x, InL x T.verts → B x = false → actT T U x = 𝟘)

/-! ## Uniqueness -/

/-- A potential vanishing at the terminals and current-free at the interior vertices vanishes on
`V` (nonempty terminal set). -/
theorem harm_zero_unique (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {D : Word (Child b) → QStar} (h1 : ∀ x, InL x T.verts → B x = true → D x = 𝟘)
    (h2 : ∀ x, InL x T.verts → B x = false → actT T D x = 𝟘) : ∀ x, InL x T.verts → D x = 𝟘 := by
  have hE : energyT T D = 𝟘 := by
    rw [← pair_self_eq_energy]
    refine sumL_eq_zero fun x hx => ?_
    cases hb : B x with
    | true => rw [h1 x hx hb, zero_mul]
    | false => rw [h2 x hx hb, mul_zero]
  obtain ⟨g, hg, hgB⟩ := hB
  intro x hx
  rw [eq_of_energy_zero T hE hx hg]
  exact h1 g hg hgB

/-- **Uniqueness of the harmonic extension** (nonempty terminal set). -/
theorem harm_unique (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f U U' : Word (Child b) → QStar} (hU : IsHarm T B f U) (hU' : IsHarm T B f U') :
    ∀ x, InL x T.verts → U x = U' x := by
  intro x hx
  apply eq_of_add_neg_eq_zero
  refine harm_zero_unique T hB (D := fun y => U y + -U' y) (fun y hy hb => ?_) (fun y hy hb => ?_) x hx
  · show U y + -U' y = 𝟘
    rw [hU.1 y hy hb, hU'.1 y hy hb, add_neg_cancel]
  · rw [actT_sub, hU.2 y hy hb, hU'.2 y hy hb, add_neg_cancel]

/-! ## The pivot lemma -/

/-- **Grounded-energy pivot lemma.** If `v` is a terminal vertex, some other vertex `g` is also
a terminal, and `P` is harmonic for the point data `δ_v`, then the current at `v` equals the
energy of `P` and is strictly positive. -/
theorem pivot_eq_energy (T : FTree b) {S : Word (Child b) → Bool} {v : Word (Child b)}
    (hv : InL v T.verts) {P : Word (Child b) → QStar} (hP : IsHarm T S (pt v) P) :
    actT T P v = energyT T P := by
  rw [← pair_self_eq_energy]
  unfold pairT
  rw [sumL_congr (g := fun x => pt v x * actT T P x) (fun x hx => by
    show P x * actT T P x = pt v x * actT T P x
    cases hb : S x with
    | true => rw [hP.1 x hx hb]
    | false => rw [hP.2 x hx hb, mul_zero, mul_zero]), sumL_pt_mem T.nodup hv]

theorem pivot_pos (T : FTree b) {S : Word (Child b) → Bool} {v g : Word (Child b)}
    (hv : InL v T.verts) (hvS : S v = true) (hg : InL g T.verts) (hgS : S g = true) (hgv : g ≠ v)
    {P : Word (Child b) → QStar} (hP : IsHarm T S (pt v) P) : 𝟘 < actT T P v := by
  rw [pivot_eq_energy T hv hP]
  refine energyT_grounded_pos T hg (by rw [hP.1 g hg hgS, pt_ne hgv]) hv ?_
  rw [hP.1 v hv hvS, pt_self]
  exact one_ne_zero'

/-! ## Existence: explicit elimination of the interior vertices -/

/-- Add the vertex `v` to the terminal set. -/
def addB (B : Word (Child b) → Bool) (v : Word (Child b)) : Word (Child b) → Bool :=
  fun x => B x || decide (x = v)

/-- Prescribe the value `t` at `v`. -/
def upd (f : Word (Child b) → QStar) (v : Word (Child b)) (t : QStar) : Word (Child b) → QStar :=
  fun x => if x = v then t else f x

theorem upd_self (f : Word (Child b) → QStar) (v : Word (Child b)) (t : QStar) : upd f v t v = t :=
  ite_eq_left rfl

theorem upd_ne (f : Word (Child b) → QStar) {v x : Word (Child b)} (t : QStar) (h : x ≠ v) :
    upd f v t x = f x :=
  ite_eq_right h

theorem addB_self (B : Word (Child b) → Bool) (v : Word (Child b)) : addB B v v = true := by
  unfold addB
  rw [decide_eq_true rfl]
  cases B v <;> rfl

theorem addB_of {B : Word (Child b) → Bool} {x : Word (Child b)} (v : Word (Child b))
    (h : B x = true) : addB B v x = true := by
  unfold addB
  rw [h]
  rfl

theorem addB_ne (B : Word (Child b) → Bool) {v x : Word (Child b)} (h : x ≠ v) :
    addB B v x = B x := by
  unfold addB
  rw [decide_eq_false h]
  cases B x <;> rfl

/-- **Constructive harmonic extension by successive elimination.**  The vertices of `l` that are
not yet terminals are eliminated one at a time: the value at the eliminated vertex `v` is the
unique solution of the single Kirchhoff equation at `v`, the remaining problem having `v` as an
additional terminal.  The coefficient `d` is the pivot; it is `> 0` by `pivot_pos`. -/
def ext (T : FTree b) : List (Word (Child b)) → (Word (Child b) → Bool) →
    (Word (Child b) → QStar) → Word (Child b) → QStar
  | [], _, f => f
  | v :: l, B, f =>
    match B v with
    | true => ext T l B f
    | false =>
      ext T l (addB B v) (upd f v (-(actT T (ext T l (addB B v) (upd f v 𝟘)) v *
        inv (actT T (ext T l (addB B v) (pt v)) v))))

theorem bnonempty_addB {T : FTree b} {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (v : Word (Child b)) : BNonempty T (addB B v) :=
  match hB with
  | ⟨g, hg, hgB⟩ => ⟨g, hg, addB_of v hgB⟩

/-- Affine dependence of the extension on the value prescribed at a new terminal. -/
theorem harm_affine (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {v : Word (Child b)} {f G0 P Gt : Word (Child b) → QStar} {t : QStar}
    (h0 : IsHarm T B (upd f v 𝟘) G0) (hP : IsHarm T B (pt v) P) (ht : IsHarm T B (upd f v t) Gt) :
    ∀ x, InL x T.verts → Gt x = G0 x + t * P x := by
  refine harm_unique T hB ht ⟨fun x hx hb => ?_, fun x hx hb => ?_⟩
  · show G0 x + t * P x = upd f v t x
    rw [h0.1 x hx hb, hP.1 x hx hb]
    match decEq x v with
    | isTrue e => rw [e, upd_self, upd_self, pt_self, zero_add, mul_one]
    | isFalse ne => rw [upd_ne f t ne, upd_ne f 𝟘 ne, pt_ne ne, mul_zero, add_zero]
  · rw [actT_add, actT_smul, h0.2 x hx hb, hP.2 x hx hb, mul_zero, add_zero]

/-- **Existence of the harmonic extension**, for any list `l` containing every interior vertex. -/
theorem ext_spec (T : FTree b) : ∀ (l : List (Word (Child b))) (B : Word (Child b) → Bool)
    (f : Word (Child b) → QStar), (∀ x, InL x T.verts → B x = false → InL x l) →
    BNonempty T B → IsHarm T B f (ext T l B f)
  | [], _, f, hcov, _ => ⟨fun _ _ _ => rfl, fun x hx hb => (hcov x hx hb).elim⟩
  | v :: l, B, f, hcov, hB => by
    cases hBv : B v with
    | true =>
      have e : ext T (v :: l) B f = ext T l B f := by
        show (match B v with
          | true => ext T l B f
          | false => _) = _
        rw [hBv]
      rw [e]
      refine ext_spec T l B f (fun x hx hb => ?_) hB
      cases hcov x hx hb with
      | inl h => rw [h, hBv] at hb; exact nomatch hb
      | inr h => exact h
    | false =>
      have e : ext T (v :: l) B f = ext T l (addB B v) (upd f v (-(actT T (ext T l (addB B v)
          (upd f v 𝟘)) v * inv (actT T (ext T l (addB B v) (pt v)) v)))) := by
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
      have IH := fun g => ext_spec T l (addB B v) g hcov' hB'
      have hG := IH (upd f v (-(actT T (ext T l (addB B v) (upd f v 𝟘)) v *
          inv (actT T (ext T l (addB B v) (pt v)) v))))
      refine ⟨fun x hx hb => ?_, fun x hx hb => ?_⟩
      · have hxv : x ≠ v := fun ex => by rw [ex, hBv] at hb; exact nomatch hb
        rw [hG.1 x hx (addB_of v hb), upd_ne f _ hxv]
      · match decEq x v with
        | isFalse ne => exact hG.2 x hx (by rw [addB_ne B ne]; exact hb)
        | isTrue ex =>
          rw [ex] at hx ⊢
          obtain ⟨g, hg, hgB⟩ := hB
          have hgv : g ≠ v := fun eg => by rw [eg, hBv] at hgB; exact nomatch hgB
          have hpos := pivot_pos T hx (addB_self B v) hg (addB_of v hgB) hgv (IH (pt v))
          rw [actT_congr T (harm_affine T hB' (IH (upd f v 𝟘)) (IH (pt v)) hG),
            actT_add, actT_smul, neg_mul, mul_assoc, inv_mul_self (ne_zero_of_pos hpos), mul_one,
            add_neg_cancel]

/-! ## The harmonic extension and its basic properties -/

/-- **The harmonic extension** of terminal data `f` (the interior vertices are eliminated along
the vertex list; by `harm_unique` the result does not depend on that order). -/
def harm (T : FTree b) (B : Word (Child b) → Bool) (f : Word (Child b) → QStar) :
    Word (Child b) → QStar :=
  ext T T.verts B f

theorem harm_spec (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) : IsHarm T B f (harm T B f) :=
  ext_spec T T.verts B f (fun _ hx _ => hx) hB

theorem harm_eq (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f U : Word (Child b) → QStar} (hU : IsHarm T B f U) : ∀ x, InL x T.verts → harm T B f x = U x :=
  harm_unique T hB (harm_spec T hB f) hU

/-- Terminal data vanishing on `B ∩ V` has the zero extension. -/
theorem harm_of_data_zero (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f : Word (Child b) → QStar} (hf : ∀ x, InL x T.verts → B x = true → f x = 𝟘) :
    ∀ x, InL x T.verts → harm T B f x = 𝟘 :=
  harm_eq T hB (U := fun _ => 𝟘) ⟨fun x hx hb => (hf x hx hb).symm, fun x _ _ => actT_const T 𝟘 x⟩

/-- The extension only depends on the data at the terminal vertices. -/
theorem harm_congr_data (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f f' : Word (Child b) → QStar} (h : ∀ x, InL x T.verts → B x = true → f x = f' x) :
    ∀ x, InL x T.verts → harm T B f x = harm T B f' x :=
  harm_eq T hB ⟨fun x hx hb => ((harm_spec T hB f').1 x hx hb).trans (h x hx hb).symm,
    (harm_spec T hB f').2⟩

/-- The extension only depends on the terminal set through its trace on `V`. -/
theorem harm_congr_B (T : FTree b) {B B' : Word (Child b) → Bool} (hB : BNonempty T B)
    (h : ∀ x, InL x T.verts → B x = B' x) (f : Word (Child b) → QStar) :
    ∀ x, InL x T.verts → harm T B f x = harm T B' f x := by
  have hB' : BNonempty T B' := match hB with | ⟨g, hg, hgB⟩ => ⟨g, hg, (h g hg).symm.trans hgB⟩
  exact harm_eq T hB ⟨fun x hx hb => (harm_spec T hB' f).1 x hx ((h x hx).symm.trans hb),
    fun x hx hb => (harm_spec T hB' f).2 x hx ((h x hx).symm.trans hb)⟩

/-- Constant terminal data extend to the constant. -/
theorem harm_const (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f : Word (Child b) → QStar} {t : QStar} (h : ∀ x, InL x T.verts → B x = true → f x = t) :
    ∀ x, InL x T.verts → harm T B f x = t :=
  harm_eq T hB (U := fun _ => t) ⟨fun x hx hb => (h x hx hb).symm, fun x _ _ => actT_const T t x⟩

/-- **Dirichlet principle**: the harmonic extension minimizes the energy among all potentials
with the same terminal values. -/
theorem harm_energy_min (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f U : Word (Child b) → QStar) (hU : ∀ x, InL x T.verts → B x = true → U x = f x) :
    energyT T (harm T B f) ≤ energyT T U := by
  have hs := harm_spec T hB f
  have hcross : ebilT T (harm T B f) (fun y => U y + -harm T B f y) = 𝟘 := by
    rw [ebilT_comm, ← green]
    refine sumL_eq_zero fun x hx => ?_
    cases hb : B x with
    | true =>
      show (U x + -harm T B f x) * actT T (harm T B f) x = 𝟘
      rw [hU x hx hb, hs.1 x hx hb, add_neg_cancel, zero_mul]
    | false => exact (congrArg _ (hs.2 x hx hb)).trans (mul_zero _)
  have k : ∀ a u : QStar, a + (u + -a) = u := fun a u => by
    rw [add_left_comm, add_neg_cancel, add_zero]
  have e : energyT T U = energyT T (fun y => harm T B f y + (U y + -harm T B f y)) :=
    sumL_congr fun e _ => by
      have hd : dE e (fun y => harm T B f y + (U y + -harm T B f y)) = dE e U := by
        show harm T B f e.child + (U e.child + -harm T B f e.child) +
          -(harm T B f e.parent + (U e.parent + -harm T B f e.parent)) = U e.child + -U e.parent
        rw [k, k]
      show dE e U * dE e U = dE e (fun y => harm T B f y + (U y + -harm T B f y)) *
        dE e (fun y => harm T B f y + (U y + -harm T B f y))
      rw [hd]
  rw [e, energyT_add, hcross, mul_zero, add_zero]
  have h2 := add_le_add_left (energyT T (harm T B f)) (energyT_nonneg T (fun y => U y + -harm T B f y))
  rw [add_zero] at h2
  exact h2

/-! ## The DtN response -/

/-- **The DtN response**: the Kirchhoff currents of the harmonic extension. -/
def dtn (T : FTree b) (B : Word (Child b) → Bool) (f : Word (Child b) → QStar) (x : Word (Child b)) :
    QStar :=
  actT T (harm T B f) x

/-- **The DtN matrix** on the ambient carrier: column `y` is the response to the point data `δ_y`. -/
def dtnMat (T : FTree b) (B : Word (Child b) → Bool) (x y : Word (Child b)) : QStar :=
  dtn T B (pt y) x

theorem dtn_eq_of_harm (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f U : Word (Child b) → QStar} (hU : IsHarm T B f U) (x : Word (Child b)) :
    dtn T B f x = actT T U x :=
  actT_congr T (harm_eq T hB hU) x

theorem dtn_int (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) {x : Word (Child b)} (hx : InL x T.verts) (hb : B x = false) :
    dtn T B f x = 𝟘 :=
  (harm_spec T hB f).2 x hx hb

theorem dtn_out (T : FTree b) (B : Word (Child b) → Bool) (f : Word (Child b) → QStar)
    {x : Word (Child b)} (hx : ¬ InL x T.verts) : dtn T B f x = 𝟘 :=
  actT_out T _ hx

theorem dtn_congr_data (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f f' : Word (Child b) → QStar} (h : ∀ x, InL x T.verts → B x = true → f x = f' x)
    (x : Word (Child b)) : dtn T B f x = dtn T B f' x :=
  actT_congr T (harm_congr_data T hB h) x

/-- Rows of `dtnMat` off the terminal vertices vanish. -/
theorem dtnMat_row_zero (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {x : Word (Child b)} (hx : InL x T.verts → B x = false) (y : Word (Child b)) :
    dtnMat T B x y = 𝟘 := by
  cases hm : memB x T.verts with
  | true => exact dtn_int T hB _ ((memB_iff _ _).mp hm) (hx ((memB_iff _ _).mp hm))
  | false => exact dtn_out T B _ ((memB_false_iff _ _).mp hm)

/-- Columns of `dtnMat` off the terminal vertices vanish. -/
theorem dtnMat_col_zero (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {y : Word (Child b)} (hy : InL y T.verts → B y = false) (x : Word (Child b)) :
    dtnMat T B x y = 𝟘 := by
  unfold dtnMat dtn
  rw [actT_congr T (harm_of_data_zero T hB (f := pt y) (fun z hz hb => pt_ne (fun e => by
    rw [e] at hz hb
    rw [hy hz] at hb
    exact nomatch hb)))]
  exact actT_const T 𝟘 x

/-- **Matrix representation**: `dtn f (x) = Σ_{y ∈ B ∩ V} dtnMat(x, y) f(y)`. -/
theorem dtn_repr (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) (x : Word (Child b)) :
    dtn T B f x = sumL T.verts (fun y => ind (B y) * (f y * dtnMat T B x y)) := by
  have hW : IsHarm T B f (fun z => sumL T.verts (fun y => ind (B y) * (f y * harm T B (pt y) z))) := by
    refine ⟨fun z hz hb => ?_, fun z hz hb => ?_⟩
    · show sumL T.verts (fun y => ind (B y) * (f y * harm T B (pt y) z)) = f z
      rw [sumL_congr (g := fun y => pt z y * (ind (B y) * f y)) (fun y _ => by
        show ind (B y) * (f y * harm T B (pt y) z) = pt z y * (ind (B y) * f y)
        rw [(harm_spec T hB (pt y)).1 z hz hb, pt_comm, mul_comm (pt z y), mul_assoc]),
        sumL_pt_mem T.nodup hz, hb, ind_true, one_mul]
    · rw [actT_sumL]
      refine sumL_eq_zero fun y _ => ?_
      rw [actT_smul, actT_smul, (harm_spec T hB (pt y)).2 z hz hb, mul_zero, mul_zero]
  rw [dtn_eq_of_harm T hB hW, actT_sumL]
  refine sumL_congr fun y _ => ?_
  rw [actT_smul, actT_smul]
  rfl

/-- The same representation without the indicator (the zero columns do the selection). -/
theorem dtn_repr' (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) (x : Word (Child b)) :
    dtn T B f x = sumL T.verts (fun y => dtnMat T B x y * f y) := by
  rw [dtn_repr T hB]
  refine sumL_congr fun y _ => ?_
  cases hb : B y with
  | true => rw [ind_true, one_mul, mul_comm]
  | false => rw [ind_false, zero_mul, dtnMat_col_zero T hB (fun _ => hb), zero_mul]

/-- **Comparison with the terminal carrier**: on any duplicate-free enumeration `Bl` of the
terminal vertices `B ∩ V`, the zero-extended matrix acts as the DtN operator of the smaller
carrier. -/
theorem dtn_terminal_carrier (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {Bl : List (Word (Child b))} (hBl : NodupL Bl) (hmem : ∀ y, InL y Bl ↔ InL y T.verts ∧ B y = true)
    (f : Word (Child b) → QStar) (x : Word (Child b)) :
    dtn T B f x = sumL Bl (fun y => dtnMat T B x y * f y) := by
  rw [dtn_repr' T hB]
  refine (sumL_sub_carrier hBl T.nodup (fun y hy => ((hmem y).mp hy).1) (fun y hy hn => ?_)).symm
  have hb : B y = false := by
    cases e : B y with
    | false => rfl
    | true => exact absurd ((hmem y).mpr ⟨hy, e⟩) hn
  rw [dtnMat_col_zero T hB (fun _ => hb), zero_mul]

/-- Pairing the extension of a point datum with the currents of a harmonic potential. -/
theorem pair_harm_pt (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {x : Word (Child b)} (hx : InL x T.verts) {U : Word (Child b) → QStar}
    (hU : ∀ z, InL z T.verts → B z = false → actT T U z = 𝟘) :
    pairT T (harm T B (pt x)) (actT T U) = actT T U x := by
  unfold pairT
  rw [sumL_congr (g := fun z => pt x z * actT T U z) (fun z hz => by
    show harm T B (pt x) z * actT T U z = pt x z * actT T U z
    cases hb : B z with
    | true => rw [(harm_spec T hB (pt x)).1 z hz hb]
    | false => rw [hU z hz hb, mul_zero, mul_zero]), sumL_pt_mem T.nodup hx]

/-- Entries of the DtN matrix are energy inner products of extended point data. -/
theorem dtnMat_gram (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {x : Word (Child b)} (hx : InL x T.verts) (y : Word (Child b)) :
    dtnMat T B x y = ebilT T (harm T B (pt x)) (harm T B (pt y)) := by
  rw [← green, pair_harm_pt T hB hx (harm_spec T hB (pt y)).2]
  rfl

theorem in_cases (T : FTree b) (B : Word (Child b) → Bool) (x : Word (Child b)) :
    (InL x T.verts ∧ B x = true) ∨ (InL x T.verts → B x = false) := by
  cases hm : memB x T.verts with
  | false => exact Or.inr (fun h => absurd h ((memB_false_iff _ _).mp hm))
  | true =>
    cases hb : B x with
    | true => exact Or.inl ⟨(memB_iff _ _).mp hm, rfl⟩
    | false => exact Or.inr (fun _ => rfl)

/-- **Symmetry of the DtN matrix.** -/
theorem dtnMat_symm (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (x y : Word (Child b)) : dtnMat T B x y = dtnMat T B y x := by
  cases in_cases T B x with
  | inr hx => rw [dtnMat_row_zero T hB hx, dtnMat_col_zero T hB hx]
  | inl hx =>
    cases in_cases T B y with
    | inr hy => rw [dtnMat_col_zero T hB hy, dtnMat_row_zero T hB hy]
    | inl hy => rw [dtnMat_gram T hB hx.1, dtnMat_gram T hB hy.1, ebilT_comm]

/-- **Zero row sums** (over `V`, equivalently over the terminal vertices). -/
theorem dtnMat_row_sum (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (x : Word (Child b)) : sumL T.verts (fun y => dtnMat T B x y) = 𝟘 := by
  have h := dtn_repr' T hB (fun _ => 𝟙) x
  rw [sumL_congr (g := fun y => dtnMat T B x y * 𝟙) (fun y _ => (mul_one _).symm), ← h]
  unfold dtn
  rw [actT_congr T (harm_const T hB (f := fun _ => 𝟙) (fun _ _ _ => rfl))]
  exact actT_const T 𝟙 x

/-- **Boundary energy identity**: `Σ_{x ∈ B ∩ V} f(x) (Λ_B f)(x) = E_T(harm f)`. -/
theorem dtn_energy (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) :
    sumL T.verts (fun x => ind (B x) * (f x * dtn T B f x)) = energyT T (harm T B f) := by
  rw [← pair_self_eq_energy]
  refine sumL_congr fun x hx => ?_
  cases hb : B x with
  | true =>
    show 𝟙 * (f x * dtn T B f x) = harm T B f x * actT T (harm T B f) x
    rw [one_mul, (harm_spec T hB f).1 x hx hb]
    rfl
  | false =>
    show 𝟘 * (f x * dtn T B f x) = harm T B f x * actT T (harm T B f) x
    rw [zero_mul, (harm_spec T hB f).2 x hx hb, mul_zero]

/-- **Positive semidefiniteness** of the DtN response. -/
theorem dtn_psd (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) : 𝟘 ≤ sumL T.verts (fun x => ind (B x) * (f x * dtn T B f x)) := by
  rw [dtn_energy T hB]
  exact energyT_nonneg T _

/-- **Exact constant kernel on the retained carrier `B ∩ V`**: the response vanishes at every
terminal iff the data are constant on the terminal vertices. -/
theorem dtn_kernel (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    (f : Word (Child b) → QStar) :
    (∀ x, InL x T.verts → B x = true → dtn T B f x = 𝟘) ↔
      (∀ x y, InL x T.verts → B x = true → InL y T.verts → B y = true → f x = f y) := by
  constructor
  · intro h x y hx hxB hy hyB
    have hE : energyT T (harm T B f) = 𝟘 := by
      rw [← dtn_energy T hB]
      refine sumL_eq_zero fun z hz => ?_
      cases hb : B z with
      | true => rw [h z hz hb, mul_zero, mul_zero]
      | false => rw [ind_false, zero_mul]
    rw [← (harm_spec T hB f).1 x hx hxB, ← (harm_spec T hB f).1 y hy hyB]
    exact eq_of_energy_zero T hE hx hy
  · intro h x _ _
    obtain ⟨g, hg, hgB⟩ := hB
    unfold dtn
    rw [actT_congr T (harm_const T ⟨g, hg, hgB⟩ (t := f g) (fun z hz hb => h z g hz hb hg hgB))]
    exact actT_const T _ x

/-- **Grounded positive definiteness**: with a grounded terminal `g` (`f g = 0`) and data nonzero
at some terminal, the boundary energy is strictly positive. -/
theorem dtn_grounded_pos (T : FTree b) {B : Word (Child b) → Bool} (hB : BNonempty T B)
    {f : Word (Child b) → QStar} {g x : Word (Child b)} (hg : InL g T.verts) (hgB : B g = true)
    (hf : f g = 𝟘) (hx : InL x T.verts) (hxB : B x = true) (hne : f x ≠ 𝟘) :
    𝟘 < sumL T.verts (fun z => ind (B z) * (f z * dtn T B f z)) := by
  rw [dtn_energy T hB]
  refine energyT_grounded_pos T hg ?_ hx ?_
  · rw [(harm_spec T hB f).1 g hg hgB, hf]
  · rw [(harm_spec T hB f).1 x hx hxB]
    exact hne

/-- **Singleton terminal set**: the DtN matrix is zero. -/
theorem dtnMat_singleton (T : FTree b) {B : Word (Child b) → Bool} {p : Word (Child b)}
    (hp : InL p T.verts) (hpB : B p = true) (honly : ∀ x, InL x T.verts → B x = true → x = p)
    (x y : Word (Child b)) : dtnMat T B x y = 𝟘 := by
  have hB : BNonempty T B := ⟨p, hp, hpB⟩
  have hpp : dtnMat T B p p = 𝟘 := by
    have h := dtnMat_row_sum T hB p
    rw [sumL_congr (g := fun y => pt p y * dtnMat T B p p) (fun y hy => by
      show dtnMat T B p y = pt p y * dtnMat T B p p
      match decEq y p with
      | isTrue e => rw [e, pt_self, one_mul]
      | isFalse ne =>
        rw [pt_ne ne, zero_mul]
        refine dtnMat_col_zero T hB (fun _ => ?_) p
        cases hb : B y with
        | false => rfl
        | true => exact absurd (honly y hy hb) ne), sumL_pt_mem T.nodup hp] at h
    exact h
  cases in_cases T B x with
  | inr hx => exact dtnMat_row_zero T hB hx y
  | inl hx =>
    cases in_cases T B y with
    | inr hy => exact dtnMat_col_zero T hB hy x
    | inl hy => rw [honly x hx.1 hx.2, honly y hy.1 hy.2]; exact hpp

/-- **Empty interior**: when every vertex is a terminal, the DtN matrix is the Kirchhoff
operator itself. -/
theorem dtnMat_full (T : FTree b) {B : Word (Child b) → Bool} (hfull : ∀ x, InL x T.verts → B x = true)
    (x y : Word (Child b)) : dtnMat T B x y = lapT T x y := by
  have hB : BNonempty T B := ⟨T.anchor, T.anchor_mem, hfull _ T.anchor_mem⟩
  unfold dtnMat dtn
  rw [actT_congr T (harm_eq T hB (U := pt y) ⟨fun _ _ _ => rfl, fun z hz hb => by
    rw [hfull z hz] at hb; exact nomatch hb⟩)]
  cases hm : memB y T.verts with
  | true => exact actT_pt T ((memB_iff _ _).mp hm) x
  | false =>
    have hy := (memB_false_iff _ _).mp hm
    rw [lapT_out_right T x hy]
    exact sumL_eq_zero fun z hz => by rw [pt_ne (a := y) (x := z) (fun e => hy (e ▸ hz)), mul_zero]

/-- **Enumeration invariance** of the DtN matrix: two enumerations of the same addressed vertex
set give the same response. -/
theorem dtnMat_congr_verts {T T' : FTree b} (h : ∀ x, InL x T.verts ↔ InL x T'.verts)
    {B : Word (Child b) → Bool} (hB : BNonempty T B) (x y : Word (Child b)) :
    dtnMat T B x y = dtnMat T' B x y := by
  have hB' : BNonempty T' B := match hB with | ⟨g, hg, hgB⟩ => ⟨g, (h g).mp hg, hgB⟩
  have hs := harm_spec T' hB' (pt y)
  have hU : IsHarm T B (pt y) (harm T' B (pt y)) :=
    ⟨fun z hz hb => hs.1 z ((h z).mp hz) hb, fun z hz hb => by
      rw [actT_congr_verts h]; exact hs.2 z ((h z).mp hz) hb⟩
  unfold dtnMat
  rw [dtn_eq_of_harm T hB hU, actT_congr_verts h]
  rfl

/-- The DtN matrix only depends on the terminal set through its trace on `V`. -/
theorem dtnMat_congr_B (T : FTree b) {B B' : Word (Child b) → Bool} (hB : BNonempty T B)
    (h : ∀ x, InL x T.verts → B x = B' x) (x y : Word (Child b)) :
    dtnMat T B x y = dtnMat T B' x y :=
  actT_congr T (harm_congr_B T hB h (pt y)) x

end FTree

end LocalStar
end
