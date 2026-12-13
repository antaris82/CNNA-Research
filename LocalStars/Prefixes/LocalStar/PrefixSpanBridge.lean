module

public import LocalStar.ScalarFreePrefix
public import LocalStar.GlobalAlgebraReconstruction

@[expose] public section

/-!
# Task 26 — the bridge from the scalar-free carrier to the global operators

The scalar-free source `PrefixPartial b` (module `ScalarFreePrefix`, no scalar dependency) is
represented in the existing `QStar`-linear operator carrier `GEnd b` by

`rho zero = GEnd.zero`, `rho (pair u v) = pwb u v = S_u ∘ R_v`.

* R1–R3: `rho_zero`, `rho_one`, `rho_mul` (multiplication preservation up to `GEnd.Eqv`; the
  Task 25 composition laws `pwb_mul_ext`, `pwb_mul_ret`, `pwb_mul_incomp` are reused).
* R4: `rho_faithful`; R5: `rho_point` (point potentials are moved exactly along the scalar-free
  partial action `PrefixPartial.act`); R6: `rho_invP_pair`, `rho_invP_ent` (entrywise transpose).
* Finite `QStar`-linear normal forms `spanOp l = Σ_i a_i · rho (pair u_i v_i)` over an explicit
  list, and the main theorem `primGen_iff_span : PrimGen A ↔ InPrefixSpan A`.
* Corollaries: matrix units, finite-coordinate matrix operators and the global Laplacian lie in the
  span; the span is a proper part of `GEnd b` for every `b` with a child.
* Root defect: `Id − Σ_c rho (pair [c] [c]) = projS [[]] ≠ 0`, hence `Σ_c S_c R_c ≠ Id`.

This is a representation of a scalar-free object inside an already scalar-dependent algebra; it
does not construct `QStar`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

namespace GlobalOp

open Energy FTree GEnd PrefixPartial

variable {b : TreeN}

/-! ## The prefix tests agree -/

/-- The scalar-free prefix test is the established `stripPre`. -/
theorem spre_eq_stripPre : (u x : Word (Child b)) → spre u x = stripPre u x
  | [], _ => rfl
  | _ :: _, [] => rfl
  | a :: u, c :: x => by
    show (if a = c then spre u x else none) = (if a = c then stripPre u x else none)
    rw [spre_eq_stripPre u x]

/-! ## The representation -/

/-- **The representation** `rho : PrefixPartial b → GEnd b`. -/
def rho : PrefixPartial b → GEnd b
  | PrefixPartial.zero => GEnd.zero
  | PrefixPartial.pair u v => pwb u v

/-- `rho (pair u v) = S_u ∘ R_v`. -/
theorem rho_pair (u v : Word (Child b)) :
    rho (PrefixPartial.pair u v) = comp (shiftWord u) (backWord v) := rfl

/-- **R1**. -/
theorem rho_zero : rho (PrefixPartial.zero : PrefixPartial b) = GEnd.zero := rfl

/-- **R2**. -/
theorem rho_one : Eqv (rho (PrefixPartial.one : PrefixPartial b)) id :=
  comp_congr shiftWord_nil backWord_nil

/-- **R3: multiplication preservation** `rho (p q) = rho p ∘ rho q`. -/
theorem rho_mul (p q : PrefixPartial b) : Eqv (rho (mulP p q)) (comp (rho p) (rho q)) := by
  cases p with
  | zero => exact (zero_comp _).symm
  | pair u v =>
    cases q with
    | zero => exact (comp_zero _).symm
    | pair x y =>
      cases hc : pcmp v x with
      | ext z =>
        have hx := pcmp_ext_spec v x z hc
        rw [hx, mulP_ext]
        exact (pwb_mul_ext u v z y).symm
      | ret z =>
        have hv := pcmp_ret_spec v x z hc
        rw [hv, mulP_ret]
        exact (pwb_mul_ret u x z y).symm
      | incomp =>
        rw [mulP_incomp u y (pcmp_incomp_spec v x hc)]
        exact (pwb_mul_incomp u y (pcmp_incomp_spec v x hc)).symm

/-! ## Point action (R5) and faithfulness (R4) -/

/-- The point potential of an optional address (`𝟘` for `none`). -/
def ptOpt : Option (Word (Child b)) → Word (Child b) → QStar
  | none, _ => 𝟘
  | some y, x => pt y x

/-- **R5**: `rho p δ_w = δ_{act p w}` (and `0` when `act p w` is undefined). -/
theorem rho_point (p : PrefixPartial b) (w x : Word (Child b)) :
    ((rho p).app (pointPot w)).fn x = ptOpt (PrefixPartial.act p w) x := by
  cases p with
  | zero => rfl
  | pair u v =>
    show ((shiftWord u).app ((backWord v).app (pointPot w))).fn x =
      ptOpt (Option.map (appL u) (spre v w)) x
    rw [spre_eq_stripPre]
    cases hs : stripPre v w with
    | none =>
      exact ((shiftWord u).congr _ _ (backWord_point_none hs) x).trans ((shiftWord u).map_zero x)
    | some s =>
      rw [eq_of_stripPre v w s hs]
      exact ((shiftWord u).congr _ _ (backWord_point_appL v s) x).trans (shiftWord_point u s x)

/-- R5, domain form: `rho (pair u v) δ_{appL v w} = δ_{appL u w}`. -/
theorem rho_pair_point_appL (u v w : Word (Child b)) :
    FinPot.Eqv ((rho (PrefixPartial.pair u v)).app (pointPot (appL v w))) (pointPot (appL u w)) := fun x => by
  rw [rho_point, act_pair_appL]
  rfl

/-- R5, outside the domain: `rho (pair u v) δ_w = 0` when `w` does not begin with `v`. -/
theorem rho_pair_point_none (u v : Word (Child b)) {w : Word (Child b)} (h : ∀ s, w ≠ appL v s) :
    FinPot.Eqv ((rho (PrefixPartial.pair u v)).app (pointPot w)) FinPot.zero := fun x => by
  rw [rho_point, (act_pair_none u v w).mpr h]
  rfl

theorem ptOpt_injective {o o' : Option (Word (Child b))} (h : ∀ x, ptOpt o x = ptOpt o' x) : o = o' := by
  cases o with
  | none =>
    cases o' with
    | none => rfl
    | some y => exact absurd ((h y).trans (pt_self y)) (fun e => one_ne_zero' e.symm)
  | some y =>
    cases o' with
    | none => exact absurd ((pt_self y).symm.trans (h y)) one_ne_zero'
    | some y' =>
      match decEq y y' with
      | isTrue e => rw [e]
      | isFalse ne => exact absurd ((pt_self y).symm.trans ((h y).trans (pt_ne ne))) one_ne_zero'

/-- **R4: the representation is faithful.** -/
theorem rho_faithful {p q : PrefixPartial b} (h : Eqv (rho p) (rho q)) : p = q :=
  act_faithful fun w => ptOpt_injective fun x =>
    (rho_point p w x).symm.trans ((h _ x).trans (rho_point q w x))

/-- Faithfulness as an equivalence. -/
theorem rho_eqv_iff (p q : PrefixPartial b) : Eqv (rho p) (rho q) ↔ p = q :=
  ⟨rho_faithful, fun h => by rw [h]; exact Eqv.refl _⟩

/-! ## Partial inverse (R6) -/

/-- **R6**: the inverse reverses the forward/backward roles, `rho (pair u v)⁻¹ = S_v ∘ R_u`. -/
theorem rho_invP_pair (u v : Word (Child b)) :
    rho (invP (PrefixPartial.pair u v)) = comp (shiftWord v) (backWord u) := rfl

theorem ptOpt_transpose (p : PrefixPartial b) (x w : Word (Child b)) :
    ptOpt (PrefixPartial.act (invP p) w) x = ptOpt (PrefixPartial.act p x) w := by
  cases h1 : PrefixPartial.act p x with
  | some y =>
    have hy := (act_invP p x y).mpr h1
    match decEq w y with
    | isTrue e => rw [e, hy]; exact (pt_self x).trans (pt_self y).symm
    | isFalse ne =>
      show _ = pt y w
      rw [pt_ne ne]
      cases h2 : PrefixPartial.act (invP p) w with
      | none => rfl
      | some x' =>
        have h3 := (act_invP p x' w).mp h2
        match decEq x x' with
        | isTrue e =>
          rw [← e, h1] at h3
          exact absurd (Option.some.inj h3).symm ne
        | isFalse ne' => exact pt_ne ne'
  | none =>
    cases h2 : PrefixPartial.act (invP p) w with
    | none => rfl
    | some x' =>
      have h3 := (act_invP p x' w).mp h2
      match decEq x x' with
      | isTrue e =>
        rw [← e, h1] at h3
        exact nomatch h3
      | isFalse ne' => exact pt_ne ne'

/-- **R6, entrywise**: the matrix of `rho p⁻¹` is the transpose of the matrix of `rho p`. -/
theorem rho_invP_ent (p : PrefixPartial b) (x w : Word (Child b)) :
    ent (rho (invP p)) x w = ent (rho p) w x := by
  show ((rho (invP p)).app (pointPot w)).fn x = ((rho p).app (pointPot x)).fn w
  rw [rho_point, rho_point]
  exact ptOpt_transpose p x w

/-! ## Finite `QStar`-linear normal forms -/

/-- A normal-form term `(a, (u, v))`, read as `a · rho (pair u v)`. -/
def termOp (t : QStar × (Word (Child b) × Word (Child b))) : GEnd b :=
  smul t.1 (rho (PrefixPartial.pair t.2.1 t.2.2))

/-- **The finite normal form** `Σ_i a_i · rho (pair u_i v_i)` over an explicit list. -/
def spanOp (l : List (QStar × (Word (Child b) × Word (Child b)))) : GEnd b := gsum l termOp

/-- `A` is extensionally a finite `QStar`-linear combination of represented nonzero elements. -/
def InPrefixSpan (A : GEnd b) : Prop := ∃ l : List (QStar × (Word (Child b) × Word (Child b))), Eqv A (spanOp l)

theorem gsum_appL {ι : Type} (l m : List ι) (F : ι → GEnd b) :
    Eqv (gsum (appL l m) F) (add (gsum l F) (gsum m F)) := by
  induction l with
  | nil => exact (zero_add' _).symm
  | cons i l ih =>
    exact (add_congr (Eqv.refl (F i)) ih).trans (add_assoc' _ _ _).symm

theorem smul_zero_gend (a : QStar) : Eqv (smul a (GEnd.zero : GEnd b)) GEnd.zero := fun _ _ => mul_zero _

/-- Terms of `a · rho p` (empty for `p = zero`). -/
def ppTerms (a : QStar) : PrefixPartial b → List (QStar × (Word (Child b) × Word (Child b)))
  | PrefixPartial.zero => []
  | PrefixPartial.pair u v => [(a, (u, v))]

theorem ppTerms_spec (a : QStar) (p : PrefixPartial b) : Eqv (spanOp (ppTerms a p)) (smul a (rho p)) := by
  cases p with
  | zero => exact (smul_zero_gend a).symm
  | pair u v => exact add_zero' _

/-- Scaling of a list of terms. -/
def scaleTerms (a : QStar) : List (QStar × (Word (Child b) × Word (Child b))) →
    List (QStar × (Word (Child b) × Word (Child b)))
  | [] => []
  | t :: l => (a * t.1, t.2) :: scaleTerms a l

theorem scaleTerms_spec (a : QStar) (l : List (QStar × (Word (Child b) × Word (Child b)))) :
    Eqv (spanOp (scaleTerms a l)) (smul a (spanOp l)) := by
  induction l with
  | nil => exact (smul_zero_gend a).symm
  | cons t l ih =>
    exact (add_congr (smul_smul' a t.1 _).symm ih).trans (smul_add' a _ _).symm

/-- Terms of a product of two terms (scalar-free multiplication of the word pairs). -/
def mulTerms (t t' : QStar × (Word (Child b) × Word (Child b))) :
    List (QStar × (Word (Child b) × Word (Child b))) :=
  ppTerms (t.1 * t'.1) (mulP (PrefixPartial.pair t.2.1 t.2.2) (PrefixPartial.pair t'.2.1 t'.2.2))

theorem mulTerms_spec (t t' : QStar × (Word (Child b) × Word (Child b))) :
    Eqv (spanOp (mulTerms t t')) (comp (termOp t) (termOp t')) := by
  refine (ppTerms_spec _ _).trans ?_
  refine (smul_congr _ (rho_mul _ _)).trans ?_
  refine (smul_smul' _ _ _).symm.trans ?_
  exact (smul_congr _ (comp_smul _ _ _).symm).trans (smul_comp _ _ _).symm

def rowTerms (t : QStar × (Word (Child b) × Word (Child b))) :
    List (QStar × (Word (Child b) × Word (Child b))) → List (QStar × (Word (Child b) × Word (Child b)))
  | [] => []
  | t' :: m => appL (mulTerms t t') (rowTerms t m)

def prodTerms : List (QStar × (Word (Child b) × Word (Child b))) →
    List (QStar × (Word (Child b) × Word (Child b))) → List (QStar × (Word (Child b) × Word (Child b)))
  | [], _ => []
  | t :: l, m => appL (rowTerms t m) (prodTerms l m)

theorem rowTerms_spec (t : QStar × (Word (Child b) × Word (Child b))) (m : List (QStar × (Word (Child b) × Word (Child b)))) :
    Eqv (spanOp (rowTerms t m)) (comp (termOp t) (spanOp m)) := by
  induction m with
  | nil => exact (comp_zero _).symm
  | cons t' m ih =>
    exact (gsum_appL _ _ _).trans ((add_congr (mulTerms_spec t t') ih).trans (comp_add _ _ _).symm)

/-- Products of normal forms are normal forms (through the scalar-free multiplication). -/
theorem prodTerms_spec (l m : List (QStar × (Word (Child b) × Word (Child b)))) :
    Eqv (spanOp (prodTerms l m)) (comp (spanOp l) (spanOp m)) := by
  induction l with
  | nil => exact (zero_comp _).symm
  | cons t l ih =>
    exact (gsum_appL _ _ _).trans ((add_congr (rowTerms_spec t m) ih).trans (add_comp _ _ _).symm)

theorem span_congr {A B : GEnd b} (h : Eqv A B) (hA : InPrefixSpan A) : InPrefixSpan B :=
  let ⟨l, hl⟩ := hA
  ⟨l, h.symm.trans hl⟩

theorem span_pair (u v : Word (Child b)) : InPrefixSpan (rho (PrefixPartial.pair u v)) :=
  ⟨[(𝟙, (u, v))], ((add_zero' _).trans (one_smul' _)).symm⟩

theorem span_rho (p : PrefixPartial b) : InPrefixSpan (rho p) := by
  cases p with
  | zero => exact ⟨[], Eqv.refl _⟩
  | pair u v => exact span_pair u v

theorem span_zero : InPrefixSpan (GEnd.zero : GEnd b) := ⟨[], Eqv.refl _⟩

theorem span_add {A B : GEnd b} (hA : InPrefixSpan A) (hB : InPrefixSpan B) : InPrefixSpan (add A B) :=
  let ⟨l, hl⟩ := hA
  let ⟨m, hm⟩ := hB
  ⟨appL l m, (add_congr hl hm).trans (gsum_appL l m termOp).symm⟩

theorem span_smul (a : QStar) {A : GEnd b} (hA : InPrefixSpan A) : InPrefixSpan (smul a A) :=
  let ⟨l, hl⟩ := hA
  ⟨scaleTerms a l, (smul_congr a hl).trans (scaleTerms_spec a l).symm⟩

theorem span_comp {A B : GEnd b} (hA : InPrefixSpan A) (hB : InPrefixSpan B) : InPrefixSpan (comp A B) :=
  let ⟨l, hl⟩ := hA
  let ⟨m, hm⟩ := hB
  ⟨prodTerms l m, (comp_congr hl hm).trans (prodTerms_spec l m).symm⟩

theorem span_id : InPrefixSpan (id : GEnd b) := span_congr rho_one (span_pair [] [])

theorem span_shiftGen (c : Child b) : InPrefixSpan (shiftGen c) :=
  span_congr (comp_congr (Eqv.refl (shiftWord [c])) backWord_nil) (span_pair [c] [])

theorem span_backGen (c : Child b) : InPrefixSpan (backGen c) :=
  span_congr (comp_congr shiftWord_nil (Eqv.refl (backWord [c]))) (span_pair [] [c])

/-- Forward direction: every primitively generated operator has a finite normal form. -/
theorem span_of_primGen {A : GEnd b} (h : PrimGen A) : InPrefixSpan A := by
  induction h with
  | shift c => exact span_shiftGen c
  | back c => exact span_backGen c
  | ident => exact span_id
  | add _ _ ihA ihB => exact span_add ihA ihB
  | smul a _ ih => exact span_smul a ih
  | comp _ _ ihA ihB => exact span_comp ihA ihB
  | congr e _ ih => exact span_congr e ih

theorem primGen_rho (p : PrefixPartial b) : PrimGen (rho p) := by
  cases p with
  | zero => exact primGen_zero
  | pair u v => exact PrimGen.comp (primGen_shiftWord u) (primGen_backWord v)

theorem primGen_spanOp (l : List (QStar × (Word (Child b) × Word (Child b)))) : PrimGen (spanOp l) :=
  primGen_gsum l fun t _ => PrimGen.smul t.1 (primGen_rho _)

/-- Backward direction: every finite normal form is primitively generated. -/
theorem primGen_of_span {A : GEnd b} (h : InPrefixSpan A) : PrimGen A :=
  let ⟨l, hl⟩ := h
  PrimGen.congr hl.symm (primGen_spanOp l)

/-- **PrimGen normal-form theorem**: an operator is primitively generated iff it is extensionally a
finite `QStar`-linear combination of represented nonzero scalar-free elements. -/
theorem primGen_iff_span (A : GEnd b) : PrimGen A ↔ InPrefixSpan A :=
  ⟨span_of_primGen, primGen_of_span⟩

/-! ## Corollaries: matrix units, matrix operators, Laplacian, properness -/

/-- Every global matrix unit `E_{u,v}` lies in the span. -/
theorem matUnit_in_span (u v : Word (Child b)) : InPrefixSpan (matUnit u v) :=
  span_of_primGen (primGen_matUnit u v)

/-- Every finite-coordinate matrix operator lies in the span. -/
theorem matExt_in_span {S : List (Word (Child b))} (hS : NodupL S) (M : Word (Child b) → Word (Child b) → QStar) :
    InPrefixSpan (matExt S M) :=
  span_of_primGen (primGen_matExt hS M)

/-- The global Laplacian lies in the span. -/
theorem lapOp_in_span : InPrefixSpan (lapOp : GEnd b) := span_of_primGen primGen_lapOp

/-- The explicit Laplacian normal form `(b+1)·Id − P_root − Σ_c (S_c + R_c)` lies in the span. -/
theorem lapGen_in_span : InPrefixSpan (lapGen : GEnd b) :=
  span_congr lapOp_generated.symm lapOp_in_span

/-- **The span is a proper part of `GEnd b`** whenever a child exists. -/
theorem span_proper (c : Child b) : ¬ InPrefixSpan (collapse : GEnd b) := fun h =>
  collapse_not_primGen c (primGen_of_span h)

/-- **`b = 0`**: every global operator lies in the span. -/
theorem span_arity_zero (A : GEnd TreeN.zero) : InPrefixSpan A := span_of_primGen (primGen_arity_zero A)

/-! ## Root defect -/

/-- The finite operator sum `Σ_c rho (pair [c] [c]) = Σ_c S_c R_c`. -/
def levelSum : GEnd b := gsum (Child.enum b) (fun c => rho (PrefixPartial.pair [c] [c]))

theorem levelSum_eq_prefSum : Eqv (levelSum (b := b)) prefSum := Eqv.refl _

/-- **Root defect**: `Id − Σ_c S_c R_c = projS [[]]`, via the represented scalar-free elements. -/
theorem rootDefect_eq : Eqv (sub (rho PrefixPartial.one) (levelSum (b := b))) (projS [[]]) :=
  (add_congr rho_one (Eqv.refl _)).trans rootProj_eq_projS

/-- **The root defect is nonzero** (every `b`). -/
theorem rootDefect_ne_zero : ¬ Eqv (sub (rho PrefixPartial.one) (levelSum (b := b))) GEnd.zero := fun h =>
  rootProj_ne_zero ((add_congr rho_one (Eqv.refl _)).symm.trans h)

/-- **Consequently `Σ_c S_c R_c ≠ Id`**: the Cuntz-type relation fails in the representation. -/
theorem levelSum_ne_id : ¬ Eqv (levelSum (b := b)) (rho PrefixPartial.one) := fun h =>
  rootDefect_ne_zero ((add_congr (Eqv.refl _) (neg_congr h)).trans (add_neg' _))

/-- The root defect lies in the span, with the explicit normal form
`1·rho (pair [] []) + Σ_c (−1)·rho (pair [c] [c])`. -/
theorem rootDefect_in_span : InPrefixSpan (rootProj : GEnd b) := span_of_primGen primGen_rootProj

/-- **`b = 0`**: the root defect is the identity. -/
theorem rootDefect_arity_zero :
    Eqv (sub (rho PrefixPartial.one) (levelSum (b := TreeN.zero))) id :=
  (add_congr rho_one (Eqv.refl _)).trans rootProj_arity_zero

end GlobalOp

end LocalStar
end
