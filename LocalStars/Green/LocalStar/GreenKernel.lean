module

public import LocalStar.GreenProjective

@[expose] public section

/-!
# Task 05 — B4–B5. The global Green kernel `G_b(x, y)` on word addresses

* `nubL l` — duplicate-free enumeration of the listed words (first occurrences removed when
  repeated later); `termOf l x hx` — the terminal enumeration of a list containing `x`;
* `pairTerm x y` — **the canonical finite terminal enumeration** of `{x, y}` (`nubL [x, y]`; it is
  `[y]` when `x = y`), with no fresh node numbering;
* `Gb x y := Ginv (pairTerm x y) x y` — **the global Green kernel** (`b ≥ 2` for its properties);
* `Gb_indep` — for **every** terminal enumeration `C` containing `x` and `y`,
  `Gb x y = Ginv C x y` (independence of the finite carrier and of its ordering);
* `Gb_symm`, `Gb_diag_pos`;
* `QB_Gb` — on every terminal carrier `B` the Green form *is* the finite inverse response form,
  and `Gb_pos_def` — **finite strict positive definiteness**.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)

namespace LocalStar

namespace Green

open FTree Ground Shunt

variable {b : TreeN}

/-! ## Duplicate-free enumerations -/

section Nub

variable {α : Type} [DecidableEq α]

/-- Remove repeated entries (keeping the last occurrence). -/
def nubL : List α → List α
  | [] => []
  | a :: l => match LocalStar.memB a l with
    | true => nubL l
    | false => a :: nubL l

theorem mem_nubL (x : α) : (l : List α) → (InL x (nubL l) ↔ InL x l)
  | [] => Iff.rfl
  | a :: l => by
    have ih := mem_nubL x l
    unfold nubL
    cases hm : LocalStar.memB a l with
    | true =>
      refine ⟨fun h => Or.inr (ih.mp h), fun h => ?_⟩
      cases h with
      | inl e => exact ih.mpr (by rw [e]; exact (memB_iff a l).mp hm)
      | inr h => exact ih.mpr h
    | false =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h with
        | inl e => exact Or.inl e
        | inr h => exact Or.inr (ih.mp h)
      · cases h with
        | inl e => exact Or.inl e
        | inr h => exact Or.inr (ih.mpr h)

theorem nodup_nubL : (l : List α) → NodupL (nubL l)
  | [] => trivial
  | a :: l => by
    unfold nubL
    cases hm : LocalStar.memB a l with
    | true => exact nodup_nubL l
    | false => exact ⟨fun h => (memB_false_iff a l).mp hm ((mem_nubL a l).mp h), nodup_nubL l⟩

/-- **Support-witness independence of finite sums**: two duplicate-free enumerations outside of
which `f` vanishes give the same sum. -/
theorem sumL_witness {l m : List α} (hl : NodupL l) (hm : NodupL m) {f : α → QStar}
    (hfl : ∀ x, ¬ InL x l → f x = 𝟘) (hfm : ∀ x, ¬ InL x m → f x = 𝟘) : sumL l f = sumL m f := by
  have key : ∀ (k : List α), NodupL k → (∀ x, ¬ InL x k → f x = 𝟘) → ∀ y,
      sumL k (fun z => pt y z * f y) = f y := fun k hk hfk y => by
    rw [sumL_pt hk y (fun _ => f y)]
    cases hy : LocalStar.memB y k with
    | true => exact one_mul _
    | false => rw [ind_false, zero_mul, hfk y ((memB_false_iff y k).mp hy)]
  have e1 : sumL l f = sumL l (fun y => sumL m (fun z => pt y z * f y)) :=
    sumL_congr fun y _ => (key m hm hfm y).symm
  rw [e1, sumL_swap]
  refine sumL_congr fun z _ => ?_
  rw [sumL_congr (g := fun y => pt z y * f z) (fun y _ => by
    show pt y z * f y = pt z y * f z
    match decEq y z with
    | isTrue e => rw [e]
    | isFalse ne => rw [pt_ne (fun e => ne e.symm), pt_ne ne, zero_mul, zero_mul])]
  exact key l hl hfl z

end Nub

/-- The terminal enumeration of the words listed in `l` (which contains `x`). -/
def termOf (l : List (Word (Child b))) (x : Word (Child b)) (hx : InL x l) : Terminals b where
  list := nubL l
  nodup := nodup_nubL l
  nonempty := ⟨x, (mem_nubL x l).mpr hx⟩

theorem mem_termOf {l : List (Word (Child b))} {x : Word (Child b)} {hx : InL x l}
    (z : Word (Child b)) : InL z (termOf l x hx).list ↔ InL z l := mem_nubL z l

/-! ## The canonical pair enumeration and the global kernel -/

/-- **The canonical finite terminal enumeration** of `{x, y}` (also for `x = y`). -/
def pairTerm (x y : Word (Child b)) : Terminals b := termOf [x, y] x (Or.inl rfl)

theorem pairTerm_left (x y : Word (Child b)) : InL x (pairTerm x y).list :=
  (mem_termOf x).mpr (Or.inl rfl)

theorem pairTerm_right (x y : Word (Child b)) : InL y (pairTerm x y).list :=
  (mem_termOf y).mpr (Or.inr (Or.inl rfl))

theorem pairTerm_sub {x y : Word (Child b)} {C : Terminals b} (hx : InL x C.list)
    (hy : InL y C.list) : ∀ z, InL z (pairTerm x y).list → InL z C.list := fun z hz =>
  match (mem_termOf z).mp hz with
  | Or.inl e => e ▸ hx
  | Or.inr (Or.inl e) => e ▸ hy

/-- **The global Green kernel** on word addresses: the inverse response of the canonical pair
enumeration, evaluated at `(x, y)`. -/
def Gb (x y : Word (Child b)) : QStar := Ginv (pairTerm x y) x y

/-- **Independence of the finite carrier** (B4): for every terminal enumeration `C` containing
`x` and `y` (any order, any size), `G_b(x,y) = G_C(x,y)`. -/
theorem Gb_indep (hb : PathLT TreeN.one b) {C : Terminals b} {x y : Word (Child b)}
    (hx : InL x C.list) (hy : InL y C.list) : Gb x y = Ginv C x y :=
  (Ginv_projective hb (pairTerm_sub hx hy) (pairTerm_left x y) (pairTerm_right x y)).symm

/-- Two enumerations with the same members give the same inverse entries. -/
theorem Ginv_enum_indep (hb : PathLT TreeN.one b) {C C' : Terminals b} {x y : Word (Child b)}
    (hx : InL x C.list) (hy : InL y C.list) (hx' : InL x C'.list) (hy' : InL y C'.list) :
    Ginv C x y = Ginv C' x y :=
  (Gb_indep hb hx hy).symm.trans (Gb_indep hb hx' hy')

/-- Symmetry of the global kernel (B5). -/
theorem Gb_symm (hb : PathLT TreeN.one b) (x y : Word (Child b)) : Gb x y = Gb y x := by
  unfold Gb
  rw [Ginv_symm hb]
  exact (Gb_indep hb (pairTerm_right x y) (pairTerm_left x y)).symm

/-- Strictly positive diagonal (B5). -/
theorem Gb_diag_pos (hb : PathLT TreeN.one b) (x : Word (Child b)) : 𝟘 < Gb x x :=
  Ginv_diag_pos hb _ (pairTerm_left x x)

/-- On any terminal carrier the Green form is the finite inverse response form. -/
theorem QB_Gb (hb : PathLT TreeN.one b) (B : Terminals b) (q : Word (Child b) → QStar) :
    QB B Gb q = QB B (Ginv B) q :=
  sumL_congr fun x hx => congrArg (q x * ·) (sumL_congr fun y hy => by rw [Gb_indep hb hx hy])

/-- **Finite strict positive definiteness** (B5): for every nonempty duplicate-free finite set
`B` of addresses and every source `q` not vanishing at some `x ∈ B`,
`Σ_{x,y∈B} q(x) G_b(x,y) q(y) > 0`. -/
theorem Gb_pos_def (hb : PathLT TreeN.one b) (B : Terminals b) {q : Word (Child b) → QStar}
    {x : Word (Child b)} (hx : InL x B.list) (hne : q x ≠ 𝟘) :
    𝟘 < sumL B.list (fun x => q x * sumL B.list (fun y => Gb x y * q y)) := by
  show 𝟘 < QB B Gb q
  rw [QB_Gb hb B q]
  exact Ginv_pos_def hb B q x hx hne

end Green

end LocalStar
end
