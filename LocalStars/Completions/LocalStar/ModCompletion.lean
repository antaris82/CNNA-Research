module

public import TreeAnalysis.Instances
public import LocalStar.FinEnergy

@[expose] public section

/-!
# Task 06 — C7–C9. Tracked (modulated) completion of `F₀(b)` for a finite quadratic form

This module completes the finitely supported potentials `F₀(b) = FinPot b` with respect to an
*actual* finite symmetric positive bilinear form `Q` on `F₀(b)` (a `PosForm`): its instances in
this package are the global edge energy `ebil0` (`Energy.energyForm`), the vertex pairing `pair0`
(`ℓ²`, `L2Match`) and their sum (the form norm).  `PosForm` only records properties *proved* for
those finite sums; it is not an abstract inner-product space and carries no completeness.

**Carrier (C7).** `MC Q` — *modulated Cauchy data*: a sequence `seq : TreeN → F₀(b)` with an
explicit modulus `mod` such that `Q(seq i − seq j) ≤ 2^{−k} · 2^{−k}` for `i, j ≥ mod k` (so the
`Q`-seminorm of the differences is `≤ 2^{−k}`).  `MRel` is the `Q`-null equivalence: `Q(X_n − Y_n)`
tends to zero with explicit tails.  It is an equivalence relation (`MRel.refl/symm/trans`; the
triangle inequality is replaced by the quadratic estimate `Q(a+b) ≤ 2Q(a) + 2Q(b)`).
`Comp Q := Quotient (mSetoid Q)`.  Sum, negative and difference are defined on representatives
with explicit moduli and are independent of the representatives (`add_resp`, `neg_resp`).

**Embedding.** `embed u = ⟦constant sequence u⟧`; it is faithful as soon as `Q` is definite on
`F₀(b)` (`embed_faithful`; for the edge energy this holds for every `b ≥ 1`).

**Extended pairing (C9).** `cpair : Comp Q → Comp Q → TreeRStar` is the limit (in the Foundation's
`TreeRStar = TreeR QStar`) of the rational sequence `Q(X_n, Y_n)`, whose Cauchy modulus `pmod` is
explicit (`pairCSeq`, the continuity estimate `form_small`, a Cauchy–Schwarz-type bound
`form_cs`).  Proved: well defined on classes, symmetric, additive, nonnegative, extends `Q`
(`cpair_embed`), and a class is zero iff its completed energy is zero (`cpair_self_eq_zero`).

**Density and completeness (C8).** `density`: `d(⟦X⟧, embed X_n)² ≤ 2^{−k}·2^{−k}` for `n ≥ mod k`.
`Tower Q` — a *tracked* Cauchy tower: a sequence of explicitly given representatives `r i : MC Q`
and a modulus `ν` for the completed distances.  `Tower.limit` is its explicit diagonal limit and
`Tower.converges` proves convergence with modulus `k ↦ ν (k+3)`.  **No** completeness is claimed
for arbitrary sequences of quotient classes (that would require selecting representatives,
cf. `TreeAnalysis.SequenceLifting`).
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ maxN)
open Word (depth)

namespace LocalStar

namespace Energy

variable {b : TreeN}

/-! ## Finite symmetric positive bilinear forms on `F₀(b)` -/

/-- The proved properties of a finite symmetric positive bilinear form on `F₀(b)`. -/
structure PosForm (b : TreeN) where
  form : FinPot b → FinPot b → QStar
  comm : ∀ u v, form u v = form v u
  add_left : ∀ u w v, form (u.add w) v = form u v + form w v
  smul_left : ∀ a u v, form (u.smul a) v = a * form u v
  neg_left : ∀ u v, form u.neg v = -form u v
  nonneg : ∀ u, 𝟘 ≤ form u u
  congr : ∀ {u u' v v'}, FinPot.Eqv u u' → FinPot.Eqv v v' → form u v = form u' v'

namespace PosForm

variable (Q : PosForm b)

/-- The quadratic form. -/
def sq (u : FinPot b) : QStar := Q.form u u

theorem sq_nonneg (u : FinPot b) : 𝟘 ≤ Q.sq u := Q.nonneg u

theorem add_right (v u w : FinPot b) : Q.form v (u.add w) = Q.form v u + Q.form v w := by
  rw [Q.comm, Q.add_left, Q.comm u, Q.comm w]

theorem neg_right (v u : FinPot b) : Q.form v u.neg = -Q.form v u := by
  rw [Q.comm, Q.neg_left, Q.comm]

theorem smul_right (a : QStar) (v u : FinPot b) : Q.form v (u.smul a) = a * Q.form v u := by
  rw [Q.comm, Q.smul_left, Q.comm]

theorem sub_left (u w v : FinPot b) : Q.form (u.sub w) v = Q.form u v + -Q.form w v := by
  unfold FinPot.sub
  rw [Q.add_left, Q.neg_left]

theorem sub_right (v u w : FinPot b) : Q.form v (u.sub w) = Q.form v u + -Q.form v w := by
  unfold FinPot.sub
  rw [Q.add_right, Q.neg_right]

theorem sq_sub (u v : FinPot b) : Q.sq (u.sub v) = Q.sq u + -Q.form u v + -Q.form u v + Q.sq v := by
  unfold sq
  rw [Q.sub_left, Q.sub_right, Q.sub_right, Q.comm v u, neg_add, neg_neg, ← add_assoc]

theorem sq_add (u v : FinPot b) : Q.sq (u.add v) = Q.sq u + Q.form u v + Q.form u v + Q.sq v := by
  unfold sq
  rw [Q.add_left, Q.add_right, Q.add_right, Q.comm v u, ← add_assoc]

theorem sq_congr {u u' : FinPot b} (h : FinPot.Eqv u u') : Q.sq u = Q.sq u' := Q.congr h h

theorem sq_neg (u : FinPot b) : Q.sq u.neg = Q.sq u := by
  unfold sq
  rw [Q.neg_left, Q.neg_right, neg_neg]

theorem sq_smul (a : QStar) (u : FinPot b) : Q.sq (u.smul a) = a * (a * Q.sq u) := by
  unfold sq
  rw [Q.smul_left, Q.smul_right]

theorem sq_sub_comm (u v : FinPot b) : Q.sq (u.sub v) = Q.sq (v.sub u) := by
  rw [Q.sq_sub, Q.sq_sub, Q.comm v u]
  exact add4_swap _ _ _

theorem sq_sub_self (u : FinPot b) : Q.sq (u.sub u) = 𝟘 := by
  rw [Q.sq_sub]
  unfold sq
  exact add4_cancel _

/-- **Quadratic triangle inequality** `Q(u + v) ≤ 2Q(u) + 2Q(v)` (from the parallelogram law). -/
theorem sq_add_le (u v : FinPot b) : Q.sq (u.add v) ≤ (𝟙 + 𝟙) * Q.sq u + (𝟙 + 𝟙) * Q.sq v := by
  have hpar : Q.sq (u.add v) + Q.sq (u.sub v) = (𝟙 + 𝟙) * Q.sq u + (𝟙 + 𝟙) * Q.sq v := by
    rw [Q.sq_add, Q.sq_sub, two_mul', two_mul']
    exact par_aux _ _ _
  rw [← hpar]
  have h := add_le_add_left (Q.sq (u.add v)) (Q.sq_nonneg (u.sub v))
  rw [add_zero] at h
  exact h

/-- Dyadic form of the quadratic triangle inequality. -/
theorem sq_add_eps {u v : FinPot b} {k : TreeN} (hu : Q.sq u ≤ eps (succ k) * eps (succ k))
    (hv : Q.sq v ≤ eps (succ k) * eps (succ k)) : Q.sq (u.add v) ≤ eps k * eps k := by
  refine le_trans (Q.sq_add_le u v) ?_
  have h2 : (𝟘 : QStar) ≤ 𝟙 + 𝟙 := le_of_lt (lt_of_lt_of_le zero_lt_one (by
    have h := add_le_add_left (𝟙 : QStar) zero_le_one
    rw [add_zero] at h
    exact h))
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_left h2 hu) (mul_le_mul_of_nonneg_left h2 hv)) ?_
  rw [← eps_succ_add k, add_mul_self]
  generalize eps (K := QStar) (succ k) * eps (succ k) = E
  rw [two_mul' E]
  exact le_of_eq (add4_assoc E)

/-- **Cauchy–Schwarz-type estimate** with a dyadic weight `t = 2^p`:
`2 |Q(a, c)| ≤ 2^p Q(a) + 2^{−p} Q(c)`. -/
theorem form_cs (a c : FinPot b) (p : TreeN) :
    abs (Q.form a c) + abs (Q.form a c) ≤ natCast (twoPow p) * Q.sq a + eps p * Q.sq c := by
  have ht : natCast (K := QStar) (twoPow p) * eps p = 𝟙 := natCast_twoPow_mul_eps p
  have he := eps_nonneg (K := QStar) p
  generalize natCast (K := QStar) (twoPow p) = t at ht
  have key : ∀ (s : QStar), (s = 𝟙 ∨ s = -𝟙) →
      -(s * Q.form a c) + -(s * Q.form a c) ≤ t * Q.sq a + eps p * Q.sq c := by
    intro s hs
    have hss : s * s = 𝟙 := by
      cases hs with
      | inl h => rw [h, one_mul]
      | inr h => rw [h, neg_mul_neg, one_mul]
    have h0 := Q.sq_nonneg ((a.smul t).add (c.smul s))
    rw [Q.sq_add, Q.sq_smul, Q.sq_smul, Q.smul_left, Q.smul_right, ← mul_assoc s s, hss,
      one_mul] at h0
    have h1 := mul_le_mul_of_nonneg_left he h0
    rw [mul_zero] at h1
    have e : eps p * (t * (t * Q.sq a) + t * (s * Q.form a c) + t * (s * Q.form a c) + Q.sq c) =
        (t * Q.sq a) * (t * eps p) + (s * Q.form a c) * (t * eps p) +
          (s * Q.form a c) * (t * eps p) + eps p * Q.sq c := by
      rw [left_distrib, left_distrib, left_distrib, mul_swap3 (eps p) t (t * Q.sq a),
        mul_swap3 (eps p) t (s * Q.form a c)]
    rw [e, ht] at h1
    repeat rw [mul_one] at h1
    have h2 := add_le_add_right (-(s * Q.form a c) + -(s * Q.form a c)) h1
    rw [add_xx_cancel, zero_add] at h2
    exact h2
  cases le_total 𝟘 (Q.form a c) with
  | inl h =>
    rw [abs_of_nonneg (nonneg_of_zero_le h)]
    have k := key (-𝟙) (Or.inr rfl)
    rw [neg_mul, one_mul, neg_neg] at k
    exact k
  | inr h =>
    have h' : 𝟘 ≤ -Q.form a c := by
      have h2 := neg_le_neg h
      rw [neg_zero] at h2
      exact h2
    rw [← abs_neg, abs_of_nonneg (nonneg_of_zero_le h')]
    have k := key 𝟙 (Or.inl rfl)
    rw [one_mul] at k
    exact k

/-- **Continuity estimate**: if `Q(a) ≤ 2^{−(p+k)}·2^{−(p+k)}` and `Q(c) ≤ 2^p` then
`|Q(a, c)| ≤ 2^{−k}`. -/
theorem form_small {a c : FinPot b} {p k : TreeN} (ha : Q.sq a ≤ eps (p + k) * eps (p + k))
    (hc : Q.sq c ≤ natCast (twoPow p)) : abs (Q.form a c) ≤ eps k := by
  have h := Q.form_cs a c (p + k)
  have h1 : natCast (K := QStar) (twoPow (p + k)) * Q.sq a ≤ eps (p + k) := by
    refine le_trans (mul_le_mul_of_nonneg_left (natCast_nonneg _) ha) ?_
    rw [← mul_assoc, natCast_twoPow_mul_eps, one_mul]
    exact TOField.le_refl _
  have h2 : eps (p + k) * Q.sq c ≤ eps k := by
    refine le_trans (mul_le_mul_of_nonneg_left (eps_nonneg _) hc) ?_
    rw [eps_add, mul_comm (eps p), mul_assoc, mul_comm (eps p), natCast_twoPow_mul_eps, mul_one]
    exact TOField.le_refl _
  have h3 : eps (K := QStar) (p + k) ≤ eps k := eps_le_eps (TreeN.le_add_left k p)
  have h4 := le_trans h (add_le_add (le_trans h1 h3) h2)
  match lt_or_le (eps k) (abs (Q.form a c)) with
  | Or.inl hlt => exact absurd (add_lt_add_of_lt_of_le hlt (le_of_lt hlt)) (not_lt_of_le h4)
  | Or.inr hle => exact hle

end PosForm

/-! ## Modulated Cauchy data -/

/-- **Modulated Cauchy data** of finitely supported potentials for the form `Q`. -/
structure MC (Q : PosForm b) where
  seq : TreeN → FinPot b
  mod : TreeN → TreeN
  cauchy : ∀ k i j, PathLE (mod k) i → PathLE (mod k) j →
    Q.sq ((seq i).sub (seq j)) ≤ eps k * eps k

/-- **`Q`-null equivalence** with explicit tails. -/
def MRel (Q : PosForm b) (X Y : MC Q) : Prop :=
  ∀ k, ∃ N : TreeN, ∀ n, PathLE N n → Q.sq ((X.seq n).sub (Y.seq n)) ≤ eps k * eps k

theorem epsq_nonneg (k : TreeN) : (𝟘 : QStar) ≤ eps k * eps k := mul_self_nonneg _

theorem sub_add_sub_eqv (u v w : FinPot b) :
    FinPot.Eqv (u.sub w) ((u.sub v).add (v.sub w)) := fun x => by
  show u.fn x + -w.fn x = u.fn x + -v.fn x + (v.fn x + -w.fn x)
  rw [add_assoc, ← add_assoc (-v.fn x), neg_add_cancel, zero_add]

theorem MRel.refl (Q : PosForm b) (X : MC Q) : MRel Q X X := fun k =>
  ⟨TreeN.zero, fun n _ => by rw [Q.sq_sub_self]; exact epsq_nonneg k⟩

theorem MRel.symm {Q : PosForm b} {X Y : MC Q} (h : MRel Q X Y) : MRel Q Y X := fun k => by
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [Q.sq_sub_comm]; exact hN n hn⟩

theorem MRel.trans {Q : PosForm b} {X Y Z : MC Q} (h1 : MRel Q X Y) (h2 : MRel Q Y Z) :
    MRel Q X Z := fun k => by
  obtain ⟨N1, hN1⟩ := h1 (succ k)
  obtain ⟨N2, hN2⟩ := h2 (succ k)
  refine ⟨maxN N1 N2, fun n hn => ?_⟩
  rw [Q.sq_congr (sub_add_sub_eqv _ (Y.seq n) _)]
  exact Q.sq_add_eps (hN1 n (TreeN.le_of_maxN_le_left hn)) (hN2 n (TreeN.le_of_maxN_le_right hn))

instance mSetoid (Q : PosForm b) : Setoid (MC Q) :=
  ⟨MRel Q, ⟨MRel.refl Q, MRel.symm, MRel.trans⟩⟩

/-- **The tracked completion** of `F₀(b)` for the form `Q`. -/
def Comp (Q : PosForm b) : Type := Quotient (mSetoid Q)

/-- Class of modulated Cauchy data. -/
def cls {Q : PosForm b} (X : MC Q) : Comp Q := Quotient.mk (mSetoid Q) X

theorem cls_eq_iff {Q : PosForm b} (X Y : MC Q) : cls X = cls Y ↔ MRel Q X Y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-! ## Operations -/

namespace MC

variable {Q : PosForm b}

/-- Constant data. -/
def const (Q : PosForm b) (u : FinPot b) : MC Q :=
  ⟨fun _ => u, fun _ => TreeN.zero, fun k _ _ _ _ => by
    show Q.sq (u.sub u) ≤ _
    rw [Q.sq_sub_self]
    exact epsq_nonneg k⟩

theorem add_sub_add_eqv (a b' c d : FinPot b) :
    FinPot.Eqv ((a.add b').sub (c.add d)) ((a.sub c).add (b'.sub d)) := fun x => by
  show a.fn x + b'.fn x + -(c.fn x + d.fn x) = a.fn x + -c.fn x + (b'.fn x + -d.fn x)
  rw [neg_add]
  exact add_add_add_comm _ _ _ _

theorem neg_sub_neg_eqv (a c : FinPot b) : FinPot.Eqv (a.neg.sub c.neg) (a.sub c).neg := fun x => by
  show -a.fn x + - -c.fn x = -(a.fn x + -c.fn x)
  rw [neg_add]

/-- Sum, with modulus `k ↦ max (mod_X (k+1)) (mod_Y (k+1))`. -/
def add (X Y : MC Q) : MC Q :=
  ⟨fun n => (X.seq n).add (Y.seq n), fun k => maxN (X.mod (succ k)) (Y.mod (succ k)),
    fun k i j hi hj => by
      show Q.sq (((X.seq i).add (Y.seq i)).sub ((X.seq j).add (Y.seq j))) ≤ _
      rw [Q.sq_congr (add_sub_add_eqv _ _ _ _)]
      exact Q.sq_add_eps (X.cauchy _ i j (TreeN.le_of_maxN_le_left hi) (TreeN.le_of_maxN_le_left hj))
        (Y.cauchy _ i j (TreeN.le_of_maxN_le_right hi) (TreeN.le_of_maxN_le_right hj))⟩

/-- Negative (same modulus). -/
def neg (X : MC Q) : MC Q :=
  ⟨fun n => (X.seq n).neg, X.mod, fun k i j hi hj => by
    show Q.sq ((X.seq i).neg.sub (X.seq j).neg) ≤ _
    rw [Q.sq_congr (neg_sub_neg_eqv _ _), Q.sq_neg]
    exact X.cauchy k i j hi hj⟩

/-- Difference. -/
def sub (X Y : MC Q) : MC Q := add X (neg Y)

theorem add_resp {X X' Y Y' : MC Q} (h1 : MRel Q X X') (h2 : MRel Q Y Y') :
    MRel Q (add X Y) (add X' Y') := fun k => by
  obtain ⟨N1, hN1⟩ := h1 (succ k)
  obtain ⟨N2, hN2⟩ := h2 (succ k)
  refine ⟨maxN N1 N2, fun n hn => ?_⟩
  show Q.sq (((X.seq n).add (Y.seq n)).sub ((X'.seq n).add (Y'.seq n))) ≤ _
  rw [Q.sq_congr (add_sub_add_eqv _ _ _ _)]
  exact Q.sq_add_eps (hN1 n (TreeN.le_of_maxN_le_left hn)) (hN2 n (TreeN.le_of_maxN_le_right hn))

theorem neg_resp {X X' : MC Q} (h : MRel Q X X') : MRel Q (neg X) (neg X') := fun k => by
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  show Q.sq ((X.seq n).neg.sub (X'.seq n).neg) ≤ _
  rw [Q.sq_congr (neg_sub_neg_eqv _ _), Q.sq_neg]
  exact hN n hn

end MC

namespace Comp

variable {Q : PosForm b}

/-- Sum of classes (independent of representatives by `MC.add_resp`). -/
def add : Comp Q → Comp Q → Comp Q :=
  Quotient.lift₂ (fun X Y => cls (MC.add X Y)) (fun _ _ _ _ h1 h2 => Quotient.sound (MC.add_resp h1 h2))

/-- Negative of a class. -/
def neg : Comp Q → Comp Q :=
  Quotient.lift (fun X => cls (MC.neg X)) (fun _ _ h => Quotient.sound (MC.neg_resp h))

/-- Difference of classes. -/
def sub (x y : Comp Q) : Comp Q := add x (neg y)

/-- The zero class. -/
def zero (Q : PosForm b) : Comp Q := cls (MC.const Q FinPot.zero)

theorem add_cls (X Y : MC Q) : add (cls X) (cls Y) = cls (MC.add X Y) := rfl
theorem neg_cls (X : MC Q) : neg (cls X) = cls (MC.neg X) := rfl
theorem sub_cls (X Y : MC Q) : sub (cls X) (cls Y) = cls (MC.sub X Y) := rfl

end Comp

/-- **Embedding** of `F₀(b)` by constant sequences. -/
def embed (Q : PosForm b) (u : FinPot b) : Comp Q := cls (MC.const Q u)

/-- `Q` is definite on `F₀(b)`. -/
def PosForm.Definite (Q : PosForm b) : Prop := ∀ u : FinPot b, Q.sq u = 𝟘 → ∀ x, u.fn x = 𝟘

theorem le_zero_of_le_epsq {a : QStar} (h : ∀ k, a ≤ eps k * eps k) : a ≤ 𝟘 := by
  refine le_of_forall_le_add_eps fun k => ?_
  rw [zero_add]
  refine le_trans (h k) ?_
  have h1 := mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) k) (eps_le_one (K := QStar) k)
  rw [mul_one] at h1
  exact h1

/-- **Faithful embedding**: for a definite form, `embed u = embed v ↔ u, v agree pointwise`. -/
theorem embed_faithful {Q : PosForm b} (hQ : Q.Definite) (u v : FinPot b) :
    embed Q u = embed Q v ↔ FinPot.Eqv u v := by
  constructor
  · intro h x
    have hr := (cls_eq_iff _ _).mp h
    have h0 : Q.sq (u.sub v) ≤ 𝟘 := le_zero_of_le_epsq fun k => by
      obtain ⟨N, hN⟩ := hr k
      exact hN N (TreeN.le_refl N)
    have hz := hQ (u.sub v) (le_antisymm h0 (Q.sq_nonneg _)) x
    exact (sub_eq_zero_iff _ _).mp hz
  · intro h
    refine (cls_eq_iff _ _).mpr fun k => ⟨TreeN.zero, fun n _ => ?_⟩
    show Q.sq (u.sub v) ≤ _
    rw [Q.sq_congr (u' := u.sub u) (fun x => by
      show u.fn x + -v.fn x = u.fn x + -u.fn x
      rw [h x]), Q.sq_sub_self]
    exact epsq_nonneg k

/-! ## Uniform bounds and the extended pairing -/

namespace MC

variable {Q : PosForm b}

/-- An explicit dyadic bound exponent for `Q(X_n)`, `n ≥ mod 0`. -/
def bnd (X : MC Q) : TreeN := archBound ((𝟙 + 𝟙) + (𝟙 + 𝟙) * Q.sq (X.seq (X.mod TreeN.zero)))

theorem sq_le_bnd (X : MC Q) {n : TreeN} (hn : PathLE (X.mod TreeN.zero) n) :
    Q.sq (X.seq n) ≤ natCast (twoPow X.bnd) := by
  let n0 := X.mod TreeN.zero
  have heqv : FinPot.Eqv (X.seq n) (((X.seq n).sub (X.seq n0)).add (X.seq n0)) := fun x => by
    show (X.seq n).fn x = (X.seq n).fn x + -(X.seq n0).fn x + (X.seq n0).fn x
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [Q.sq_congr heqv]
  refine le_trans (Q.sq_add_le _ _) ?_
  have h1 := X.cauchy TreeN.zero n n0 hn (TreeN.le_refl _)
  rw [eps_zero, one_mul] at h1
  have h2 : (𝟘 : QStar) ≤ 𝟙 + 𝟙 := le_of_lt (lt_of_lt_of_le zero_lt_one (by
    have h := add_le_add_left (𝟙 : QStar) zero_le_one
    rw [add_zero] at h
    exact h))
  refine le_trans (add_le_add_right _ (mul_le_mul_of_nonneg_left h2 h1)) ?_
  rw [mul_one]
  exact le_trans (le_archBound _) (natCast_le (TreeN.le_of_lt (lt_twoPow _)))

theorem sq_le_twoPow_mono {X : MC Q} {n R : TreeN} (hn : PathLE (X.mod TreeN.zero) n)
    (hR : PathLE X.bnd R) : Q.sq (X.seq n) ≤ natCast (twoPow R) :=
  le_trans (X.sq_le_bnd hn) (natCast_le (twoPow_le hR))

/-- Common bound exponent. -/
def bnd2 (X Y : MC Q) : TreeN := maxN X.bnd Y.bnd

/-- **The explicit modulus of the pairing sequence.** -/
def pmod (X Y : MC Q) (k : TreeN) : TreeN :=
  maxN (maxN (X.mod TreeN.zero) (Y.mod TreeN.zero))
    (maxN (X.mod (bnd2 X Y + succ k)) (Y.mod (bnd2 X Y + succ k)))

theorem form_diff (Q : PosForm b) (a a' c c' : FinPot b) :
    Q.form a c + -Q.form a' c' = Q.form (a.sub a') c + Q.form (c.sub c') a' := by
  rw [Q.sub_left, Q.sub_left, Q.comm c a', Q.comm c' a']
  have e : ∀ A B C : QStar, A + -C = A + -B + (B + -C) := by
    intro A B C
    rw [add_assoc, ← add_assoc (-B), neg_add_cancel, zero_add]
  exact e _ _ _

theorem pair_isMod (X Y : MC Q) :
    IsModulus (fun n => Q.form (X.seq n) (Y.seq n)) (pmod X Y) := by
  intro k i j hi hj
  show abs (Q.form (X.seq i) (Y.seq i) + -Q.form (X.seq j) (Y.seq j)) ≤ eps k
  rw [form_diff Q, ← eps_succ_add k]
  have hi0 := TreeN.le_of_maxN_le_left hi
  have hj0 := TreeN.le_of_maxN_le_left hj
  have hi1 := TreeN.le_of_maxN_le_right hi
  have hj1 := TreeN.le_of_maxN_le_right hj
  refine le_trans (abs_add _ _) (add_le_add ?_ ?_)
  · refine Q.form_small (X.cauchy _ i j (TreeN.le_of_maxN_le_left hi1)
      (TreeN.le_of_maxN_le_left hj1)) ?_
    exact sq_le_twoPow_mono (TreeN.le_of_maxN_le_right hi0) (TreeN.le_maxN_right _ _)
  · refine Q.form_small (Y.cauchy _ i j (TreeN.le_of_maxN_le_right hi1)
      (TreeN.le_of_maxN_le_right hj1)) ?_
    exact sq_le_twoPow_mono (TreeN.le_of_maxN_le_left hj0) (TreeN.le_maxN_left _ _)

/-- The rational Cauchy data `n ↦ Q(X_n, Y_n)` with explicit modulus. -/
def pairCSeq (X Y : MC Q) : CSeq QStar := ⟨fun n => Q.form (X.seq n) (Y.seq n), pmod X Y, pair_isMod X Y⟩

theorem pair_resp {X X' Y Y' : MC Q} (h1 : MRel Q X X') (h2 : MRel Q Y Y') :
    SeqEquiv (pairCSeq X Y).seq (pairCSeq X' Y').seq := fun k => by
  let R := maxN X'.bnd Y.bnd
  obtain ⟨N1, hN1⟩ := h1 (R + succ k)
  obtain ⟨N2, hN2⟩ := h2 (R + succ k)
  refine ⟨maxN (maxN N1 N2) (maxN (X'.mod TreeN.zero) (Y.mod TreeN.zero)), fun n hn => ?_⟩
  have ha := TreeN.le_of_maxN_le_left hn
  have hb' := TreeN.le_of_maxN_le_right hn
  show abs (Q.form (X.seq n) (Y.seq n) + -Q.form (X'.seq n) (Y'.seq n)) ≤ eps k
  rw [form_diff Q, ← eps_succ_add k]
  refine le_trans (abs_add _ _) (add_le_add ?_ ?_)
  · exact Q.form_small (hN1 n (TreeN.le_of_maxN_le_left ha))
      (sq_le_twoPow_mono (TreeN.le_of_maxN_le_right hb') (TreeN.le_maxN_right _ _))
  · exact Q.form_small (hN2 n (TreeN.le_of_maxN_le_right ha))
      (sq_le_twoPow_mono (TreeN.le_of_maxN_le_left hb') (TreeN.le_maxN_left _ _))

end MC

/-- **The completed pairing** with values in `TreeRStar`. -/
def cpair {Q : PosForm b} : Comp Q → Comp Q → TreeRStar :=
  Quotient.lift₂ (fun X Y => mkR (MC.pairCSeq X Y)) (fun _ _ _ _ h1 h2 => mkR_sound (MC.pair_resp h1 h2))

theorem cpair_cls {Q : PosForm b} (X Y : MC Q) : cpair (cls X) (cls Y) = mkR (MC.pairCSeq X Y) := rfl

/-- The completed quadratic form (squared norm) and squared distance. -/
def cnorm2 {Q : PosForm b} (x : Comp Q) : TreeRStar := cpair x x
def cdist2 {Q : PosForm b} (x y : Comp Q) : TreeRStar := cnorm2 (Comp.sub x y)

section PairProps

variable {Q : PosForm b}

/-- **Symmetry.** -/
theorem cpair_comm (x y : Comp Q) : cpair x y = cpair y x := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  exact mkR_sound (seqEquiv_of_eq fun n => Q.comm _ _)

/-- **Additivity** in the first argument. -/
theorem cpair_add_left (x y z : Comp Q) : cpair (Comp.add x y) z = cpair x z + cpair y z := by
  induction x using Quotient.ind
  induction y using Quotient.ind
  induction z using Quotient.ind
  exact mkR_sound (seqEquiv_of_eq fun n => Q.add_left _ _ _)

theorem cpair_neg_left (x z : Comp Q) : cpair (Comp.neg x) z = -cpair x z := by
  induction x using Quotient.ind
  induction z using Quotient.ind
  exact mkR_sound (seqEquiv_of_eq fun n => Q.neg_left _ _)

/-- **The pairing extends the finite form.** -/
theorem cpair_embed (u v : FinPot b) : cpair (embed Q u) (embed Q v) = ofQ (Q.form u v) :=
  mkR_sound (seqEquiv_of_eq fun _ => rfl)

/-- **Nonnegativity** of the completed quadratic form. -/
theorem cnorm2_nonneg (x : Comp Q) : (𝟘 : TreeRStar) ≤ cnorm2 x := by
  refine Quotient.ind (motive := fun x => (𝟘 : TreeRStar) ≤ cnorm2 x) (fun X => ?_) x
  refine (nonneg_iff _).2 (rnonneg_mk (seqNonneg_of_eventually_nonneg TreeN.zero fun n _ => ?_))
  exact Q.nonneg _

/-- Representative-level form of a real upper bound. -/
theorem mkR_le_ofQ {c : CSeq QStar} {q : QStar} (M : TreeN) (h : ∀ n, PathLE M n → c.seq n ≤ q) :
    mkR c ≤ ofQ q := by
  show RNonneg (ofQ q + -mkR c)
  exact rnonneg_mk (c := addSeq (constSeq q) (negSeq c))
    (seqNonneg_of_eventually_nonneg M fun n hn => sub_nonneg_of_le (h n hn))

/-- Eventual rational bounds from a real upper bound. -/
theorem eventually_le_of_mkR_le {c : CSeq QStar} {q : QStar} (h : mkR c ≤ ofQ q) (j : TreeN) :
    ∃ N : TreeN, ∀ n, PathLE N n → c.seq n ≤ q + eps j := by
  have h' : mkR c ≤ mkR (constSeq 𝟘) + ofQ q := by
    show mkR c ≤ 𝟘 + ofQ q
    rw [zero_add]
    exact h
  obtain ⟨N, hN⟩ := close_of_le h' j
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  rw [show (constSeq (𝟘 : QStar)).seq n = 𝟘 from rfl, zero_add] at h2
  exact h2

/-- **Density** of `F₀(b)`: `d(⟦X⟧, embed X_n)² ≤ 2^{−k}·2^{−k}` for `n ≥ mod k`. -/
theorem density (X : MC Q) (k n : TreeN) (hn : PathLE (X.mod k) n) :
    cdist2 (cls X) (embed Q (X.seq n)) ≤ ofQ (eps k * eps k) :=
  mkR_le_ofQ (X.mod k) fun m hm => X.cauchy k m n hm hn

/-- **Null classes**: the completed quadratic form of a class vanishes iff the class is zero. -/
theorem cpair_self_eq_zero (X : MC Q) : cnorm2 (cls X) = 𝟘 ↔ cls X = Comp.zero Q := by
  constructor
  · intro h
    refine (cls_eq_iff _ _).mpr fun k => ?_
    have hs := mkR_exact (a := MC.pairCSeq X X) (b := constSeq 𝟘) h (k + k)
    obtain ⟨N, hN⟩ := hs
    refine ⟨N, fun n hn => ?_⟩
    have e : FinPot.Eqv ((X.seq n).sub FinPot.zero) (X.seq n) := fun x => by
      show (X.seq n).fn x + -𝟘 = (X.seq n).fn x
      rw [neg_zero, add_zero]
    show Q.sq ((X.seq n).sub FinPot.zero) ≤ _
    rw [Q.sq_congr e, ← eps_add]
    have h2 := hN n hn
    rw [show (constSeq (𝟘 : QStar)).seq n = 𝟘 from rfl, neg_zero, add_zero] at h2
    exact le_trans (le_abs_self _) h2
  · intro h
    have hr := (cls_eq_iff _ _).mp h
    show mkR (MC.pairCSeq X X) = mkR (constSeq 𝟘)
    refine mkR_sound fun k => ?_
    obtain ⟨N, hN⟩ := hr k
    refine ⟨N, fun n hn => ?_⟩
    have e : FinPot.Eqv ((X.seq n).sub FinPot.zero) (X.seq n) := fun x => by
      show (X.seq n).fn x + -𝟘 = (X.seq n).fn x
      rw [neg_zero, add_zero]
    have h2 := hN n hn
    change Q.sq ((X.seq n).sub FinPot.zero) ≤ _ at h2
    rw [Q.sq_congr e] at h2
    show abs (Q.sq (X.seq n) + -𝟘) ≤ eps k
    rw [neg_zero, add_zero, abs_of_nonneg (nonneg_of_zero_le (Q.sq_nonneg _))]
    refine le_trans h2 ?_
    have h1 := mul_le_mul_of_nonneg_left (eps_nonneg (K := QStar) k) (eps_le_one (K := QStar) k)
    rw [mul_one] at h1
    exact h1

/-- **Orthogonality to `F₀(b)` forces the null class**: if `cpair ⟦W⟧ (embed v) = 0` for every
`v ∈ F₀(b)`, then the completed quadratic form of `⟦W⟧` vanishes (density + continuity, with the
explicit modulus `max (mod 0) (mod (bnd + k + 1))`). -/
theorem cnorm2_eq_zero_of_orth (W : MC Q) (h : ∀ v : FinPot b, cpair (cls W) (embed Q v) = 𝟘) :
    cnorm2 (cls W) = 𝟘 := by
  show mkR (MC.pairCSeq W W) = mkR (constSeq 𝟘)
  refine mkR_sound fun k => ?_
  refine ⟨maxN (W.mod TreeN.zero) (W.mod (W.bnd + succ k)), fun n hn => ?_⟩
  have hn0 := TreeN.le_of_maxN_le_left hn
  have hn1 := TreeN.le_of_maxN_le_right hn
  have hv := mkR_exact (a := MC.pairCSeq W (MC.const Q (W.seq n))) (b := constSeq 𝟘) (h (W.seq n))
  obtain ⟨M, hM⟩ := hv (succ k)
  have hm1 : PathLE M (maxN M (W.mod (W.bnd + succ k))) := TreeN.le_maxN_left _ _
  have hm2 : PathLE (W.mod (W.bnd + succ k)) (maxN M (W.mod (W.bnd + succ k))) :=
    TreeN.le_maxN_right _ _
  generalize maxN M (W.mod (W.bnd + succ k)) = m at hm1 hm2
  have h1 : abs (Q.form (W.seq m) (W.seq n)) ≤ eps (succ k) := by
    have h3 := hM m hm1
    change abs (Q.form (W.seq m) (W.seq n) + -𝟘) ≤ _ at h3
    rw [neg_zero, add_zero] at h3
    exact h3
  have h2 : abs (Q.form ((W.seq n).sub (W.seq m)) (W.seq n)) ≤ eps (succ k) :=
    Q.form_small (W.cauchy _ n m hn1 hm2) (MC.sq_le_twoPow_mono hn0 (TreeN.le_refl _))
  have e : Q.sq (W.seq n) =
      Q.form ((W.seq n).sub (W.seq m)) (W.seq n) + Q.form (W.seq m) (W.seq n) := by
    rw [Q.sub_left, add_assoc, neg_add_cancel, add_zero]
    rfl
  show abs (Q.sq (W.seq n) + -𝟘) ≤ eps k
  rw [neg_zero, add_zero, e, ← eps_succ_add k]
  exact le_trans (abs_add _ _) (add_le_add h2 h1)

end PairProps

/-! ## Completeness for tracked towers (C8) -/

/-- A **tracked Cauchy tower** in the completion: explicitly given representatives `r i` and a
modulus `ν` for the completed squared distances. -/
structure Tower (Q : PosForm b) where
  r : TreeN → MC Q
  ν : TreeN → TreeN
  cauchy : ∀ k i j, PathLE (ν k) i → PathLE (ν k) j →
    cdist2 (cls (r i)) (cls (r j)) ≤ ofQ (eps k * eps k)

namespace Tower

variable {Q : PosForm b} (T : Tower Q)

/-- Monotone index schedule (the Foundation's `rho`). -/
def I (m : TreeN) : TreeN := rho T.ν m

/-- The diagonal sequence of finitely supported potentials. -/
def diag (m : TreeN) : FinPot b := (T.r (T.I m)).seq ((T.r (T.I m)).mod m)

theorem I_ge {k m : TreeN} (h : PathLE k m) : PathLE (T.ν (succ k)) (T.I m) := mod_le_rho T.ν h

theorem eps_succ_sq_le (k : TreeN) :
    eps (K := QStar) (succ k) * eps (succ k) + eps (succ k) * eps (succ k) ≤ eps k * eps k := by
  rw [← eps_succ_add k, add_mul_self]
  have hE : (𝟘 : QStar) ≤ eps (succ k) * eps (succ k) := mul_self_nonneg _
  generalize eps (K := QStar) (succ k) * eps (succ k) = E at hE ⊢
  rw [two_mul' E]
  have h := add_le_add_left (E + E) (add_le_add hE hE)
  rw [zero_add, add_zero] at h
  exact le_trans h (le_of_eq (add4_assoc E))

theorem epsq_le {m n : TreeN} (h : PathLE m n) : eps (K := QStar) n * eps n ≤ eps m * eps m :=
  mul_le_mul (eps_nonneg _) (eps_le_eps h) (eps_nonneg _) (eps_le_eps h)

/-- The three-term splitting estimate used for the diagonal. -/
theorem three_split {Q : PosForm b} {y y' a c : FinPot b} {k : TreeN}
    (hA : Q.sq (y.sub a) ≤ eps (succ (succ k)) * eps (succ (succ k)))
    (hB : Q.sq (a.sub c) ≤ eps (succ (succ k)) * eps (succ (succ k)))
    (hC : Q.sq (c.sub y') ≤ eps (succ k) * eps (succ k)) : Q.sq (y.sub y') ≤ eps k * eps k := by
  rw [Q.sq_congr (sub_add_sub_eqv y c y'), ]
  refine Q.sq_add_eps ?_ hC
  rw [Q.sq_congr (sub_add_sub_eqv y a c)]
  exact Q.sq_add_eps hA hB

/-- Eventual closeness of two tower members at a common index. -/
theorem close_at {k i j : TreeN} (hi : PathLE (T.ν (succ k)) i) (hj : PathLE (T.ν (succ k)) j) :
    ∃ N : TreeN, ∀ n, PathLE N n →
      Q.sq (((T.r i).seq n).sub ((T.r j).seq n)) ≤ eps k * eps k := by
  obtain ⟨N, hN⟩ := eventually_le_of_mkR_le (T.cauchy (succ k) i j hi hj) (succ k + succ k)
  refine ⟨N, fun n hn => le_trans (hN n hn) ?_⟩
  rw [eps_add]
  exact eps_succ_sq_le k

theorem diag_cauchy (k m m' : TreeN) (hm : PathLE (succ (succ k)) m)
    (hm' : PathLE (succ (succ k)) m') : Q.sq ((T.diag m).sub (T.diag m')) ≤ eps k * eps k := by
  let a := T.I m
  let a' := T.I m'
  have hk2 : PathLE (succ (succ k)) (succ (succ k)) := TreeN.le_refl _
  have hka : PathLE (T.ν (succ (succ (succ k)))) a := T.I_ge hm
  have hka' : PathLE (T.ν (succ (succ (succ k)))) a' := T.I_ge hm'
  obtain ⟨N, hN⟩ := T.close_at hka hka'
  let s := (T.r a).mod m
  let s' := (T.r a').mod m'
  let t := maxN (maxN s s') N
  have ht1 : PathLE s t := TreeN.le_of_maxN_le_left (TreeN.le_of_maxN_le_left (TreeN.le_refl t))
  have ht2 : PathLE s' t := TreeN.le_of_maxN_le_right (TreeN.le_of_maxN_le_left (TreeN.le_refl t))
  have ht3 : PathLE N t := TreeN.le_of_maxN_le_right (TreeN.le_refl t)
  refine three_split (a := (T.r a).seq t) (c := (T.r a').seq t) ?_ ?_ ?_
  · exact le_trans ((T.r a).cauchy m s t (TreeN.le_refl _) ht1)
      (epsq_le hm)
  · exact hN t ht3
  · have hm1 : PathLE (succ k) m' := TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) hm'
    exact le_trans ((T.r a').cauchy m' t s' ht2 (TreeN.le_refl _))
      (epsq_le hm1)

/-- **The diagonal limit** as modulated Cauchy data (modulus `k ↦ k + 2`). -/
def limitMC : MC Q := ⟨T.diag, fun k => succ (succ k), fun k m m' hm hm' => T.diag_cauchy k m m' hm hm'⟩

/-- The limit class. -/
def limit : Comp Q := cls T.limitMC

/-- **Tracked completeness**: the tower converges to its diagonal limit, with explicit modulus:
`d(⟦r i⟧, limit)² ≤ 2^{−k}·2^{−k}` for all `i ≥ ν (k+3)`. -/
theorem converges (k i : TreeN) (hi : PathLE (T.ν (succ (succ (succ k)))) i) :
    cdist2 (cls (T.r i)) T.limit ≤ ofQ (eps k * eps k) := by
  refine mkR_le_ofQ (maxN (succ (succ k)) ((T.r i).mod (succ (succ k)))) fun n hn => ?_
  have hn1 := TreeN.le_of_maxN_le_left hn
  have hn2 := TreeN.le_of_maxN_le_right hn
  show Q.sq (((T.r i).seq n).sub (T.diag n)) ≤ eps k * eps k
  let a := T.I n
  have hka : PathLE (T.ν (succ (succ (succ k)))) a := T.I_ge hn1
  obtain ⟨N, hN⟩ := T.close_at hi hka
  let s := (T.r a).mod n
  let t := maxN (maxN s n) N
  have ht1 : PathLE s t := TreeN.le_of_maxN_le_left (TreeN.le_of_maxN_le_left (TreeN.le_refl t))
  have ht2 : PathLE n t := TreeN.le_of_maxN_le_right (TreeN.le_of_maxN_le_left (TreeN.le_refl t))
  have ht3 : PathLE N t := TreeN.le_of_maxN_le_right (TreeN.le_refl t)
  refine three_split (a := (T.r i).seq t) (c := (T.r a).seq t) ?_ ?_ ?_
  · exact (T.r i).cauchy _ n t hn2 (TreeN.le_trans hn2 ht2)
  · exact hN t ht3
  · have hm1 : PathLE (succ k) n := TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) hn1
    exact le_trans ((T.r a).cauchy n t s ht1 (TreeN.le_refl _))
      (epsq_le hm1)

end Tower

end Energy

end LocalStar
end
