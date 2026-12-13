module

public import LocalStar.RationalNormalForm
public import LocalStar.NumberRepresentations

@[expose] public section

/-!
# Task 17 — Part III (items 10–13). The canonical-representative subspace, arithmetic
compatibility and the coprimality characterization

Reuses `RatNF.nf`, `RatNF.canonQ` and their Task 16 laws unchanged; no second normalization
algorithm and no gcd algorithm is introduced.

**Item 12 — image of `nf`.**  `IsNF f :⇔ nf f = f`.
* `IsNF f ↔ ∃ g, nf g = f` (`isNF_iff_image`); `IsNF f ↔` `f` has the least denominator in its
  class (`isNF_iff_minimal`); two equivalent normal forms are equal (`isNF_unique`).
* `nf` is **not** surjective onto `Frac` (`nf_not_surjective`, witness `2/2`).
* `canonQ` lands in the normal forms (`canonQ_isNF`); under `TwoLetters α` its image is
  **exactly** the normal forms (`canonQ_image`) and `canonQ`, `ofF` are mutually inverse between
  `TreeQ α` and the normal forms (`ofF_canonQ`, `canonQ_ofF_isNF`).  Without two letters this
  fails: over `UnitChild` the normal form `0/1` is not a canonical value (`unary_image_misses_zero`).

**Item 13 — arithmetic.**  `nf (f + g) = nf (nf f + nf g)`, `nf (f · g) = nf (nf f · nf g)`,
`nf (−f) = nf (−nf f)` (`nf_add_compat`, `nf_mul_compat`, `nf_neg_compat`), and normalization
commutes with negation exactly (`nf_neg_comm`).  The sum of two normal forms need not be a
normal form (`add_not_closed`: `1/2 + 1/2 = 4/4`).

**Item 11 — coprimality.**  With divisibility `DvdN d n :⇔ ∃ k, n = k · d` on `TreeN` and
`CoprimeN m n :⇔` every common divisor is `one` (no gcd function is assumed or constructed):

    IsNF f  ↔  CoprimeN (absN f.num) f.den          (`isNF_iff_coprime`)

where `absN` is the Foundation absolute value of `TreeZ`.  The proof uses that admissible
denominators are closed under differences (`adm_sub`) and hence that the least admissible
denominator divides every admissible denominator (`nfDen_dvd`, a subtractive Euclid argument by
bounded recursion).
-/

open TreeN ListOps Word TreeZ CSR CRing TriplePath

namespace LocalStar
namespace RatNF

variable {α : Type}

/-! ## Item 12: the canonical-representative subspace -/

/-- `f` is a canonical (normal-form) fraction. -/
def IsNF (f : Frac) : Prop := nf f = f

theorem isNF_nf (f : Frac) : IsNF (nf f) := nf_idem f

/-- The normal forms are exactly the image of `nf`. -/
theorem isNF_iff_image (f : Frac) : IsNF f ↔ ∃ g, nf g = f :=
  ⟨fun h => ⟨f, h⟩, fun ⟨g, hg⟩ => by rw [← hg]; exact nf_idem g⟩

/-- **Normal form ⇔ least denominator in the class.** -/
theorem isNF_iff_minimal (f : Frac) : IsNF f ↔ ∀ g : Frac, Frac.Eqv g f → PathLE f.den g.den := by
  constructor
  · intro h g hg
    have := nf_minimal hg
    rw [h] at this
    exact this
  · intro h
    exact (nf_unique (Frac.eqv_refl f) h).symm

/-- Two equivalent normal forms are equal. -/
theorem isNF_unique {f g : Frac} (hf : IsNF f) (hg : IsNF g) (h : Frac.Eqv f g) : f = g := by
  rw [← hf, ← hg]
  exact nf_sound h

theorem isNF_of_parts {f : Frac} (h1 : (nf f).num = f.num) (h2 : (nf f).den = f.den) : IsNF f :=
  Frac.ext h1 h2

/-- The fraction `2/2`. -/
def twoTwo : Frac := ⟨ofN TreeN.two, TreeN.two, TreeN.zero_lt_succ _⟩

theorem twoTwo_not_isNF : ¬ IsNF twoTwo := fun h => by
  have e := (isNF_iff_minimal twoTwo).mp h Frac.one rfl
  cases e with
  | succ_le _ _ h' => exact nomatch h'

/-- **`nf` is not surjective onto all fractions.** -/
theorem nf_not_surjective : ¬ ∀ f : Frac, ∃ g, nf g = f := fun h =>
  twoTwo_not_isNF ((isNF_iff_image twoTwo).mpr (h twoTwo))

/-- Canonical fractions of rational values are normal forms. -/
theorem canonQ_isNF (x : TreeQ α) : IsNF (canonQ x) := by
  induction x using TreeQ.ind_mk with
  | h t => exact nf_idem _

theorem canonQ_ofF [TwoLetters α] (f : Frac) : canonQ (TreeQ.ofF (α := α) f) = nf f := by
  show nf (toFrac (ofFrac (α := α) f)) = nf f
  rw [toFrac_ofFrac]

theorem canonQ_ofF_isNF [TwoLetters α] {f : Frac} (h : IsNF f) : canonQ (TreeQ.ofF (α := α) f) = f :=
  (canonQ_ofF f).trans h

/-- **The image of `canonQ` is exactly the normal forms** (two letters). -/
theorem canonQ_image [TwoLetters α] (f : Frac) : (∃ x : TreeQ α, canonQ x = f) ↔ IsNF f :=
  ⟨fun ⟨x, hx⟩ => hx ▸ canonQ_isNF x, fun h => ⟨TreeQ.ofF f, canonQ_ofF_isNF h⟩⟩

theorem zero_isNF : IsNF Frac.zero := (isNF_iff_minimal _).mpr fun g _ =>
  TreeN.succ_le_of_lt g.pos

/-- Over the one-letter alphabet the normal form `0/1` is not a canonical value. -/
theorem unary_image_misses_zero : IsNF Frac.zero ∧ ¬ ∃ x : TreeQ UnitChild, canonQ x = Frac.zero := by
  refine ⟨zero_isNF, fun ⟨x, hx⟩ => ?_⟩
  revert hx
  induction x using TreeQ.ind_mk with
  | h t =>
    intro e
    have h2 := nf_eqv (toFrac t)
    rw [← canonQ_mk, e] at h2
    exact NumRep.unary_numer_ne_zero t (Frac.num_eq_zero_of_eqv_zero (Frac.eqv_symm h2))

/-! ## Item 13: arithmetic compatibility -/

theorem nf_add_compat (f g : Frac) : nf (Frac.add f g) = nf (Frac.add (nf f) (nf g)) :=
  nf_sound (Frac.add_resp (Frac.eqv_symm (nf_eqv f)) (Frac.eqv_symm (nf_eqv g)))

theorem nf_mul_compat (f g : Frac) : nf (Frac.mul f g) = nf (Frac.mul (nf f) (nf g)) :=
  nf_sound (Frac.mul_resp (Frac.eqv_symm (nf_eqv f)) (Frac.eqv_symm (nf_eqv g)))

theorem nf_neg_compat (f : Frac) : nf (Frac.neg f) = nf (Frac.neg (nf f)) :=
  nf_sound (Frac.neg_resp (Frac.eqv_symm (nf_eqv f)))

theorem neg_neg_frac (f : Frac) : Frac.neg (Frac.neg f) = f := Frac.ext (neg_neg f.num) rfl

/-- **Normalization commutes with negation.** -/
theorem nf_neg_comm (f : Frac) : nf (Frac.neg f) = Frac.neg (nf f) := by
  apply Eq.symm
  apply nf_unique (Frac.neg_resp (nf_eqv f))
  intro g hg
  have h1 : Frac.Eqv (Frac.neg g) f := by
    have := Frac.neg_resp hg
    rw [neg_neg_frac] at this
    exact this
  exact nf_minimal (g := Frac.neg g) h1

/-- The fraction `1/2`. -/
def half : Frac := ⟨ofN TreeN.one, TreeN.two, TreeN.zero_lt_succ _⟩

theorem half_isNF : IsNF half := isNF_of_parts (by decide +kernel) (by decide +kernel)

theorem half_add_half_not_isNF : ¬ IsNF (Frac.add half half) := fun h => by
  have e := (isNF_iff_minimal _).mp h Frac.one rfl
  cases e with
  | succ_le _ _ h' => exact nomatch h'

/-- The sum of two normal forms need not be a normal form. -/
theorem add_not_closed : ∃ f g : Frac, IsNF f ∧ IsNF g ∧ ¬ IsNF (Frac.add f g) :=
  ⟨half, half, half_isNF, half_isNF, half_add_half_not_isNF⟩

/-! ## Item 11: coprimality -/

/-- Divisibility in `TreeN`. -/
def DvdN (d n : TreeN) : Prop := ∃ k, n = k * d

/-- Coprimality: every common divisor is `one`. -/
def CoprimeN (m n : TreeN) : Prop := ∀ d, DvdN d m → DvdN d n → d = TreeN.one

theorem dvdN_zero (d : TreeN) : DvdN d TreeN.zero := ⟨TreeN.zero, rfl⟩

theorem dvdN_refl (d : TreeN) : DvdN d d := ⟨TreeN.one, (TreeN.one_mul d).symm⟩

theorem quotN_zero (d : TreeN) : quotN TreeN.zero d = TreeN.zero := rfl

theorem quotN_mul_of_dvd {n d : TreeN} (hd : PathLT TreeN.zero d) (h : DvdN d n) :
    quotN n d * d = n := by
  obtain ⟨k, rfl⟩ := h
  rw [quotN_mul k hd]

theorem absN_of_neg_zero {x : TreeZ} (h : x.neg = TreeN.zero) : absN x = x.pos := by
  show x.pos + x.neg = x.pos
  rw [h, TreeN.add_zero]

theorem absN_of_pos_zero {x : TreeZ} (h : x.pos = TreeN.zero) : absN x = x.neg := by
  show x.pos + x.neg = x.neg
  rw [h, TreeN.zero_add]

theorem dvd_parts {x : TreeZ} {d : TreeN} (h : DvdN d (absN x)) : DvdN d x.pos ∧ DvdN d x.neg := by
  rcases x.normal with hp | hn
  · rw [absN_of_pos_zero hp] at h
    rw [hp]
    exact ⟨dvdN_zero d, h⟩
  · rw [absN_of_neg_zero hn] at h
    rw [hn]
    exact ⟨h, dvdN_zero d⟩

/-- Exact signed division by a common divisor of the absolute value. -/
theorem quotZ_mul_of_dvd {x : TreeZ} {d : TreeN} (hd : PathLT TreeN.zero d) (h : DvdN d (absN x)) :
    quotZ x d * ofN d = x := by
  obtain ⟨hp, hn⟩ := dvd_parts h
  have hnorm : quotN x.pos d = TreeN.zero ∨ quotN x.neg d = TreeN.zero := by
    rcases x.normal with e | e
    · exact Or.inl (by rw [e]; rfl)
    · exact Or.inr (by rw [e]; rfl)
  have q1 : (quotZ x d).pos = quotN x.pos d := by
    show (TreeN.normPair (quotN x.pos d) (quotN x.neg d)).1 = _
    rw [normPair_of_normal hnorm]
  have q2 : (quotZ x d).neg = quotN x.neg d := by
    show (TreeN.normPair (quotN x.pos d) (quotN x.neg d)).2 = _
    rw [normPair_of_normal hnorm]
  obtain ⟨e1, e2⟩ := mul_ofN_parts (quotZ x d) d
  apply TreeZ.ext
  · rw [e1, q1, quotN_mul_of_dvd hd hp]
  · rw [e2, q2, quotN_mul_of_dvd hd hn]

theorem absN_mul_ofN (x : TreeZ) (k : TreeN) : absN (x * ofN k) = absN x * k := by
  obtain ⟨e1, e2⟩ := mul_ofN_parts x k
  show (x * ofN k).pos + (x * ofN k).neg = (x.pos + x.neg) * k
  rw [e1, e2, TreeN.right_distrib]

theorem le_self_add_eq {e x : TreeN} (h : PathLE (e + x) e) : x = TreeN.zero :=
  TreeN.eq_zero_of_add_eq_self (TreeN.le_antisymm h (TreeN.le_add e x))

/-- Normal form ⇒ coprime numerator and denominator. -/
theorem coprime_of_isNF {f : Frac} (h : IsNF f) : CoprimeN (absN f.num) f.den := by
  intro d ⟨j, hj⟩ ⟨e, he⟩
  have hdpos : PathLT TreeN.zero d := by
    apply TreeN.pos_of_ne_zero
    intro hz
    rw [hz, TreeN.mul_zero] at he
    exact TreeN.ne_zero_of_pos f.pos he
  have hepos : PathLT TreeN.zero e := by
    apply TreeN.pos_of_ne_zero
    intro hz
    rw [hz] at he
    exact TreeN.ne_zero_of_pos f.pos he
  have hq := quotZ_mul_of_dvd hdpos ⟨j, hj⟩
  let g : Frac := ⟨quotZ f.num d, e, hepos⟩
  have hg : Frac.Eqv g f := by
    show quotZ f.num d * ofN f.den = f.num * ofN e
    conv => rhs; rw [← hq]
    rw [he, ofN_mul, CSR.mul_assoc, CSR.mul_comm (ofN e) (ofN d)]
  have hle := (isNF_iff_minimal f).mp h g hg
  change PathLE f.den e at hle
  rw [he] at hle
  obtain ⟨d', rfl⟩ := TreeN.pos_iff_succ hdpos
  rw [TreeN.mul_comm, TreeN.succ_mul, TreeN.mul_comm] at hle
  have hz := le_self_add_eq hle
  rcases TreeN.mul_eq_zero hz with h1 | h1
  · exact absurd h1 (TreeN.ne_zero_of_pos hepos)
  · rw [h1]
    rfl

/-! ### The least admissible denominator divides every admissible denominator -/

theorem nfDen_le {f : Frac} {d : TreeN} (h : Adm f d) : PathLE (nfDen f) d :=
  firstTrue_le (admP f) (succ f.den) (decide_eq_true h)

/-- Admissible denominators are closed under differences. -/
theorem adm_sub {f : Frac} {d r : TreeN} (h1 : Adm f d) (h2 : Adm f (d + r)) (hr : r ≠ TreeN.zero) :
    Adm f r := by
  obtain ⟨_, a1, e1⟩ := h1
  obtain ⟨_, a2, e2⟩ := h2
  refine ⟨hr, a2 + -a1, ?_⟩
  rw [ofN_add, CSR.left_distrib, ← e1] at e2
  rw [CSR.right_distrib, e2, CSR.add_comm (a1 * ofN f.den), CSR.add_assoc, neg_mul,
    CRing.add_neg_cancel, CSR.add_zero]

theorem nfDen_dvd_aux (f : Frac) : ∀ n d : TreeN, PathLE d n → Adm f d → DvdN (nfDen f) d
  | [], d, hd, ha => by
    cases hd
    exact absurd rfl ha.1
  | c :: n, d, hd, ha => by
    rcases TreeN.eq_or_lt_of_le (nfDen_le ha) with he | hl
    · rw [← he]
      exact dvdN_refl _
    · obtain ⟨r, rfl⟩ := TreeN.exists_of_lt hl
      have hr : Adm f (succ r) := adm_sub (nfDen_adm f) ha (TreeN.succ_ne_zero r)
      have hrn : PathLE (succ r) n := by
        rw [cons_eq_succ] at hd
        apply TreeN.le_of_lt_succ
        exact TreeN.lt_of_lt_of_le (by
          rw [TreeN.add_comm]
          exact TreeN.lt_add_of_pos (nfDen_adm f |>.1 |> TreeN.pos_of_ne_zero)) hd
      obtain ⟨k, hk⟩ := nfDen_dvd_aux f n (succ r) hrn hr
      exact ⟨succ k, by rw [hk, TreeN.succ_mul]⟩

/-- **The least admissible denominator divides every admissible denominator.** -/
theorem nfDen_dvd {f : Frac} {d : TreeN} (h : Adm f d) : DvdN (nfDen f) d :=
  nfDen_dvd_aux f d d (TreeN.le_refl d) h

/-- Coprime numerator and denominator ⇒ normal form. -/
theorem isNF_of_coprime {f : Frac} (h : CoprimeN (absN f.num) f.den) : IsNF f := by
  obtain ⟨k, hk⟩ := nfDen_dvd (adm_den f)
  have hepos : PathLT TreeN.zero (nfDen f) := TreeN.pos_of_ne_zero (nfDen_adm f).1
  have hE : (nf f).num * ofN f.den = f.num * ofN (nfDen f) := nf_eqv f
  rw [hk, ofN_mul, ← CSR.mul_assoc] at hE
  have hnum : f.num = (nf f).num * ofN k :=
    (TreeZ.mul_right_cancel (ofN_ne_zero hepos) hE).symm
  have hk1 : k = TreeN.one := h k ⟨absN (nf f).num, by rw [hnum, absN_mul_ofN]⟩
    ⟨nfDen f, by rw [hk, TreeN.mul_comm]⟩
  rw [hk1, TreeN.one_mul] at hk
  exact (eq_of_eqv_den (Frac.eqv_symm (nf_eqv f)) hk).symm

/-- **Coprimality characterization of the canonical fractions.** -/
theorem isNF_iff_coprime (f : Frac) : IsNF f ↔ CoprimeN (absN f.num) f.den :=
  ⟨coprime_of_isNF, isNF_of_coprime⟩

/-- Canonical fractions of rational values have coprime numerator and denominator. -/
theorem canonQ_coprime (x : TreeQ α) : CoprimeN (absN (canonQ x).num) (canonQ x).den :=
  coprime_of_isNF (canonQ_isNF x)

end RatNF
end LocalStar
end
