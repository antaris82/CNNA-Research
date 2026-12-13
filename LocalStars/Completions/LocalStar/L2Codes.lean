module

public import LocalStar.CompTransfer

@[expose] public section

/-!
# Task 08 — §D. An explicit dense code family for the `ℓ²` form

`l2_denseCodes b : DenseCodes (l2Form b)` (every `b`, no hypothesis): the explicit sequence
`codePot : TreeN → FinPot b` decodes a code `m` into a depth `n`, a precision `j` and a list code
`s`, and assigns to the vertices of the full subtree `T_n` (in the order of its vertex list) the
dyadic values `(a - c) · 2^{-j}` read off `s` by iterated `pairDec`.  Every finitely supported
potential `u` is `ℓ²`-approximated: take `n = dep u`, a precision `j = k + J` with
`#T_n ≤ J`, and a code reproducing dyadic approximants of the finitely many values `u(x)`,
`x ∈ T_n` (`exists_code_list`, induction on the vertex list; no choice).

Consequently the hypothesis `DenseCodes (l2Form b)` of `CompTransfer` is discharged, and
`LocatedChoice QStar` (equivalently `SequenceLifting QStar`, implied by `BinaryChoice`) alone gives
completeness of `L2C b`, `FormClosed b`, and completeness of the energy completion for `b ≥ 2`.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ maxN)
open Word (depth)

namespace LocalStar

namespace Energy

open Scalar FTree Ground

variable {b : TreeN}

/-! ## Dyadic values -/

/-- The dyadic value of code `h` at precision `j`. -/
def codeVal (j h : TreeN) : QStar := dyad j (pairDec h).1 (pairDec h).2

/-- Every rational is within `eps j` of a dyadic `(a - c) · eps j`. -/
theorem exists_dyad_rat (q : QStar) (j : TreeN) : ∃ a c : TreeN, abs (dyad j a c + -q) ≤ eps j := by
  obtain ⟨a, c, hac⟩ := exists_floor (q * natCast (twoPow j))
  refine ⟨a, c, ?_⟩
  have hq' : q * natCast (twoPow j) * eps j = q := by
    rw [mul_assoc, natCast_twoPow_mul_eps, mul_one]
  have e : dyad j a c + -q = (natCast a + -natCast c + -(q * natCast (twoPow j))) * eps j := by
    unfold dyad
    rw [CRing.sub_mul (natCast a + -natCast c) (q * natCast (twoPow j)) (eps j), hq']
  rw [e, abs_mul, abs_of_pos (eps_pos _)]
  have := TOField.mul_le_mul_of_nonneg_right (eps_nonneg (K := QStar) j) hac
  rw [one_mul] at this
  exact this

theorem exists_codeVal (q : QStar) (j : TreeN) : ∃ h, abs (codeVal j h + -q) ≤ eps j := by
  obtain ⟨a, c, hac⟩ := exists_dyad_rat q j
  obtain ⟨h, hh⟩ := pairDec_surj a c
  refine ⟨h, ?_⟩
  unfold codeVal
  rw [hh]
  exact hac

/-! ## Decoding a list code along a vertex list -/

/-- Values along the list `L`, read from the list code `s` (first occurrence wins). -/
def fnOf (j : TreeN) : List (Word (Child b)) → TreeN → Word (Child b) → QStar
  | [], _, _ => 𝟘
  | x :: L, s, y => if y = x then codeVal j (pairDec s).1 else fnOf j L (pairDec s).2 y

theorem fnOf_vanish (j : TreeN) :
    ∀ (L : List (Word (Child b))) (s : TreeN) (y : Word (Child b)), ¬ InL y L → fnOf j L s y = 𝟘
  | [], _, _, _ => rfl
  | x :: L, s, y, hy => by
    have hne : ¬ y = x := fun h => hy (Or.inl h)
    show (if y = x then codeVal j (pairDec s).1 else fnOf j L (pairDec s).2 y) = 𝟘
    rw [ite_eq_right hne]
    exact fnOf_vanish j L _ y (fun h => hy (Or.inr h))

/-- **Finite approximation by a list code** (induction on the list; no choice). -/
theorem exists_code_list (j : TreeN) (g : Word (Child b) → QStar) :
    ∀ L : List (Word (Child b)), ∃ s, ∀ y, InL y L → abs (fnOf j L s y + -g y) ≤ eps j
  | [] => ⟨TreeN.zero, fun _ hy => False.elim hy⟩
  | x :: L => by
    obtain ⟨h, hh⟩ := exists_codeVal (g x) j
    obtain ⟨s', hs'⟩ := exists_code_list j g L
    obtain ⟨s, hs⟩ := pairDec_surj h s'
    refine ⟨s, fun y hy => ?_⟩
    show abs ((if y = x then codeVal j (pairDec s).1 else fnOf j L (pairDec s).2 y) + -g y) ≤ eps j
    rw [hs]
    by_cases hyx : y = x
    · rw [ite_eq_left hyx, hyx]
      exact hh
    · rw [ite_eq_right hyx]
      exact hs' y (hy.resolve_left hyx)

/-! ## The code family -/

/-- The decoded depth of a code. -/
def codeDepth (m : TreeN) : TreeN := (pairDec m).1

/-- The decoded precision of a code. -/
def codePrec (m : TreeN) : TreeN := (pairDec (pairDec m).2).1

/-- The decoded list code of a code. -/
def codeList (m : TreeN) : TreeN := (pairDec (pairDec m).2).2

/-- **The explicit code family** `TreeN → F₀(b)`. -/
def codePot (b : TreeN) (m : TreeN) : FinPot b where
  fn := fnOf (codePrec m) (Tfull b (codeDepth m)).verts (codeList m)
  supp := (Tfull b (codeDepth m)).verts
  vanish := fun x hx => fnOf_vanish _ _ _ x hx

/-! ## The `ℓ²` budget -/

theorem mul_self_le_of_abs_le {a e : QStar} (h : abs a ≤ e) : a * a ≤ e * e := by
  have e1 : a * a = abs a * abs a := by
    rw [← abs_mul, abs_of_zero_le (mul_self_nonneg a)]
  rw [e1]
  exact TOField.mul_le_mul (abs_nonneg a) h (abs_nonneg a) h

theorem sq_budget {C : QStar} (k J : TreeN) (hC0 : 𝟘 ≤ C) (hC : C ≤ natCast J) :
    C * (eps (k + J) * eps (k + J)) ≤ eps k * eps k := by
  have hd0 : (𝟘 : QStar) ≤ eps J := eps_nonneg J
  have hdd : eps (K := QStar) J * eps J ≤ eps J := by
    have := TOField.mul_le_mul_of_nonneg_left hd0 (eps_le_one (K := QStar) J)
    rw [mul_one] at this
    exact this
  have hCd : C * eps J ≤ 𝟙 := by
    have h1 : natCast (K := QStar) J ≤ natCast (twoPow J) :=
      natCast_le (TreeN.le_of_lt (lt_twoPow J))
    have h2 := TOField.mul_le_mul_of_nonneg_right hd0 (TOField.le_trans hC h1)
    rw [natCast_twoPow_mul_eps] at h2
    exact h2
  have hkk : (𝟘 : QStar) ≤ eps k * eps k := mul_self_nonneg _
  have e1 : eps (K := QStar) (k + J) * eps (k + J) = (eps k * eps k) * (eps J * eps J) := by
    rw [eps_add, mul_assoc, mul_left_comm (eps J) (eps k) (eps J), ← mul_assoc]
  rw [e1]
  have s1 : C * ((eps k * eps k) * (eps J * eps J)) ≤ C * ((eps k * eps k) * eps J) :=
    TOField.mul_le_mul_of_nonneg_left hC0 (TOField.mul_le_mul_of_nonneg_left hkk hdd)
  have e2 : C * ((eps k * eps k) * eps J) = (C * eps J) * (eps k * eps k) := by
    rw [mul_comm (eps k * eps k) (eps J), ← mul_assoc]
  rw [e2] at s1
  have s2 := TOField.mul_le_mul_of_nonneg_right hkk hCd
  rw [one_mul] at s2
  exact TOField.le_trans s1 s2

/-- **Dense codes for the `ℓ²` form** (every `b`; no hypothesis). -/
theorem l2_denseCodes (b : TreeN) : DenseCodes (l2Form b) := by
  refine ⟨codePot b, fun u k => ?_⟩
  let n := u.dep
  let C : QStar := sumL (Tfull b n).verts (fun _ => 𝟙)
  let J := archBound C
  let j := k + J
  obtain ⟨s, hs⟩ := exists_code_list j u.fn (Tfull b n).verts
  obtain ⟨r, hr⟩ := pairDec_surj j s
  obtain ⟨m, hm⟩ := pairDec_surj n r
  refine ⟨m, ?_⟩
  have hdep : codeDepth m = n := by unfold codeDepth; rw [hm]
  have hprec : codePrec m = j := by unfold codePrec; rw [hm]; show (pairDec r).1 = j; rw [hr]
  have hlist : codeList m = s := by unfold codeList; rw [hm]; show (pairDec r).2 = s; rw [hr]
  have hfn : ∀ x, (codePot b m).fn x = fnOf j (Tfull b n).verts s x := fun x => by
    show fnOf (codePrec m) (Tfull b (codeDepth m)).verts (codeList m) x = _
    rw [hdep, hprec, hlist]
  let w := u.sub (codePot b m)
  have hw : VanishFrom w.fn (succ n) := fun x hx => by
    show u.fn x + -(codePot b m).fn x = 𝟘
    rw [u.vanishFrom x hx, hfn x, fnOf_vanish _ _ _ x (fun h =>
      TreeN.not_lt_of_le ((Tfull_mem n x).mp h) (TreeN.lt_of_succ_le hx)), neg_zero, add_zero]
  show pair0 w w ≤ eps k * eps k
  rw [pair0_eq hw]
  unfold pairT
  have hterm : ∀ x, InL x (Tfull b n).verts → w.fn x * w.fn x ≤ 𝟙 * (eps j * eps j) := by
    intro x hx
    rw [one_mul]
    apply mul_self_le_of_abs_le
    show abs (u.fn x + -(codePot b m).fn x) ≤ eps j
    rw [hfn x, abs_sub_comm]
    exact hs x hx
  refine TOField.le_trans (sumL_le hterm) ?_
  rw [sumL_mul_right]
  exact sq_budget k J (sumL_nonneg fun _ _ => TOField.zero_le_one) (le_archBound C)

/-! ## Consequences: no remaining code hypothesis -/

/-- **`ℓ²` completeness from scalar located choice.** -/
theorem l2_complete_of_locatedChoice' (hL : LocatedChoice QStar) : CompComplete (l2Form b) :=
  l2_complete_of_locatedChoice hL (l2_denseCodes b)

/-- **Closedness of the energy form in the form norm, from scalar located choice** (every `b`). -/
theorem formClosed_of_locatedChoice' (hL : LocatedChoice QStar) : FormClosed b :=
  formClosed_of_locatedChoice hL (l2_denseCodes b)

/-- **Energy completion, `b ≥ 2`, from scalar located choice.** -/
theorem he_complete_of_locatedChoice' (hb : PathLT TreeN.one b) (hL : LocatedChoice QStar) :
    CompComplete (energyForm b) :=
  he_complete_of_locatedChoice hb hL (l2_denseCodes b)

/-- The same from binary countable choice. -/
theorem l2_complete_of_binaryChoice (hB : BinaryChoice) : CompComplete (l2Form b) :=
  l2_complete_of_locatedChoice' (locatedChoice_of_binaryChoice hB)

theorem formClosed_of_binaryChoice (hB : BinaryChoice) : FormClosed b :=
  formClosed_of_locatedChoice' (locatedChoice_of_binaryChoice hB)

theorem he_complete_of_binaryChoice (hb : PathLT TreeN.one b) (hB : BinaryChoice) :
    CompComplete (energyForm b) :=
  he_complete_of_locatedChoice' hb (locatedChoice_of_binaryChoice hB)

/-- **Exact position of `ℓ²` completeness** (every `b`):
`LocatedChoice QStar → CompComplete (l2Form b) → TreeR.UnrestrictedCompleteness QStar`. -/
theorem l2_complete_between (b : TreeN) :
    (LocatedChoice QStar → CompComplete (l2Form b)) ∧
      (CompComplete (l2Form b) → TreeR.UnrestrictedCompleteness QStar) :=
  l2_sandwich (l2_denseCodes b)

/-- The representative-lifting form: scalar sequence lifting gives `ℓ²` completeness. -/
theorem l2_complete_of_seqLifting (h : SequenceLifting QStar) : CompComplete (l2Form b) :=
  l2_complete_of_locatedChoice' (locatedChoice_of_seqLifting h)

end Energy

end LocalStar

end
