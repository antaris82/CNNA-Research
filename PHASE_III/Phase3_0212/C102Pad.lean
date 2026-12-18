import Phase3_0212.C102Split
import Phase3_0212.PaddingDefect
-- CL-102 (claim 504245a3009847319eb431f2a951d278): accepted candidate file candidates/CL-102/504245a3009847319eb431f2a951d278/C102Pad.lean, body verbatim; integrated as native module Phase3_0212.C102Pad; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless ChildModule OmegaModule

namespace C102

abbrev old (k : TreeN) := r248Arity k
abbrev appended (b : TreeN) := Child.last UnitChild.only b

def pull {b : TreeN} (y : F QStar (TreeN.succ b)) : F QStar b :=
  fun c => y (Child.inclSucc c)

theorem pad_appended {b : TreeN} (x : F QStar b) : padSucc x (appended b) = 𝟘 :=
  pad_ge x (TreeN.lt_irrefl b)

theorem pull_pad {b : TreeN} (x : F QStar b) : pull (padSucc x) = x := by
  funext j
  exact pad_lt x j.lt

theorem pad_pull {b : TreeN} (y : F QStar (TreeN.succ b)) (h : y (appended b) = 𝟘) :
    padSucc (pull y) = y := by
  funext j
  cases Child.decomp UnitChild.only j with
  | old i e =>
    subst j
    exact pad_lt (pull y) i.lt
  | new e =>
    subst j
    exact (pad_appended (pull y)).trans h.symm

private theorem pull_balanced {b : TreeN} (y : F QStar (TreeN.succ b))
    (hy : InS y) (hz : y (appended b) = 𝟘) : InS (pull y) := by
  change coordSum (pull y) = 𝟘
  rw [← ChildModule.PaddingDefect.sum_padTo (TreeN.le_of_lt (TreeN.lt_succ_self b)) (pull y),
    ChildModule.PaddingDefect.padTo_succ,pad_pull y hz]
  exact hy

theorem pad_onto_zero {b : TreeN} (y : F QStar (TreeN.succ b)) :
    (InS y ∧ y (appended b) = 𝟘) ↔
      ∃ x : F QStar b, (InS x ∧ padSucc x = y) ∧
        ∀ x' : F QStar b, (InS x' ∧ padSucc x' = y) → x' = x := by
  constructor
  · intro ⟨hy,hz⟩
    have hp := pad_pull y hz
    have hx := pull_balanced y hy hz
    refine ⟨pull y,⟨hx,hp⟩,?_⟩
    intro x h
    exact (pull_pad x).symm.trans (congrArg pull h.2)
  · rintro ⟨x, ⟨hx, h⟩, _⟩
    rw [← h]
    exact ⟨padSucc_inS hx,pad_appended x⟩

def pairRatio (k : TreeN) : QStar :=
  inv (r249P (TreeN.succ k) * r249M k) * (r249P k * r249P k)

private theorem factor_times (k : TreeN) : factor k * r249P k = r249M k := by
  have hp : r249P k ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ k)
  unfold factor
  rw [right_distrib,one_mul,neg_mul,inv_mul_cancel' hp,r249_p_minus_one]

theorem factor_adjacent (k : TreeN) :
    factor (TreeN.succ k) = pairRatio k * factor k := by
  let p := r249P (TreeN.succ k)
  let q := r249P k
  let m := r249M k
  let f := factor (TreeN.succ k)
  let g := factor k
  have hp : p ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ (TreeN.succ k))
  have hm : m ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) k
  have hfp : f*p = q := factor_times (TreeN.succ k)
  have hgq : g*q = m := factor_times k
  have h : (p*m)*f = (q*q)*g := by
    calc
      _ = m*(f*p) := by rw [mul_comm p m,mul_assoc,mul_comm p f]
      _ = m*q := by rw [hfp]
      _ = _ := by rw [mul_comm (q*q) g,← mul_assoc,hgq]
  have ht := congrArg (fun z : QStar => inv (p*m) * z) h
  rw [← mul_assoc (inv (p*m)) (p*m) f,inv_mul_cancel' (TField.mul_ne_zero' hp hm),one_mul,
    ← mul_assoc] at ht
  exact ht

theorem pad_pair_factorQ (k : TreeN) (x y : F QStar (old k)) :
    qpair (TreeN.succ k) (pad (padSucc x)) (pad (padSucc y)) =
      pairRatio k * qpair k (pad x) (pad y) := by
  have h : dot (padSucc x) (padSucc y) = dot x y := by
    exact ChildModule.PaddingDefect.dot_padTo
      (TreeN.le_of_lt (TreeN.lt_succ_self (old k))) x y
  unfold qpair
  rw [factor_adjacent,mul_assoc]
  apply congrArg (fun z : QStar => pairRatio k * z)
  apply congrArg (fun z : QStar => factor k * z)
  calc
    _ = dot (padSucc x) (padSucc y) := by
      apply FinSum.sumC_congr
      intro j
      rw [pad_lt _ j.lt,pad_lt _ j.lt]
    _ = _ := h
    _ = _ := by
      apply FinSum.sumC_congr
      intro j
      rw [pad_lt _ j.lt,pad_lt _ j.lt]

private theorem balanced_pad {k : TreeN} {x : F QStar (old k)} (hx : InS x) :
    balanced k (pad x) := by
  unfold balanced
  rw [show FinSum.sumC (old k) (fun i => pad x i.idx) = coordSum x by
    apply FinSum.sumC_congr
    intro j
    exact pad_lt x j.lt]
  exact hx

theorem actual_appended_read (o : N) (k : TreeN) (y : F QStar (old (TreeN.succ k)))
    (hy : InS y) :
    omegaHaarCompletion_pair o (r249Block o (TreeN.succ k) [] (pad y))
      (r249Eval o (TreeN.succ k) [] (appended (old k))) = ofQ (y (appended (old k))) := by
  exact (r249_eval_pair o (TreeN.succ k) [] _ _ (balanced_pad hy)).trans
    (congrArg ofQ (pad_lt y (appended (old k)).lt))

theorem actual_zero_read_iff (o : N) (k : TreeN) (y : F QStar (old (TreeN.succ k)))
    (hy : InS y) :
    omegaHaarCompletion_pair o (r249Block o (TreeN.succ k) [] (pad y))
      (r249Eval o (TreeN.succ k) [] (appended (old k))) = 𝟘 ↔ y (appended (old k)) = 𝟘 := by
  rw [actual_appended_read o k y hy,← ofQ_zero]
  exact ⟨ofQ_injective,congrArg ofQ⟩

theorem actual_pad_pair (o : N) (k : TreeN) (x y : F QStar (old k))
    (hx : InS x) (hy : InS y) :
    omegaHaarCompletion_pair o (r249Block o (TreeN.succ k) [] (pad (padSucc x)))
      (r249Block o (TreeN.succ k) [] (pad (padSucc y))) =
    ofQ (pairRatio k) * omegaHaarCompletion_pair o (r249Block o k [] (pad x)) (r249Block o k [] (pad y)) := by
  rw [actual_qpair o (TreeN.succ k) _ _ (balanced_pad (padSucc_inS hx)) (balanced_pad (padSucc_inS hy)),
    actual_qpair o k _ _ (balanced_pad hx) (balanced_pad hy),pad_pair_factorQ,ofQ_mul]

theorem binary_appended_zero (y : F QStar (old TreeN.zero))
    (hy : InS y) (hz : y (appended TreeN.one) = 𝟘) : ∀ j, y j = 𝟘 := by
  have he := pad_pull (b := TreeN.one) y hz
  have hs : InS (pull (b := TreeN.one) y) := pull_balanced y hy hz
  have h0 : ∀ i, pull (b := TreeN.one) y i = 𝟘 := by
    intro j
    cases Child.decomp UnitChild.only j with
    | old i _ => exact (Child.zero_empty i).elim
    | new e =>
      subst j
      have e := FinSum.sumC_cons UnitChild.only ([] : TreeN) (pull (b := TreeN.one) y)
      rw [FinSum.sumC_nil,zero_add] at e
      exact e.symm.trans hs
  intro i
  rw [← he]
  cases TreeN.decLT i.idx TreeN.one with
  | isTrue h => exact (pad_lt (pull y) h).trans (h0 _)
  | isFalse h => exact pad_ge (pull y) h

end C102
