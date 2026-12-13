import Finite_Sign.S4bBirthSpan

open CSR CRing TField TOField FinSum

namespace LocalStar

open FullLie

variable {b : TreeN}

theorem skew_mulC_swap {K L : COp b}
    (hK : IsSkewC K) (hL : IsSkewC L) (i j : Child b) :
    mulC K L j i = mulC L K i j := by
  change sumC b (fun z => K j z * L z i) =
    sumC b (fun z => L i z * K z j)
  apply sumC_congr
  intro z
  rw [hK j z, hL z i, neg_mul_neg, mul_comm]

theorem skew_rowS_neg_colS {K : COp b}
    (hK : IsSkewC K) (i : Child b) :
    rowS K i = -(colS K i) := by
  change sumC b (fun j => K i j) =
    -(sumC b (fun j => K j i))
  calc
    sumC b (fun j => K i j) =
        sumC b (fun j => -(K j i)) :=
      sumC_congr (fun j => hK i j)
    _ = -(sumC b (fun j => K j i)) :=
      sumC_neg b (fun j => K j i)

theorem skew_starC_swap {K L : COp b}
    (hK : IsSkewC K) (hL : IsSkewC L) (i j : Child b) :
    starC K L j i = starC L K i j := by
  calc
    starC K L j i = mulC K L j i + rowS K j * colS L i :=
      starC_eq K L j i
    _ = mulC L K i j + -(colS K j * colS L i) := by
      rw [skew_mulC_swap hK hL i j,
        skew_rowS_neg_colS hK j, neg_mul]
    _ = mulC L K i j + -(colS L i * colS K j) := by
      rw [mul_comm (colS K j) (colS L i)]
    _ = starC L K i j := by
      rw [starC_eq, skew_rowS_neg_colS hL i, neg_mul]

theorem starComm_skew {K L : COp b}
    (hK : IsSkewC K) (hL : IsSkewC L) :
    IsSkewC (starComm K L) := by
  intro i j
  change starC K L i j + -starC L K i j =
    -(starC K L j i + -starC L K j i)
  rw [skew_starC_swap hK hL j i,
    skew_starC_swap hL hK j i]
  exact (neg_sub_eq _ _).symm

theorem pairBirthSpan_starComm {K L : COp b}
    (hK : PairBirthSpan K) (hL : PairBirthSpan L) :
    PairBirthSpan (starComm K L) :=
  (pairBirthSpan_iff_skew _).2
    (starComm_skew (pairBirthSpan_skew hK) (pairBirthSpan_skew hL))

inductive BirthLieGen {b : TreeN} : COp b → Prop where
  | pair {i j : Child b} : i ≠ j → BirthLieGen (pairBirthOp i j)
  | zero : BirthLieGen zeroCO
  | add {A B : COp b} : BirthLieGen A → BirthLieGen B →
      BirthLieGen (addC A B)
  | smul (c : QStar) {A : COp b} : BirthLieGen A →
      BirthLieGen (smulC c A)
  | bracket {A B : COp b} : BirthLieGen A → BirthLieGen B →
      BirthLieGen (starComm A B)

theorem birthLieGen_pairSpan {M : COp b} (h : BirthLieGen M) :
    PairBirthSpan M := by
  induction h with
  | pair hij => exact PairBirthSpan.pair hij
  | zero => exact PairBirthSpan.zero
  | add hA hB ihA ihB => exact PairBirthSpan.add ihA ihB
  | smul c h ih => exact PairBirthSpan.smul c ih
  | bracket hA hB ihA ihB =>
    exact pairBirthSpan_starComm ihA ihB

theorem pairSpan_birthLieGen {M : COp b} (h : PairBirthSpan M) :
    BirthLieGen M := by
  induction h with
  | pair hij => exact BirthLieGen.pair hij
  | zero => exact BirthLieGen.zero
  | add hA hB ihA ihB => exact BirthLieGen.add ihA ihB
  | smul c h ih => exact BirthLieGen.smul c ih

theorem birthLieGen_iff_pairBirthSpan (M : COp b) :
    BirthLieGen M ↔ PairBirthSpan M :=
  ⟨birthLieGen_pairSpan, pairSpan_birthLieGen⟩

theorem birthLieGen_iff_skew (M : COp b) :
    BirthLieGen M ↔ IsSkewC M :=
  (birthLieGen_iff_pairBirthSpan M).trans (pairBirthSpan_iff_skew M)

end LocalStar

