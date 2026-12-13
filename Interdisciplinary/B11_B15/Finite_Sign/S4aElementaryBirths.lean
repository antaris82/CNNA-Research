import Finite_Sign.S3BirthBrackets

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

theorem pairBirthData {i j : Child b} (hij : i ≠ j) :
    BirthData (single i) (pairSel i j) j := by
  constructor
  · intro k hk
    exact single_sub_pairSel i j k hk
  · exact diff_pair_single hij

def pairBirthOp (i j : Child b) : COp b :=
  birthOp (single i) (pairSel i j)

def pairBirthFull (i j : Child b) : Op b :=
  birthFull (single i) (pairSel i j)

theorem pairBirthOp_eq_wedge {i j : Child b} (hij : i ≠ j) :
    pairBirthOp i j = cwedge (ind1 (single j)) (ind1 (single i)) :=
  birthOp_eq_wedge (pairBirthData hij)

theorem pairBirthOp_entry {i j : Child b} (hij : i ≠ j)
    (k l : Child b) :
    pairBirthOp i j k l =
      delta j 𝟙 k * delta i 𝟙 l +
        -(delta i 𝟙 k * delta j 𝟙 l) := by
  rw [pairBirthOp_eq_wedge hij]
  change ind (single j k) * ind (single i l) +
      -(ind (single i k) * ind (single j l)) = _
  rw [ind_single j k, ind_single i l, ind_single i k, ind_single j l]

theorem pairBirthOp_skew {i j : Child b} (hij : i ≠ j) :
    IsSkewC (pairBirthOp i j) :=
  birthOp_skew (pairBirthData hij)

theorem pairBirthOp_new_old {i j : Child b} (hij : i ≠ j) :
    pairBirthOp i j j i = 𝟙 :=
  birthOp_orientation (pairBirthData hij) (single_self i)

theorem pairBirthOp_nonzero {i j : Child b} (hij : i ≠ j) :
    ¬ ∀ k l, pairBirthOp i j k l = 𝟘 :=
  birthOp_nonzero (pairBirthData hij) (single_self i)

theorem pairBirthFull_comp (i j : Child b) :
    comp (pairBirthFull i j) = pairBirthOp i j :=
  birthFull_comp (single i) (pairSel i j)

theorem pairBirthFull_doubleZero (i j : Child b) :
    FullLie.DoubleZero (pairBirthFull i j) :=
  birthFull_doubleZero (single i) (pairSel i j)

theorem pairBirthFull_skew (i j : Child b) :
    IsSkew (pairBirthFull i j) :=
  birthFull_skew (single i) (pairSel i j)

theorem pairBirthOp_star_bracket (i j k l : Child b) :
    FullLie.starComm (pairBirthOp i j) (pairBirthOp k l) =
      comp (comm (pairBirthFull i j) (pairBirthFull k l)) :=
  birthOp_star_bracket (single i) (pairSel i j) (single k) (pairSel k l)

theorem pairBirthFull_pair_bracket_lieGen (i j k l : Child b) :
    LieGen RespFam (comm (pairBirthFull i j) (pairBirthFull k l)) :=
  birthFull_pair_bracket_lieGen (single i) (pairSel i j) (single k) (pairSel k l)

end LocalStar

