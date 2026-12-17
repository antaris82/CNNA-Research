import Phase3_0212.NativeCompositionCore
import Phase3_0212.ThreeSevenNonsquare
-- CL-27 (claim 5552422826914b14a2b3864e80670f31): accepted candidate NativeFourObstruction.lean, body verbatim, intra-candidate imports renamed to Phase3_0212; integrated as native module Phase3_0212.NativeFourObstruction.

open CSR CRing TField

namespace LocalStar.CNNA27

abbrev twoPath : TreeN := E (E [])
abbrev threePath : TreeN := E twoPath

private theorem skew_diagonal_zero (x : QStar) (h : x = -x) : x = 𝟘 := by
  apply mul_left_cancel' LocalStar.two_ne_zero'
  rw [right_distrib,one_mul]
  have z : x+x = 𝟘 := calc
    x+x = x + -x := congrArg (fun y => x+y) h
    _ = 𝟘 := add_neg_cancel x
  rw [z,mul_zero]

theorem native_four_diagonal_no_composition : ¬ Nonempty (Composition threePath threeQ) := by
  rintro ⟨c⟩
  let i : Child twoPath := Z (E [])
  let j : Child twoPath := S (Z [])
  have hp : (threeQ : QStar) ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
  have hd := skew_diagonal_zero (A c i i) (a_skew hp c i i)
  have hc := a_gram hp c i i
  rw [ite_eq_left rfl] at hc
  change FinSum.sumC twoPath (fun k => A c k i * A c k i) = threeQ at hc
  rw [FinSum.sumC_first,FinSum.sumC_first,FinSum.sumC_nil] at hc
  change A c i i * A c i i + (A c j i * A c j i+𝟘) = threeQ at hc
  rw [hd,zero_mul,zero_add,add_zero] at hc
  exact three_not_square (A c j i) hc

end LocalStar.CNNA27
