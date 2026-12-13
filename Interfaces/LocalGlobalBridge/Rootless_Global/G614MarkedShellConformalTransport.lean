import Rootless_Global.G612HaarConformalCriterion

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r168WeightQ (n : TreeN) : QStar := 𝟙 + -inv (natCast (TreeN.succ n))

theorem r168WeightQ_mul_count (n : TreeN) :
    r168WeightQ n * natCast (TreeN.succ n) = natCast n := by
  unfold r168WeightQ
  rw [right_distrib,one_mul,neg_mul,inv_mul_cancel' (natCast_succ_ne_zero n)]
  change ((𝟙 : QStar) + natCast n) + -𝟙 = natCast n
  rw [add_comm 𝟙 (natCast n),add_assoc,add_neg_cancel,add_zero]

theorem r168WeightQ_pos (n : TreeN) (hn : TreeN.PathLT TreeN.zero n) : 𝟘 < r168WeightQ n := by
  have hp : r168WeightQ n = inv (natCast (TreeN.succ n)) * natCast n :=
    LocalStar.eq_inv_mul_of_mul_eq (natCast_succ_ne_zero n)
      ((mul_comm _ _).trans (r168WeightQ_mul_count n))
  rw [hp]
  exact mul_pos (inv_pos (natCast_pos (TreeN.zero_lt_succ n))) (natCast_pos hn)

theorem r168WeightQ_lt_one (n : TreeN) : r168WeightQ n < 𝟙 := by
  have h := TOField.neg_lt_neg (inv_pos (natCast_pos (K := QStar) (TreeN.zero_lt_succ n)))
  have h' := TOField.add_lt_add_left (𝟙 : QStar) h
  rw [neg_zero,add_zero] at h'
  exact h'

def r168ResidualWeightQ (n k : TreeN) : QStar :=
  r168WeightQ k * (𝟙 + -(r168WeightQ n * r168WeightQ k))

theorem r168ResidualWeightQ_pos (n k : TreeN) (hk : TreeN.PathLT TreeN.zero k) :
    𝟘 < r168ResidualWeightQ n k := by
  have hz := r168WeightQ_pos k hk
  have hle := mul_le_mul_of_nonneg_right (le_of_lt hz) (le_of_lt (r168WeightQ_lt_one n))
  rw [one_mul] at hle
  have hlt := lt_of_le_of_lt hle (r168WeightQ_lt_one k)
  have hp := TOField.add_lt_add_left (𝟙 : QStar) (TOField.neg_lt_neg hlt)
  rw [add_neg_cancel] at hp
  exact mul_pos hz hp

theorem r168OfQ_ne_zero {q : QStar} (h : q ≠ 𝟘) : TreeR.ofQ q ≠ 𝟘 :=
  fun he => h (TreeR.ofQ_injective (he.trans (TreeR.ofQ_zero (K := QStar)).symm))

theorem r168MarkedWeight_real (cs : List TreeN) :
    (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs = TreeR.ofQ (r168WeightQ (countL cs)) :=
  r164MarkedShell_factor cs

theorem r168MarkedResidual_real (ds es : List TreeN) :
    ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es) *
      (𝟙 + -((𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es))) =
      TreeR.ofQ (r168ResidualWeightQ (countL ds) (countL es)) := by
  rw [r168MarkedWeight_real ds,r168MarkedWeight_real es,← TreeR.ofQ_mul,← TreeR.ofQ_neg,
    ← TreeR.ofQ_one (K := QStar),← TreeR.ofQ_add,← TreeR.ofQ_mul] <;> rfl

def r168MarkedWeightInverse (cs : List TreeN) : TreeR QStar := TreeR.ofQ (inv (r168WeightQ (countL cs)))

def r168MarkedResidualInverse (ds es : List TreeN) : TreeR QStar :=
  TreeR.ofQ (inv (r168ResidualWeightQ (countL ds) (countL es)))

theorem r168MarkedWeightInverse_spec (cs : List TreeN) (hc : TreeN.PathLT TreeN.zero (countL cs)) :
    r168MarkedWeightInverse cs * (𝟙 + -r164MarkedShellReciprocal cs) = 𝟙 := by
  unfold r168MarkedWeightInverse
  rw [r168MarkedWeight_real,← TreeR.ofQ_mul,
    inv_mul_cancel' (LocalStar.ne_zero_of_pos (r168WeightQ_pos _ hc)),TreeR.ofQ_one]

theorem r168MarkedResidualInverse_spec (ds es : List TreeN) (he : TreeN.PathLT TreeN.zero (countL es)) :
    r168MarkedResidualInverse ds es * (((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es) *
      (𝟙 + -((𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es)))) = 𝟙 := by
  unfold r168MarkedResidualInverse
  rw [r168MarkedResidual_real,← TreeR.ofQ_mul,
    inv_mul_cancel' (LocalStar.ne_zero_of_pos (r168ResidualWeightQ_pos _ _ he)),TreeR.ofQ_one]

def r168MarkedTargetProjection (p w : OmegaNode TreeN.zero) (d : TreeN) (ds es : List TreeN)
    (U : OmegaHaarNamedEnergyCompletion p) :=
  let C := r165ShellMode p w d ds
  let D := r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))
  let Y := r168Residual p D C (𝟙 + -r164MarkedShellReciprocal es)
  r168DiagonalProjection p C Y (r168MarkedWeightInverse ds) (r168MarkedResidualInverse ds es) U

theorem r168Marked_conformalGain_iff (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hlast : TreeN.PathLT TreeN.zero (countL es)) :
    let w := omegaStep TreeN.zero v c
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let m := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let X := r168Residual p (r165ShellMode p v c cs) B a
    let PB := r168MarkedTargetProjection p w d ds es B
    let PX := r168MarkedTargetProjection p w d ds es X
    omegaHaarCompletion_pair p PB PB * omegaHaarCompletion_pair p X X =
      omegaHaarCompletion_pair p PX PX * omegaHaarCompletion_pair p B B ↔ a*m+m*z = 𝟙 := by
  dsimp only
  have hA : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs) ≠ 𝟘 := by
    rw [r168MarkedWeight_real]
    exact r168OfQ_ne_zero (LocalStar.ne_zero_of_pos (r168WeightQ_pos _ hb))
  have hM : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds) ≠ 𝟘 := by
    rw [r168MarkedWeight_real]
    exact r168OfQ_ne_zero (LocalStar.ne_zero_of_pos (r168WeightQ_pos _ hmid))
  have hZ : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es) ≠ 𝟘 := by
    rw [r168MarkedWeight_real]
    exact r168OfQ_ne_zero (LocalStar.ne_zero_of_pos (r168WeightQ_pos _ hlast))
  have hH : r164MarkedShellReciprocal ds ≠ 𝟘 :=
    r168OfQ_ne_zero (inv_ne_zero (natCast_succ_ne_zero _))
  have hN : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es) *
      (𝟙 + -((𝟙 + -r164MarkedShellReciprocal ds)*(𝟙 + -r164MarkedShellReciprocal es))) ≠ 𝟘 := by
    rw [r168MarkedResidual_real]
    exact r168OfQ_ne_zero (LocalStar.ne_zero_of_pos (r168ResidualWeightQ_pos _ _ hlast))
  obtain ⟨hB,_,hX⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨hC,_,hY⟩ := r168Marked_diagonal_target p (omegaStep TreeN.zero v c) d ds es hd he hm
  obtain ⟨hBC,hBY,hXC,hXY⟩ := r168Marked_diagonal_cross p v c d cs ds es hc hd he hv hm
  unfold r168MarkedTargetProjection
  exact r168DiagonalGain_iff p _ _ _ _ _ _ _ _ _ _ hA hZ hH hM hN
    (r168MarkedWeightInverse_spec ds hmid) (r168MarkedResidualInverse_spec ds es hlast)
    hB hX hC hY hBC hBY hXC hXY

end Rootless
end LocalStar
