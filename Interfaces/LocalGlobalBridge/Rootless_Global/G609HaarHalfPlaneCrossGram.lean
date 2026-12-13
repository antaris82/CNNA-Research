import Rootless_Global.G608HaarAdjacentPlaneCrossGram

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r167MarkedHalfMode_product (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs)
    (hangle : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs) * (𝟙 + -r164MarkedShellReciprocal ds) =
      TreeR.ofQ (eps (K := QStar) TreeN.one)) :
    r164MarkedShellProjector p v cs (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r165ShellMode p v c cs)) =
      omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) (r165ShellMode p v c cs) := by
  have h := r164MarkedShell_adjacent_angle p v c cs ds hc hd hv
  dsimp only at h
  rw [r164MarkedShellProjector_idem p v cs hc,hangle] at h
  exact h

theorem r167MarkedHalfMode_complex (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs)
    (hangle : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs) * (𝟙 + -r164MarkedShellReciprocal ds) =
      TreeR.ofQ (eps (K := QStar) TreeN.one)) :
    r165ShellComplex p v c cs ds (r165ShellMode p v c cs) =
      omegaHaarCompletion_difference p (r165ShellMode p v c cs)
        (omegaHaarCompletion_scale p (omegaRealTwo * (𝟙 + -r164MarkedShellReciprocal cs))
          (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c)))) := by
  unfold r165ShellComplex
  rw [r165HalfMode_complex p _ _ (r165ShellMode p v c cs) (r164MarkedShellProjector_idem p v cs hc _)
    (r167MarkedHalfMode_product p v c cs ds hc hd hv hangle)]
  have h := r167MarkedShell_transfer p v c cs ds hc hd (r163EdgeUnit p (v,c))
  rw [r167MarkedShell_mode_coord_self p v cs hc (v,c) (r167MarkedShell_outgoing_mem v c cs hv)] at h
  change r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r165ShellMode p v c cs) = _ at h
  rw [h,omegaHaarCompletion_scale_mul]

def r167BinaryWeightQ : QStar := 𝟙 + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one)))

def r167TernaryWeightQ : QStar := 𝟙 + -inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))

def r167QuarterQ : QStar := inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))

def r167CrossMagnitudeQ : QStar := r167BinaryWeightQ * r167QuarterQ

theorem r167BinaryWeight_real (cs : List TreeN) (hc : countL cs = TreeN.succ TreeN.one) :
    (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs = TreeR.ofQ r167BinaryWeightQ := by
  rw [r164MarkedShell_factor,hc] <;> rfl

theorem r167TernaryWeight_real (ds : List TreeN) (hd : countL ds = TreeN.succ (TreeN.succ TreeN.one)) :
    (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds = TreeR.ofQ r167TernaryWeightQ := by
  rw [r164MarkedShell_factor,hd] <;> rfl

theorem r167Quarter_real (ds : List TreeN) (hd : countL ds = TreeN.succ (TreeN.succ TreeN.one)) :
    r164MarkedShellReciprocal ds = TreeR.ofQ r167QuarterQ := by
  unfold r164MarkedShellReciprocal
  rw [hd] <;> rfl

theorem r167Two_real : omegaRealTwo = TreeR.ofQ (𝟙 + 𝟙 : QStar) := by
  unfold omegaRealTwo
  rw [TreeR.ofQ_add,TreeR.ofQ_one]

theorem r167CrossScalar_neg_cert :
    r167CrossMagnitudeQ + -(((𝟙+𝟙) * r167BinaryWeightQ) * r167QuarterQ) = -r167CrossMagnitudeQ := by
  unfold r167CrossMagnitudeQ
  rw [right_distrib,one_mul,right_distrib,neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem r167CrossScalar_both_cert :
    -r167CrossMagnitudeQ +
      -(((𝟙+𝟙) * r167TernaryWeightQ) * (-(((𝟙+𝟙) * r167BinaryWeightQ) * (r167QuarterQ * r167BinaryWeightQ)))) =
      r167CrossMagnitudeQ := by
  have hBT : r167BinaryWeightQ * r167TernaryWeightQ = eps TreeN.one := r164BinaryTernaryShell_factorQ
  have htwo : ((𝟙 : QStar) + 𝟙) * eps TreeN.one = 𝟙 := by
    rw [right_distrib,one_mul]
    exact (eps_succ_add (K := QStar) TreeN.zero).trans eps_zero
  have hpoly : ((𝟙 + 𝟙) * r167TernaryWeightQ) * (((𝟙 + 𝟙) * r167BinaryWeightQ) * (r167QuarterQ * r167BinaryWeightQ)) =
      ((𝟙 + 𝟙) * (r167BinaryWeightQ * r167TernaryWeightQ)) * ((𝟙 + 𝟙) * (r167BinaryWeightQ * r167QuarterQ)) := by
    simp only [mul_comm,mul_left_comm]
  unfold r167CrossMagnitudeQ
  rw [mul_neg,neg_neg,hpoly,hBT,htwo,one_mul,right_distrib,one_mul,← add_assoc,neg_add_cancel,zero_add]

theorem r167BinaryTernaryBinary_crossGram (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one))
    (h2' : countL es = TreeN.succ TreeN.one) :
    let w := omegaStep TreeN.zero v c
    let U := r165ShellMode p v c cs
    let V := r165ShellMode p w d ds
    let JU := r165ShellComplex p v c cs ds U
    let JV := r165ShellComplex p w d ds es V
    omegaHaarCompletion_pair p U V = TreeR.ofQ r167CrossMagnitudeQ ∧
    omegaHaarCompletion_pair p U JV = TreeR.ofQ r167CrossMagnitudeQ ∧
    omegaHaarCompletion_pair p JU V = -TreeR.ofQ r167CrossMagnitudeQ ∧
    omegaHaarCompletion_pair p JU JV = TreeR.ofQ r167CrossMagnitudeQ := by
  dsimp only
  let w := omegaStep TreeN.zero v c
  let x := omegaStep TreeN.zero w d
  let A := r165ShellMode p v c cs
  let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
  let C := r165ShellMode p w d ds
  let D := r164MarkedShellProjector p x es (r163EdgeUnit p (w,d))
  let JA := r165ShellComplex p v c cs ds A
  let JC := r165ShellComplex p w d ds es C
  change omegaHaarCompletion_pair p A C = TreeR.ofQ r167CrossMagnitudeQ ∧
    omegaHaarCompletion_pair p A JC = TreeR.ofQ r167CrossMagnitudeQ ∧
    omegaHaarCompletion_pair p JA C = -TreeR.ofQ r167CrossMagnitudeQ ∧
    omegaHaarCompletion_pair p JA JC = TreeR.ofQ r167CrossMagnitudeQ
  have hAC : omegaHaarCompletion_pair p A C = TreeR.ofQ r167CrossMagnitudeQ := by
    dsimp only [A,C,w]
    rw [r167AdjacentPlane_first_first p v c d cs ds hc hd hv hm,r167BinaryWeight_real cs h2,r167Quarter_real ds h3,← TreeR.ofQ_mul] <;> rfl
  have hAD : omegaHaarCompletion_pair p A D = 𝟘 :=
    r167MarkedShell_twoStep_pair_zero p v c d cs es hc he (r163EdgeUnit p (v,c)) (r163EdgeUnit p (w,d))
  have hBC : omegaHaarCompletion_pair p B C = TreeR.ofQ r167QuarterQ :=
    (r167MiddleShell_modes_pair p v c d ds hd hm).trans (r167Quarter_real ds h3)
  have hBD : omegaHaarCompletion_pair p B D = TreeR.ofQ (r167QuarterQ * r167BinaryWeightQ) := by
    dsimp only [B,D,w,x]
    rw [r167AdjacentPlane_second_second p v c d ds es hd he hm,r167Quarter_real ds h3,r167BinaryWeight_real es h2',← TreeR.ofQ_mul]
  have ha := r164BinaryTernaryShell_angleFactor cs ds h2 h3
  have hb : ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds) * (𝟙 + -r164MarkedShellReciprocal es) =
      TreeR.ofQ (eps (K := QStar) TreeN.one) := by
    rw [mul_comm]
    exact r164BinaryTernaryShell_angleFactor es ds h2' h3
  have hJA : JA = omegaHaarCompletion_difference p A
      (omegaHaarCompletion_scale p (TreeR.ofQ ((𝟙+𝟙) * r167BinaryWeightQ)) B) := by
    dsimp only [JA,A,B,w]
    rw [r167MarkedHalfMode_complex p v c cs ds hc hd hv ha,r167BinaryWeight_real cs h2,r167Two_real,← TreeR.ofQ_mul]
  have hJC : JC = omegaHaarCompletion_difference p C
      (omegaHaarCompletion_scale p (TreeR.ofQ ((𝟙+𝟙) * r167TernaryWeightQ)) D) := by
    dsimp only [JC,C,D,x]
    rw [r167MarkedHalfMode_complex p w d ds es hd he hm hb,r167TernaryWeight_real ds h3,r167Two_real,← TreeR.ofQ_mul]
  have hJAC : omegaHaarCompletion_pair p JA C = -TreeR.ofQ r167CrossMagnitudeQ := by
    rw [hJA,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,hAC,hBC]
    simp only [← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add] <;>
      exact congrArg TreeR.ofQ r167CrossScalar_neg_cert
  have hJAD : omegaHaarCompletion_pair p JA D = TreeR.ofQ (-(((𝟙+𝟙) * r167BinaryWeightQ) * (r167QuarterQ * r167BinaryWeightQ))) := by
    rw [hJA,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,hAD,hBD,zero_add]
    simp only [← TreeR.ofQ_mul,← TreeR.ofQ_neg]
  refine ⟨hAC,?_,hJAC,?_⟩
  · rw [hJC,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hAC,hAD,mul_zero,neg_zero,add_zero]
  · rw [hJC,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,hJAC,hJAD]
    simp only [← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_add] <;>
      exact congrArg TreeR.ofQ r167CrossScalar_both_cert

end Rootless
end LocalStar
