import Rootless_Global.G617HaarMarkingTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r169MarkedTwoMode_injective (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds)) (x y i j : TreeR QStar)
    (he : r169Frame p (r165ShellMode p v c cs)
      (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) x y =
      r169Frame p (r165ShellMode p v c cs)
      (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) i j) : x=i ∧ y=j := by
  let A := r165ShellMode p v c cs
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
  let m := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
  have hm0 : m ≠ 𝟘 := by
    dsimp only [m]
    rw [r168MarkedWeight_real]
    exact r168OfQ_ne_zero (LocalStar.ne_zero_of_pos (r168WeightQ_pos _ hm))
  have hu0 : a*(𝟙 + -(a*m)) ≠ 𝟘 := by
    dsimp only [a,m]
    rw [mul_comm (𝟙 + -r164MarkedShellReciprocal cs) (𝟙 + -r164MarkedShellReciprocal ds),r168MarkedResidual_real]
    exact r168OfQ_ne_zero (LocalStar.ne_zero_of_pos (r168ResidualWeightQ_pos _ _ hb))
  obtain ⟨hB,ho,hX⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  change r169Frame p A B x y = r169Frame p A B i j at he
  rw [r169Frame_toResidual p A B a x y,r169Frame_toResidual p A B a i j] at he
  obtain ⟨h1,h2⟩ := r169Frame_injective p B (r168Residual p A B a) m (a*(𝟙 + -(a*m))) hm0 hu0 hB hX ho _ _ _ _ he
  rw [h2] at h1
  exact ⟨h2,CRing.add_right_cancel h1⟩

def r169RectanglePathLR (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (k l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :=
  r169RightChange p v c es ds fs l (r169LeftChange p v c cs ds es k U)

def r169RectanglePathRL (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (k l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) :=
  r169LeftChange p v c cs fs es l (r169RightChange p v c cs ds fs k U)

theorem r169RectanglePathLR_first (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (k l : TreeR QStar) (hc : NodupL cs) (he : NodupL es) (hd : NodupL ds) (hv : InL c cs) (hz : InL c es)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (ha : TreeN.PathLT TreeN.zero (countL es)) (hm : TreeN.PathLT TreeN.zero (countL ds)) :
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    let m := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
    let n := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal fs
    let g := a + -(z*k)
    r169RectanglePathLR p v c cs es ds fs k l (r165ShellMode p v c cs) =
      r169Frame p (r165ShellMode p v c es)
        (r164MarkedShellProjector p (omegaStep TreeN.zero v c) fs (r163EdgeUnit p (v,c)))
        (k+m*g + -(n*(l*g))) (l*g) := by
  dsimp only
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  have h := r169LeftChange_coordinates p v c cs ds es k hc hd hv hb hm 𝟙 𝟘
  dsimp only at h
  simp only [mul_one,zero_add] at h
  unfold r169RectanglePathLR
  rw [← r169Frame_first p (r165ShellMode p v c cs) B,h]
  exact r169RightChange_coordinates p v c es ds fs l he hd hz ha hm _ _

theorem r169RectanglePathRL_first (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (k l : TreeR QStar) (hc : NodupL cs) (hd : NodupL ds) (hf : NodupL fs) (hv : InL c cs)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds)) (hn : TreeN.PathLT TreeN.zero (countL fs)) :
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    r169RectanglePathRL p v c cs es ds fs k l (r165ShellMode p v c cs) =
      r169Frame p (r165ShellMode p v c es)
        (r164MarkedShellProjector p (omegaStep TreeN.zero v c) fs (r163EdgeUnit p (v,c))) l (a + -(z*l)) := by
  dsimp only
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  have h := r169RightChange_coordinates p v c cs ds fs k hc hd hv hb hm 𝟙 𝟘
  dsimp only at h
  simp only [mul_zero,add_zero,neg_zero] at h
  unfold r169RectanglePathRL
  rw [← r169Frame_first p (r165ShellMode p v c cs) B,h]
  have hl := r169LeftChange_coordinates p v c cs fs es l hc hf hv hb hn 𝟙 𝟘
  dsimp only at hl
  simp only [mul_one,zero_add] at hl
  exact hl

theorem r169Rectangle_nonflat_of_gap (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (k l q t : TreeR QStar) (hc : NodupL cs) (he : NodupL es) (hd : NodupL ds) (hf : NodupL fs)
    (hv : InL c cs) (hz : InL c es) (hb : TreeN.PathLT TreeN.zero (countL cs))
    (ha : TreeN.PathLT TreeN.zero (countL es)) (hm : TreeN.PathLT TreeN.zero (countL ds)) (hn : TreeN.PathLT TreeN.zero (countL fs))
    (hgap : l*((𝟙 + -r164MarkedShellReciprocal cs) + -((𝟙 + -r164MarkedShellReciprocal es)*k)) ≠
      (𝟙 + -r164MarkedShellReciprocal cs) + -((𝟙 + -r164MarkedShellReciprocal es)*t)) :
    r169RectanglePathLR p v c cs es ds fs k l (r165ShellMode p v c cs) ≠
      r169RectanglePathRL p v c cs es ds fs q t (r165ShellMode p v c cs) := by
  intro h
  rw [r169RectanglePathLR_first p v c cs es ds fs k l hc he hd hv hz hb ha hm,
    r169RectanglePathRL_first p v c cs es ds fs q t hc hd hf hv hb hm hn] at h
  exact hgap (r169MarkedTwoMode_injective p v c es fs he hf hz ha hn _ _ _ _ h).2

end Rootless
end LocalStar
