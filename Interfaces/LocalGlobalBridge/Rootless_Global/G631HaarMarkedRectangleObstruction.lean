import Rootless_Global.G630HaarUnorientedCommonLineTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r172LeftFixed (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) : Prop :=
  let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
  let X := r168Residual p (r165ShellMode p v c cs) B (𝟙 + -r164MarkedShellReciprocal cs)
  let Y := r168Residual p (r165ShellMode p v c es) B (𝟙 + -r164MarkedShellReciprocal es)
  r172FixedPairIsometry p B X Y T

def r172RightFixed (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) : Prop :=
  let A := r165ShellMode p v c cs
  let X := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal ds)
  let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))) A (𝟙 + -r164MarkedShellReciprocal es)
  r172FixedPairIsometry p A X Y T

theorem r172MarkedLeft_coordinates (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hz : InL c es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es))
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hT : r172LeftFixed p v c cs ds es T) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    let m := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
    ∃ k : TreeR QStar, (k*k)*(z*(𝟙 + -(z*m)))=a*(𝟙 + -(a*m)) ∧ ∀ x y : TreeR QStar,
      T (r169Frame p (r165ShellMode p v c cs) B x y) =
        r169Frame p (r165ShellMode p v c es) B (k*x) (y+a*x + -(z*(k*x))) := by
  dsimp only
  obtain ⟨hB,hX,hu⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_source p v c es ds he hd hz
  exact r172ModeChange_coordinates p _ _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero ds hm)
    (r171MarkedResidual_ne_zero ds cs ha) (r171MarkedResidual_ne_zero ds es hb) hB hu hw hX hY T hT

theorem r172MarkedRight_coordinates (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es))
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hT : r172RightFixed p v c cs ds es T) :
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let D := r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let m := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
    let n := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    ∃ k : TreeR QStar, (k*k)*(n*(𝟙 + -(a*n)))=m*(𝟙 + -(a*m)) ∧ ∀ x y : TreeR QStar,
      T (r169Frame p A B x y) = r169Frame p A D (x+m*y + -(n*(k*y))) (k*y) := by
  dsimp only
  obtain ⟨hA,hX,hu⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_target p v c cs es hc he hv
  have hu0 := r171MarkedResidual_ne_zero cs ds hm
  have hv0 := r171MarkedResidual_ne_zero cs es hb
  rw [mul_comm ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hu0
  rw [mul_comm ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es) (𝟙 + -r164MarkedShellReciprocal cs)] at hv0
  obtain ⟨k,hk,hcoord⟩ := r172ModeChange_coordinates p _ _ _ _ _ _ _ _ (r171MarkedWeight_ne_zero cs ha)
    hu0 hv0 hA hu hw hX hY T hT
  refine ⟨k,hk,?_⟩
  intro x y
  rw [r169Frame_swap p (r165ShellMode p v c cs) _ x y,hcoord,r169Frame_swap]

theorem r172MarkedRectangle_nonflat (p v : OmegaNode TreeN.zero) (c : TreeN) (cs es ds fs : List TreeN)
    (hc : NodupL cs) (he : NodupL es) (hd : NodupL ds) (hf : NodupL fs)
    (hv : InL c cs) (hz : InL c es)
    (hleft : countL cs ≠ countL es) (hright : countL ds ≠ countL fs)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hb : TreeN.PathLT TreeN.zero (countL es))
    (hm : TreeN.PathLT TreeN.zero (countL ds)) (hn : TreeN.PathLT TreeN.zero (countL fs))
    (L R R' L' : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p)
    (hL : r172LeftFixed p v c cs ds es L) (hR : r172RightFixed p v c cs ds fs R)
    (hR' : r172RightFixed p v c es ds fs R') (hL' : r172LeftFixed p v c cs fs es L') :
    R' (L (r165ShellMode p v c cs)) ≠ L' (R (r165ShellMode p v c cs)) := by
  obtain ⟨k,hk,hLc⟩ := r172MarkedLeft_coordinates p v c cs ds es hc hd he hv hz ha hm hb L hL
  obtain ⟨l,hl,hRc'⟩ := r172MarkedRight_coordinates p v c es ds fs he hd hf hz hb hm hn R' hR'
  obtain ⟨q,_,hRc⟩ := r172MarkedRight_coordinates p v c cs ds fs hc hd hf hv ha hm hn R hR
  obtain ⟨t,_,hLc'⟩ := r172MarkedLeft_coordinates p v c cs fs es hc hf he hv hz ha hn hb L' hL'
  have h1 := hLc 𝟙 𝟘
  simp only [r169Frame_first,mul_one,zero_add] at h1
  have h2 := hRc 𝟙 𝟘
  simp only [r169Frame_first,mul_zero,add_zero,neg_zero] at h2
  have h3 := hLc' 𝟙 𝟘
  simp only [r169Frame_first,mul_one,zero_add] at h3
  intro h
  rw [h1,hRc',h2,h3] at h
  have hh := r169MarkedTwoMode_injective p v c es fs he hf hz hb hn _ _ _ _ h
  have hu : (𝟙 : TreeR QStar) + -((𝟙 + -r164MarkedShellReciprocal es)*(𝟙 + -r164MarkedShellReciprocal ds)) ≠ 𝟘 := by
    intro hzero
    exact r171MarkedResidual_ne_zero ds es hb (by rw [hzero,mul_zero])
  exact r172Rectangle_scalar_obstruction _ _ _ _ k l t (r171MarkedWeight_ne_zero cs ha)
    (r171MarkedWeight_ne cs es hleft) (r171MarkedWeight_ne ds fs hright) hu hk hl hh

end Rootless
end LocalStar
