import Rootless_Global.G637HaarRotationCoordinates

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId

theorem r173MarkedLeft_positiveCoordinates (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hz : InL c es)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es))
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) (hT : r172LeftOriented p v c cs ds es T) :
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    ∃ k l : TreeR QStar, 𝟘 < k ∧ 𝟘 < l ∧ l*k=𝟙 ∧ ∀ x y : TreeR QStar,
      T (r169Frame p (r165ShellMode p v c cs) B x y) =
        r169Frame p (r165ShellMode p v c es) B (k*x) (y+a*x + -(z*(k*x))) := by
  dsimp only
  obtain ⟨k,hp,hs⟩ := r172MarkedNormalizer_exists ds cs es ha hb
  obtain ⟨l,hq,ht⟩ := r172MarkedNormalizer_exists ds es cs hb ha
  obtain ⟨hB,hX,hu⟩ := r168Marked_diagonal_source p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_source p v c es ds he hd hz
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal es),
    mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hs ht
  have hT' := r171FixingIsometry_of_intersection p _ _ _ T hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  have hcoord := r171FixingIsometry_unique p _ _ _ _ _ _ k (r171MarkedWeight_ne_zero ds hm)
    (r171MarkedResidual_ne_zero ds es hb) hp hs hB hu hw hX hY T hT'
  refine ⟨k,l,hp,hq,r173PositiveNormer_reciprocal _ _ k l (r171MarkedResidual_ne_zero ds cs ha) hp hq hs ht,?_⟩
  intro x y
  rw [r169Frame_toResidual p (r165ShellMode p v c cs) _ (𝟙 + -r164MarkedShellReciprocal cs) x y,hcoord,r169Frame_fromResidual]

theorem r173MarkedRight_positiveCoordinates (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs)
    (ha : TreeN.PathLT TreeN.zero (countL cs)) (hm : TreeN.PathLT TreeN.zero (countL ds))
    (hb : TreeN.PathLT TreeN.zero (countL es))
    (T : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) (hT : r172RightOriented p v c cs ds es T) :
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))
    let D := r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))
    let m := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
    let n := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    ∃ k l : TreeR QStar, 𝟘 < k ∧ 𝟘 < l ∧ l*k=𝟙 ∧ ∀ x y : TreeR QStar,
      T (r169Frame p A B x y) = r169Frame p A D (x+m*y + -(n*(k*y))) (k*y) := by
  dsimp only
  obtain ⟨k,hp,hs⟩ := r172MarkedNormalizer_exists cs ds es hm hb
  obtain ⟨l,hq,ht⟩ := r172MarkedNormalizer_exists cs es ds hb hm
  obtain ⟨hA,hX,hu⟩ := r168Marked_diagonal_target p v c cs ds hc hd hv
  obtain ⟨_,hY,hw⟩ := r168Marked_diagonal_target p v c cs es hc he hv
  have hu0 := r171MarkedResidual_ne_zero cs ds hm
  have hv0 := r171MarkedResidual_ne_zero cs es hb
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal ds) (𝟙 + -r164MarkedShellReciprocal cs)] at hu0
  rw [mul_comm (𝟙 + -r164MarkedShellReciprocal es) (𝟙 + -r164MarkedShellReciprocal cs)] at hv0
  have hT' := r171FixingIsometry_of_intersection p _ _ _ T hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  have hcoord := r171FixingIsometry_unique p _ _ _ _ _ _ k (r171MarkedWeight_ne_zero cs ha)
    hv0 hp hs hA hu hw hX hY T hT'
  refine ⟨k,l,hp,hq,r173PositiveNormer_reciprocal _ _ k l hu0 hp hq hs ht,?_⟩
  intro x y
  rw [r169Frame_swap p (r165ShellMode p v c cs) _ x y,
    r169Frame_toResidual p _ (r165ShellMode p v c cs) (𝟙 + -r164MarkedShellReciprocal ds) y x,
    hcoord,r169Frame_fromResidual,r169Frame_swap]

def r173MarkingFrame (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) (x y : TreeR QStar) :=
  r169Frame p (r173MarkingA p v c M) (r173MarkingB p v c M) x y

def r173OrientedArea (x y s t : TreeR QStar) := x*t + -(y*s)

def r173PositiveArea (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (U V : OmegaHaarNamedEnergyCompletion p) : Prop :=
  ∃ x y s t : TreeR QStar, U=r173MarkingFrame p v c M x y ∧ V=r173MarkingFrame p v c M s t ∧
    𝟘 < r173OrientedArea x y s t

theorem r173MarkedArea_coordinates (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c) (x y s t : TreeR QStar) :
    r173PositiveArea p v c M (r173MarkingFrame p v c M x y) (r173MarkingFrame p v c M s t) ↔ 𝟘 < r173OrientedArea x y s t := by
  constructor
  · rintro ⟨a,b,d,e,h1,h2,hp⟩
    obtain ⟨hx,hy⟩ := r169MarkedTwoMode_injective p v c M.left M.right M.left_nodup M.right_nodup
      M.marked M.left_pos M.right_pos x y a b h1
    obtain ⟨hs,ht⟩ := r169MarkedTwoMode_injective p v c M.left M.right M.left_nodup M.right_nodup
      M.marked M.left_pos M.right_pos s t d e h2
    rw [hx,hy,hs,ht]
    exact hp
  · intro hp
    exact ⟨x,y,s,t,rfl,rfl,hp⟩

theorem r173PositiveScale_iff (k l x : TreeR QStar) (hp : 𝟘 < k) (hq : 𝟘 < l) (h : l*k=𝟙) :
    𝟘 < k*x ↔ 𝟘 < x := by
  constructor
  · intro hx
    have he := TreeR.mul_pos hq hx
    rw [← mul_assoc,h,one_mul] at he
    exact he
  · exact TreeR.mul_pos hp

local notation "wₓ0" => (PE.var TreeN.zero)
local notation "wₓ1" => (PE.var TreeN.one)
local notation "wₓ2" => (PE.var (TreeN.succ TreeN.one))
local notation "wₓ3" => (PE.var (TreeN.succ (TreeN.succ TreeN.one)))
local notation "wₓ4" => (PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))
local notation "wₓ5" => (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one)))))
local notation "wₓ6" => (PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))))

theorem r173Area_left_cert : polyCheck ((wₓ0*wₓ3)*(wₓ6+wₓ1*wₓ5 + -(wₓ2*(wₓ0*wₓ5))) + -((wₓ4+wₓ1*wₓ3 + -(wₓ2*(wₓ0*wₓ3)))*(wₓ0*wₓ5))) (wₓ0*(wₓ3*wₓ6 + -(wₓ4*wₓ5))) = true := by decide +kernel

theorem r173Area_left_identity (k a z x y s t : TreeR QStar) : (k*x)*(t+a*s + -(z*(k*s))) + -((y+a*x + -(z*(k*x)))*(k*s)) = k*(x*t + -(y*s)) :=
  polyCheck_sound (lookup [k,a,z,x,y,s,t]) r173Area_left_cert

theorem r173Area_right_cert : polyCheck ((wₓ3+wₓ1*wₓ4 + -(wₓ2*(wₓ0*wₓ4)))*(wₓ0*wₓ6) + -((wₓ0*wₓ4)*(wₓ5+wₓ1*wₓ6 + -(wₓ2*(wₓ0*wₓ6))))) (wₓ0*(wₓ3*wₓ6 + -(wₓ4*wₓ5))) = true := by decide +kernel

theorem r173Area_right_identity (k a z x y s t : TreeR QStar) : (x+a*y + -(z*(k*y)))*(k*t) + -((k*y)*(s+a*t + -(z*(k*t)))) = k*(x*t + -(y*s)) :=
  polyCheck_sound (lookup [k,a,z,x,y,s,t]) r173Area_right_cert

def r173PathOrientation (p v : OmegaNode TreeN.zero) (c : TreeN) (M N : r173Marking c)
    (I : r173MarkingIso p v c M N) : Prop :=
  ∀ U V, r173MarkingMember p v c M U → r173MarkingMember p v c M V →
    (r173PositiveArea p v c M U V ↔ r173PositiveArea p v c N (I.forward U) (I.forward V))

theorem r173LeftPath_orientation (p v : OmegaNode TreeN.zero) (c : TreeN) (M N : r173Marking c)
    (I : r173MarkingIso p v c M N) (hfixed : M.right=N.right)
    (hor : r172LeftOriented p v c M.left M.right N.left I.forward) : r173PathOrientation p v c M N I := by
  obtain ⟨k,l,hp,hq,hr,hc⟩ := r173MarkedLeft_positiveCoordinates p v c M.left M.right N.left
    M.left_nodup M.right_nodup N.left_nodup M.marked N.marked M.left_pos M.right_pos N.left_pos I.forward hor
  have hcoord : ∀ x y : TreeR QStar, I.forward (r173MarkingFrame p v c M x y) =
      r173MarkingFrame p v c N (k*x) (y+(𝟙 + -r164MarkedShellReciprocal M.left)*x + -((𝟙 + -r164MarkedShellReciprocal N.left)*(k*x))) := by
    intro x y
    have hB := congrArg (fun ds => r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) hfixed
    exact (hc x y).trans (congrArg (fun B => r169Frame p (r173MarkingA p v c N) B (k*x)
      (y+(𝟙 + -r164MarkedShellReciprocal M.left)*x + -((𝟙 + -r164MarkedShellReciprocal N.left)*(k*x)))) hB)
  unfold r173PathOrientation
  rintro U V ⟨x,y,rfl⟩ ⟨s,t,rfl⟩
  change r173PositiveArea p v c M (r173MarkingFrame p v c M x y) (r173MarkingFrame p v c M s t) ↔ _
  rw [r173MarkedArea_coordinates]
  erw [hcoord x y,hcoord s t]
  rw [r173MarkedArea_coordinates]
  unfold r173OrientedArea
  rw [r173Area_left_identity k (𝟙 + -r164MarkedShellReciprocal M.left) (𝟙 + -r164MarkedShellReciprocal N.left) x y s t]
  exact (r173PositiveScale_iff k l _ hp hq hr).symm

theorem r173RightPath_orientation (p v : OmegaNode TreeN.zero) (c : TreeN) (M N : r173Marking c)
    (I : r173MarkingIso p v c M N) (hfixed : M.left=N.left)
    (hor : r172RightOriented p v c M.left M.right N.right I.forward) : r173PathOrientation p v c M N I := by
  obtain ⟨k,l,hp,hq,hr,hc⟩ := r173MarkedRight_positiveCoordinates p v c M.left M.right N.right
    M.left_nodup M.right_nodup N.right_nodup M.marked M.left_pos M.right_pos N.right_pos I.forward hor
  have hcoord : ∀ x y : TreeR QStar, I.forward (r173MarkingFrame p v c M x y) =
      r173MarkingFrame p v c N (x+(𝟙 + -r164MarkedShellReciprocal M.right)*y + -((𝟙 + -r164MarkedShellReciprocal N.right)*(k*y))) (k*y) := by
    intro x y
    have hA := congrArg (fun cs => r165ShellMode p v c cs) hfixed
    exact (hc x y).trans (congrArg (fun A => r169Frame p A (r173MarkingB p v c N)
      (x+(𝟙 + -r164MarkedShellReciprocal M.right)*y + -((𝟙 + -r164MarkedShellReciprocal N.right)*(k*y))) (k*y)) hA)
  unfold r173PathOrientation
  rintro U V ⟨x,y,rfl⟩ ⟨s,t,rfl⟩
  change r173PositiveArea p v c M (r173MarkingFrame p v c M x y) (r173MarkingFrame p v c M s t) ↔ _
  rw [r173MarkedArea_coordinates]
  erw [hcoord x y,hcoord s t]
  rw [r173MarkedArea_coordinates]
  unfold r173OrientedArea
  rw [r173Area_right_identity k (𝟙 + -r164MarkedShellReciprocal M.right) (𝟙 + -r164MarkedShellReciprocal N.right) x y s t]
  exact (r173PositiveScale_iff k l _ hp hq hr).symm

theorem r173PathOrientation_reverse (p v : OmegaNode TreeN.zero) (c : TreeN) (M N : r173Marking c)
    (I : r173MarkingIso p v c M N) (hI : r173PathOrientation p v c M N I) :
    r173PathOrientation p v c N M (r173PlaneIso_reverse p _ _ _ _ I) := by
  intro U V hU hV
  change r173PositiveArea p v c N U V ↔ r173PositiveArea p v c M (I.backward U) (I.backward V)
  have h := hI (I.backward U) (I.backward V) (I.backward_mem U hU) (I.backward_mem V hV)
  rw [I.right_inverse U hU,I.right_inverse V hV] at h
  exact h.symm

theorem r173PathOrientation_comp (p v : OmegaNode TreeN.zero) (c : TreeN) (M N O : r173Marking c)
    (I : r173MarkingIso p v c M N) (J : r173MarkingIso p v c N O)
    (hI : r173PathOrientation p v c M N I) (hJ : r173PathOrientation p v c N O J) :
    r173PathOrientation p v c M O (r173PlaneIso_comp p _ _ _ _ _ _ I J) := by
  intro U V hU hV
  exact (hI U V hU hV).trans (hJ (I.forward U) (I.forward V) (I.forward_mem U hU) (I.forward_mem V hV))

theorem r173MarkingPath_orientation (p v : OmegaNode TreeN.zero) (c : TreeN) (M N : r173Marking c)
    (I : r173MarkingIso p v c M N) (h : r173MarkingPath p v c M N I) : r173PathOrientation p v c M N I := by
  induction h with
  | stay M => intro U V _ _; exact Iff.rfl
  | left M N I hfixed _ _ hor => exact r173LeftPath_orientation p v c M N I hfixed hor
  | right M N I hfixed _ _ hor => exact r173RightPath_orientation p v c M N I hfixed hor
  | reverse h ih => exact r173PathOrientation_reverse p v c _ _ _ ih
  | join hI hJ ihI ihJ => exact r173PathOrientation_comp p v c _ _ _ _ _ ihI ihJ

theorem r173Holonomy_orientation (p v : OmegaNode TreeN.zero) (c : TreeN) (M : r173Marking c)
    (H : OmegaHaarNamedEnergyCompletion p → OmegaHaarNamedEnergyCompletion p) (hH : r173Holonomy p v c M H)
    (U V : OmegaHaarNamedEnergyCompletion p) (hU : r173MarkingMember p v c M U) (hV : r173MarkingMember p v c M V) :
    r173PositiveArea p v c M U V ↔ r173PositiveArea p v c M (H U) (H V) := by
  obtain ⟨I,hI,h⟩ := hH
  rw [h U hU,h V hV]
  exact r173MarkingPath_orientation p v c M M I hI U V hU hV

end Rootless
end LocalStar
