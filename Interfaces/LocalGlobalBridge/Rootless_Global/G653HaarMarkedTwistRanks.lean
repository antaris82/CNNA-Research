import Rootless_Global.G652HaarMarkedLieClassification
import Rootless_Global.G581HaarReflectionTwistedPair

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r176MarkedShell_reverse_transfer (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (U : R174Vector p) :
    r164MarkedShellProjector p v cs (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds U) =
      omegaHaarCompletion_scale p (r164EdgeCoord p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds U) (v,c))
        (r164MarkedShellProjector p v cs (r163EdgeUnit p (v,c))) :=
  r164ShellProjection_transfer p _ _ (r164MarkedShell_nodup (omegaStep TreeN.zero v c) ds hd)
    (r164MarkedShell_nodup v cs hc) _ _ _ _ (v,c)
    (fun f hg hf => r164MarkedShell_adjacent_overlap v c cs ds f hf hg) U

theorem r176OuterProjection_actions (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hm : InL d ds) :
    let w := omegaStep TreeN.zero v c
    let x := omegaStep TreeN.zero w d
    let P := r164MarkedShellProjector p v cs
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let D := r164MarkedShellProjector p x es (r163EdgeUnit p (w,d))
    P A=A ∧
    P B=omegaHaarCompletion_scale p (𝟙 + -r164MarkedShellReciprocal ds) A ∧
    P C=omegaHaarCompletion_scale p (r164MarkedShellReciprocal ds) A ∧
    P D=omegaHaarCompletion_zero p := by
  dsimp only
  refine ⟨r164MarkedShellProjector_idem p v cs hc _,?_,?_,?_⟩
  · rw [r176MarkedShell_reverse_transfer p v c cs ds hc hd,
      r167MarkedShell_mode_coord_self p (omegaStep TreeN.zero v c) ds hd (v,c)
        (r167MarkedShell_incoming_mem v c ds)] <;> rfl
  · unfold r165ShellMode
    rw [r176MarkedShell_reverse_transfer p v c cs ds hc hd,
      r167MiddleShell_cross_coord_reverse p v c d ds hd hm]
  · apply omegaHaarCompletion_pair_ext p
    intro U
    rw [← r164MarkedShellProjector_selfAdjoint p v cs U,
      r167MarkedShell_twoStep_pair_zero p v c d cs es hc he,omegaHaarCompletion_pair_zero_right]

theorem r176MiddleProjection_actions (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) :
    let w := omegaStep TreeN.zero v c
    let x := omegaStep TreeN.zero w d
    let Q := r164MarkedShellProjector p w ds
    let A := r165ShellMode p v c cs
    let B := Q (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let D := r164MarkedShellProjector p x es (r163EdgeUnit p (w,d))
    Q A=omegaHaarCompletion_scale p (𝟙 + -r164MarkedShellReciprocal cs) B ∧
    Q B=B ∧ Q C=C ∧ Q D=omegaHaarCompletion_scale p (𝟙 + -r164MarkedShellReciprocal es) C := by
  dsimp only
  refine ⟨?_,r164MarkedShellProjector_idem p _ ds hd _,r164MarkedShellProjector_idem p _ ds hd _,?_⟩
  · unfold r165ShellMode
    rw [r167MarkedShell_transfer p v c cs ds hc hd,
      r167MarkedShell_mode_coord_self p v cs hc (v,c) (r167MarkedShell_outgoing_mem v c cs hv)]
  · rw [r176MarkedShell_reverse_transfer p (omegaStep TreeN.zero v c) d ds es hd he,
      r167MarkedShell_mode_coord_self p (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es he
        (omegaStep TreeN.zero v c,d) (r167MarkedShell_incoming_mem (omegaStep TreeN.zero v c) d es)] <;> rfl

theorem r176RightProjection_actions (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hm : InL d ds) :
    let w := omegaStep TreeN.zero v c
    let x := omegaStep TreeN.zero w d
    let R := r164MarkedShellProjector p x es
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let C := r165ShellMode p w d ds
    let D := R (r163EdgeUnit p (w,d))
    R A=omegaHaarCompletion_zero p ∧
    R B=omegaHaarCompletion_scale p (r164MarkedShellReciprocal ds) D ∧
    R C=omegaHaarCompletion_scale p (𝟙 + -r164MarkedShellReciprocal ds) D ∧
    R D=D := by
  dsimp only
  refine ⟨?_,?_,?_,r164MarkedShellProjector_idem p _ es he _⟩
  · apply omegaHaarCompletion_pair_ext p
    intro U
    rw [← r164MarkedShellProjector_selfAdjoint p (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es U,
      omegaHaarCompletion_pair_comm p _ (r165ShellMode p v c cs)]
    unfold r165ShellMode
    rw [r167MarkedShell_twoStep_pair_zero p v c d cs es hc he,omegaHaarCompletion_pair_zero_right]
  · rw [r167MarkedShell_transfer p (omegaStep TreeN.zero v c) d ds es hd he,
      r167MiddleShell_cross_coord p v c d ds hd hm]
  · unfold r165ShellMode
    rw [r167MarkedShell_transfer p (omegaStep TreeN.zero v c) d ds es hd he,
      r167MarkedShell_mode_coord_self p (omegaStep TreeN.zero v c) ds hd (omegaStep TreeN.zero v c,d)
        (r167MarkedShell_outgoing_mem (omegaStep TreeN.zero v c) d ds hm)]

theorem r176SelfAdjoint_frame (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (A B : R174Vector p) (s t : R175Scalar) :
    P (r169Frame p A B s t)=r169Frame p (P A) (P B) s t := by
  apply omegaHaarCompletion_pair_ext p
  intro U
  rw [← hP U _,r169Frame_pair_right,r169Frame_pair_right,hP U A,hP U B]

theorem r176SelfAdjoint_add (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (A B : R174Vector p) :
    P (omegaHaarCompletion_add p A B)=omegaHaarCompletion_add p (P A) (P B) := by
  apply omegaHaarCompletion_pair_ext p
  intro U
  rw [← hP U _,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hP U A,hP U B]

def r176FourMode (p : OmegaNode TreeN.zero) (A B C D : R174Vector p) (x y s t : R175Scalar) :=
  omegaHaarCompletion_add p (r169Frame p A B x y) (r169Frame p C D s t)

theorem r176SelfAdjoint_fourMode (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (A B C D : R174Vector p) (x y s t : R175Scalar) :
    P (r176FourMode p A B C D x y s t)=r176FourMode p (P A) (P B) (P C) (P D) x y s t := by
  unfold r176FourMode
  rw [r176SelfAdjoint_add p P hP,r176SelfAdjoint_frame p P hP,r176SelfAdjoint_frame p P hP]

theorem r176Outer_rank_cert :
    polyCheck ((vv i0*vv i5+vv i1*(vv i3*vv i5)) + vv i2*(vv i4*vv i5))
      (((vv i0+vv i1*vv i3)+vv i2*vv i4)*vv i5)=true := by decide +kernel

theorem r176Outer_rankFormula (p : OmegaNode TreeN.zero) (P : R165Endo p) (hP : R165SelfAdjoint p P)
    (A B C D : R174Vector p) (m h x y s t : R175Scalar)
    (hA : P A=A) (hB : P B=omegaHaarCompletion_scale p m A)
    (hC : P C=omegaHaarCompletion_scale p h A) (hD : P D=omegaHaarCompletion_zero p) :
    P (r176FourMode p A B C D x y s t)=omegaHaarCompletion_scale p ((x+y*m)+s*h) A := by
  rw [r176SelfAdjoint_fourMode p P hP,hA,hB,hC,hD]
  apply omegaHaarCompletion_pair_ext p
  intro U
  unfold r176FourMode
  simp only [omegaHaarCompletion_pair_add_right,r169Frame_pair_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_zero_right,mul_zero,add_zero]
  exact polyCheck_sound (lookup [x,y,s,m,h,omegaHaarCompletion_pair p U A]) r176Outer_rank_cert

end Rootless
end LocalStar
