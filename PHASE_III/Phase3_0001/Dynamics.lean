import LocalStar.PolyIdentity
import Rootless_Global.G598HaarHalfAnglePlane
import Rootless_Global.G565HaarResponseIteration

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem p3_alg_sym_cert : polyCheck (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem p3_alg_sym (t x y z : TreeR QStar) : ((t*x)+(-(y+z))) = ((t*x)+(-(z+y))) :=
  polyCheck_sound (ρ := lookup [t,x,y,z]) p3_alg_sym_cert

private theorem p3_alg_dnorm_cert : polyCheck (((PE.one+PE.one)*(PE.var TreeN.zero))+(-((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) (((PE.var TreeN.zero)+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-((PE.var (TreeN.succ TreeN.zero))+(-(PE.var TreeN.zero))))) = true := by decide +kernel
private theorem p3_alg_dnorm (x y z : TreeR QStar) : (((𝟙+𝟙)*x)+(-(y+z))) = ((x+(-z))+(-(y+(-x)))) :=
  polyCheck_sound (ρ := lookup [x,y,z]) p3_alg_dnorm_cert

private theorem p3_alg_wave_cert : polyCheck (((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(-((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero))))) (-(((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))) = true := by decide +kernel
private theorem p3_alg_wave (t x y z : TreeR QStar) : ((y+z)+(-(t*x))) = (-((t*x)+(-(y+z)))) :=
  polyCheck_sound (ρ := lookup [t,x,y,z]) p3_alg_wave_cert

private theorem p3_alg_waveenergy_cert : polyCheck ((PE.one+PE.one)*((((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-((PE.var (TreeN.succ (TreeN.succ TreeN.zero)))+(-(PE.var TreeN.zero)))))+(((PE.one+PE.one)*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))))) ((((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))+(-(PE.var TreeN.zero)))))+(((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(-(PE.var TreeN.zero)))))) = true := by decide +kernel
private theorem p3_alg_waveenergy (x y c u v : TreeR QStar) : ((𝟙+𝟙)*(((y+(-c))+(-(c+(-x))))+(((𝟙+𝟙)*c)+(-(u+v))))) = (((y+(-v))+(-(v+(-x))))+((y+(-u))+(-(u+(-x))))) :=
  polyCheck_sound (ρ := lookup [x,y,c,u,v]) p3_alg_waveenergy_cert

def p3DifferenceOperator (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) :=
  omegaHaarCompletion_difference p (omegaHaarCompletion_scale p omegaRealTwo X)
    (omegaHaarCompletion_add p (omegaHaarCompletion_responseStep p a d X)
      (omegaHaarCompletion_responseStep p d a X))

theorem p3_difference_selfAdjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) :
    R165SelfAdjoint p (p3DifferenceOperator p a d) := by
  intro X Y
  unfold p3DifferenceOperator
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_responseStep_reverseAdjoint p a d X Y,
    omegaHaarCompletion_responseStep_reverseAdjoint p d a X Y,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right]
  exact p3_alg_sym _ _ _ _

theorem p3_difference_energy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p X (p3DifferenceOperator p a d X) =
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p (omegaHaarCompletion_responseStep p a d X) X) := by
  unfold p3DifferenceOperator
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_right,← omegaHaarCompletion_pair_self,
    omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right p (omegaHaarCompletion_responseStep p a d X),
    omegaHaarCompletion_pair_difference_right p X,
    omegaHaarCompletion_responseStep_pair,omegaHaarCompletion_responseStep_reverseAdjoint p a d X X]
  unfold omegaRealTwo
  exact p3_alg_dnorm _ _ _

theorem p3_difference_nonneg (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) :
    (𝟘 : TreeR QStar) ≤ omegaHaarCompletion_pair p X (p3DifferenceOperator p a d X) := by
  rw [p3_difference_energy]
  exact omegaHaarCompletion_energy_nonneg p _

theorem p3_difference_reverse (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) : p3DifferenceOperator p a d X = p3DifferenceOperator p d a X := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold p3DifferenceOperator
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right]
  rw [add_comm (omegaHaarCompletion_pair p C (omegaHaarCompletion_responseStep p a d X))]

theorem p3_wave_step (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_difference p
      (omegaHaarCompletion_add p (omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_responseStep p a d X)) X)
      (omegaHaarCompletion_scale p omegaRealTwo (omegaHaarCompletion_responseStep p a d X)) =
      omegaHaarCompletion_neg p (p3DifferenceOperator p a d (omegaHaarCompletion_responseStep p a d X)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold p3DifferenceOperator
  rw [omegaHaarCompletion_responseStep_inverse p a d X]
  simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right]
  exact p3_alg_wave _ _ _ _

theorem p3_wave_iterate (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_difference p
      (omegaHaarCompletion_add p (omegaHaarCompletion_responseIterate p a d (TreeN.succ (TreeN.succ n)) X)
        (omegaHaarCompletion_responseIterate p a d n X))
      (omegaHaarCompletion_scale p omegaRealTwo (omegaHaarCompletion_responseIterate p a d (TreeN.succ n) X)) =
      omegaHaarCompletion_neg p (p3DifferenceOperator p a d (omegaHaarCompletion_responseIterate p a d (TreeN.succ n) X)) :=
  p3_wave_step p a d (omegaHaarCompletion_responseIterate p a d n X)

def p3WaveEnergy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y : OmegaHaarNamedEnergyCompletion p) : TreeR QStar :=
  omegaHaarCompletion_energy p (omegaHaarCompletion_difference p Y X) +
    omegaHaarCompletion_pair p X (p3DifferenceOperator p a d Y)

def p3WaveResidualEnergy (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y : OmegaHaarNamedEnergyCompletion p) : TreeR QStar :=
  omegaHaarCompletion_energy p (omegaHaarCompletion_difference p Y (omegaHaarCompletion_responseStep p a d X)) +
    omegaHaarCompletion_energy p (omegaHaarCompletion_difference p Y (omegaHaarCompletion_responseStep p d a X))

theorem p3_wave_energy_identity (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y : OmegaHaarNamedEnergyCompletion p) :
    omegaRealTwo * p3WaveEnergy p a d X Y = p3WaveResidualEnergy p a d X Y := by
  unfold p3WaveEnergy p3WaveResidualEnergy p3DifferenceOperator
  rw [← omegaHaarCompletion_pair_self p (omegaHaarCompletion_difference p Y X),
    ← omegaHaarCompletion_pair_self p (omegaHaarCompletion_difference p Y (omegaHaarCompletion_responseStep p a d X)),
    ← omegaHaarCompletion_pair_self p (omegaHaarCompletion_difference p Y (omegaHaarCompletion_responseStep p d a X))]
  simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_add_right]
  rw [omegaHaarCompletion_responseStep_pair p a d X X,omegaHaarCompletion_responseStep_pair p d a X X,
    omegaHaarCompletion_pair_comm p Y X,omegaHaarCompletion_pair_comm p Y (omegaHaarCompletion_responseStep p a d X),
    omegaHaarCompletion_pair_comm p Y (omegaHaarCompletion_responseStep p d a X),
    omegaHaarCompletion_responseStep_reverseAdjoint p a d X Y,
    omegaHaarCompletion_responseStep_reverseAdjoint p d a X Y]
  unfold omegaRealTwo
  exact p3_alg_waveenergy _ _ _ _ _

theorem p3_wave_forward_defect (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y Z : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_add p Z X = omegaHaarCompletion_add p
      (omegaHaarCompletion_responseStep p a d Y) (omegaHaarCompletion_responseStep p d a Y)) :
    omegaHaarCompletion_difference p Z (omegaHaarCompletion_responseStep p a d Y) =
      omegaHaarCompletion_responseStep p d a (omegaHaarCompletion_difference p Y (omegaHaarCompletion_responseStep p a d X)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  have hc := congrArg (omegaHaarCompletion_pair p C) h
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right] at hc
  rw [omegaHaarCompletion_pair_difference_right,← omegaHaarCompletion_responseStep_reverseAdjoint p a d C,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_responseStep_reverseAdjoint p a d C Y,
    omegaHaarCompletion_responseStep_pair p a d C X]
  calc
    _ = (omegaHaarCompletion_pair p C Z + omegaHaarCompletion_pair p C X) +
        -(omegaHaarCompletion_pair p C (omegaHaarCompletion_responseStep p a d Y) + omegaHaarCompletion_pair p C X) :=
          (CRing.add_sub_add_right _ _ _).symm
    _ = _ := by rw [hc,CRing.add_sub_add_left]

theorem p3_wave_reverse_defect (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y Z : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_add p Z X = omegaHaarCompletion_add p
      (omegaHaarCompletion_responseStep p a d Y) (omegaHaarCompletion_responseStep p d a Y)) :
    omegaHaarCompletion_difference p Z (omegaHaarCompletion_responseStep p d a Y) =
      omegaHaarCompletion_responseStep p a d (omegaHaarCompletion_difference p Y (omegaHaarCompletion_responseStep p d a X)) := by
  apply p3_wave_forward_defect p d a X Y Z
  apply h.trans
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,add_comm]

theorem p3_wave_residual_energy_conserved (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y Z : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_add p Z X = omegaHaarCompletion_add p
      (omegaHaarCompletion_responseStep p a d Y) (omegaHaarCompletion_responseStep p d a Y)) :
    p3WaveResidualEnergy p a d Y Z = p3WaveResidualEnergy p a d X Y := by
  unfold p3WaveResidualEnergy
  rw [p3_wave_forward_defect p a d X Y Z h,p3_wave_reverse_defect p a d X Y Z h,
    omegaHaarCompletion_responseStep_energy,omegaHaarCompletion_responseStep_energy]

theorem p3_wave_energy_conserved (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (X Y Z : OmegaHaarNamedEnergyCompletion p)
    (h : omegaHaarCompletion_add p Z X = omegaHaarCompletion_add p
      (omegaHaarCompletion_responseStep p a d Y) (omegaHaarCompletion_responseStep p d a Y)) :
    p3WaveEnergy p a d Y Z = p3WaveEnergy p a d X Y := by
  have he := (p3_wave_energy_identity p a d Y Z).trans
    ((p3_wave_residual_energy_conserved p a d X Y Z h).trans (p3_wave_energy_identity p a d X Y).symm)
  have hf := congrArg (fun t : TreeR QStar => TreeR.ofQ omegaHalfQ * t) he
  rw [omegaRealHalf_two_mul,omegaRealHalf_two_mul] at hf
  exact hf

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3DifferenceOperator
#print axioms LocalStar.Rootless.p3_difference_selfAdjoint
#print axioms LocalStar.Rootless.p3_difference_energy
#print axioms LocalStar.Rootless.p3_difference_nonneg
#print axioms LocalStar.Rootless.p3_difference_reverse
#print axioms LocalStar.Rootless.p3_wave_step
#print axioms LocalStar.Rootless.p3_wave_iterate
#print axioms LocalStar.Rootless.p3WaveEnergy
#print axioms LocalStar.Rootless.p3WaveResidualEnergy
#print axioms LocalStar.Rootless.p3_wave_energy_identity
#print axioms LocalStar.Rootless.p3_wave_forward_defect
#print axioms LocalStar.Rootless.p3_wave_reverse_defect
#print axioms LocalStar.Rootless.p3_wave_residual_energy_conserved
#print axioms LocalStar.Rootless.p3_wave_energy_conserved
