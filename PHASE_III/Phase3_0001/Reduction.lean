import LocalStar.PolyIdentity
import Rootless_Global.G598HaarHalfAnglePlane
import Rootless_Global.G565HaarResponseIteration
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem p3_alg_pyth_cert : polyCheck ((PE.var (TreeN.succ TreeN.zero))+(((PE.var TreeN.zero)+(-(PE.var (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ TreeN.zero))))))) (PE.var TreeN.zero) = true := by decide +kernel
private theorem p3_alg_pyth (x y : TreeR QStar) : (y+((x+(-y))+(-(y+(-y))))) = x :=
  polyCheck_sound (ρ := lookup [x,y]) p3_alg_pyth_cert

private theorem p3_alg_loss_cert : polyCheck ((PE.var (TreeN.succ TreeN.zero))+(-(((((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one))*(((PE.one+PE.one)*(PE.var TreeN.zero))+(-PE.one)))*(PE.var (TreeN.succ TreeN.zero))))) ((((PE.one+PE.one)*(PE.one+PE.one))*((PE.one+(-(PE.var TreeN.zero)))*(PE.var TreeN.zero)))*(PE.var (TreeN.succ TreeN.zero))) = true := by decide +kernel
private theorem p3_alg_loss (l e : TreeR QStar) : (e+(-(((((𝟙+𝟙)*l)+(-𝟙))*(((𝟙+𝟙)*l)+(-𝟙)))*e))) = ((((𝟙+𝟙)*(𝟙+𝟙))*((𝟙+(-l))*l))*e) :=
  polyCheck_sound (ρ := lookup [l,e]) p3_alg_loss_cert

private theorem p3_alg_compress_cert : polyCheck (((PE.var TreeN.zero)*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+(-(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))) ((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem p3_alg_compress (t l e : TreeR QStar) : ((t*(l*e))+(-e)) = (((t*l)+(-𝟙))*e) :=
  polyCheck_sound (ρ := lookup [t,l,e]) p3_alg_compress_cert

def p3Observed (p : OmegaNode TreeN.zero) (R : R165Endo p)
    (a d : OmegaHaarAnchorIndex) (n : TreeN) (X : OmegaHaarNamedEnergyCompletion p) :=
  R (omegaHaarCompletion_responseIterate p a d n (R X))

theorem p3_projection_energy_split (p : OmegaNode TreeN.zero) (R : R165Endo p)
    (hR : R165SelfAdjoint p R) (hi : ∀ X, R (R X) = R X)
    (Y : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (R Y) +
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p Y (R Y)) =
        omegaHaarCompletion_energy p Y := by
  have h : omegaHaarCompletion_pair p (R Y) (R Y) = omegaHaarCompletion_pair p Y (R Y) := by
    rw [hR Y (R Y),hi Y]
  rw [← omegaHaarCompletion_pair_self p (R Y),
    ← omegaHaarCompletion_pair_self p (omegaHaarCompletion_difference p Y (R Y)),
    ← omegaHaarCompletion_pair_self p Y,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right p Y Y (R Y),
    omegaHaarCompletion_pair_difference_right p (R Y) Y (R Y),
    omegaHaarCompletion_pair_comm p (R Y) Y,h]
  exact p3_alg_pyth _ _

theorem p3_observation_defect (p : OmegaNode TreeN.zero) (R : R165Endo p)
    (hR : R165SelfAdjoint p R) (hi : ∀ X, R (R X) = R X)
    (a d : OmegaHaarAnchorIndex) (n : TreeN) (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (R X) =
      omegaHaarCompletion_energy p (p3Observed p R a d n X) +
      omegaHaarCompletion_energy p (omegaHaarCompletion_difference p
        (omegaHaarCompletion_responseIterate p a d n (R X)) (p3Observed p R a d n X)) := by
  unfold p3Observed
  have h := p3_projection_energy_split p R hR hi (omegaHaarCompletion_responseIterate p a d n (R X))
  rw [omegaHaarCompletion_responseIterate_energy] at h
  exact h.symm

theorem p3_observation_no_loss_iff (p : OmegaNode TreeN.zero) (R : R165Endo p)
    (hR : R165SelfAdjoint p R) (hi : ∀ X, R (R X) = R X)
    (a d : OmegaHaarAnchorIndex) (n : TreeN) (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p (R X) = omegaHaarCompletion_energy p (p3Observed p R a d n X) ↔
    omegaHaarCompletion_responseIterate p a d n (R X) = p3Observed p R a d n X := by
  have h := p3_observation_defect p R hR hi a d n X
  constructor
  · intro he
    rw [he] at h
    have hz := CRing.add_left_cancel (h.symm.trans (add_zero _).symm)
    rw [← omegaHaarCompletion_pair_self] at hz
    exact (omegaHaarCompletion_difference_zero_iff p _ _).mp ((omegaHaarCompletion_pair_definite p _).mp hz)
  · intro he
    have hz := (omegaHaarCompletion_difference_zero_iff p _ _).mpr he
    rw [hz,← omegaHaarCompletion_pair_self p (omegaHaarCompletion_zero p),omegaHaarCompletion_pair_zero_left,add_zero] at h
    exact h

theorem p3_iter_adjoint (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (X Y : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (omegaHaarCompletion_responseIterate p a d n X) Y =
      omegaHaarCompletion_pair p X (omegaHaarCompletion_responseIterate p d a n Y) := by
  calc
    _ = omegaHaarCompletion_pair p (omegaHaarCompletion_responseIterate p a d n X)
      (omegaHaarCompletion_responseIterate p a d n (omegaHaarCompletion_responseIterate p d a n Y)) := by
        rw [omegaHaarCompletion_responseIterate_inverse]
    _ = _ := omegaHaarCompletion_responseIterate_pair p a d n X _

theorem p3_iter_difference (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (n : TreeN) (X Y : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_responseIterate p a d n (omegaHaarCompletion_difference p X Y) =
      omegaHaarCompletion_difference p (omegaHaarCompletion_responseIterate p a d n X)
        (omegaHaarCompletion_responseIterate p a d n Y) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← p3_iter_adjoint p d a n C _,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right,p3_iter_adjoint p d a n C X,p3_iter_adjoint p d a n C Y]

theorem p3_observation_memory (p : OmegaNode TreeN.zero) (R : R165Endo p)
    (hR : R165SelfAdjoint p R) (hi : ∀ X, R (R X) = R X)
    (a d : OmegaHaarAnchorIndex) (m n : TreeN) (X : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_difference p (p3Observed p R a d (m+n) X)
      (p3Observed p R a d m (p3Observed p R a d n X)) =
    R (omegaHaarCompletion_responseIterate p a d m (omegaHaarCompletion_difference p
      (omegaHaarCompletion_responseIterate p a d n (R X)) (p3Observed p R a d n X))) := by
  unfold p3Observed
  rw [omegaHaarCompletion_responseIterate_add,hi,
    ← r165SelfAdjoint_difference p R hR,← p3_iter_difference]

def p3AngleFactor (l : TreeR QStar) : TreeR QStar := omegaRealTwo*l + -𝟙

theorem p3_sector_compression (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_reminimize p a (omegaHaarCompletion_responseStep p a d U) =
      omegaHaarCompletion_scale p (p3AngleFactor l) U := by
  unfold omegaHaarCompletion_responseStep
  rw [omegaHaarCompletion_reminimize_reflection]
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    omegaHaarAngleMode_product p a d l U h,h.1]
  apply omegaHaarCompletion_pair_ext p
  intro C
  unfold p3AngleFactor
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]
  exact p3_alg_compress _ _ _

theorem p3_sector_mode_defect (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p) (h : OmegaHaarAngleMode p a d l U) :
    omegaHaarCompletion_energy p U + -omegaHaarCompletion_energy p
      (omegaHaarCompletion_reminimize p a (omegaHaarCompletion_responseStep p a d U)) =
      ((omegaRealTwo*omegaRealTwo)*((𝟙 + -l)*l))*omegaHaarCompletion_energy p U := by
  rw [p3_sector_compression p a d l U h,omegaHaarCompletion_energy_scale]
  unfold p3AngleFactor omegaRealTwo
  exact p3_alg_loss _ _

theorem p3_path_strict_loss (o : OmegaNode TreeN.zero) (b d : TreeN)
    (hlt : TreeN.PathLT b d) (x : Child (r248Arity b)) (ρ : R248Word b) :
    (𝟘 : TreeR QStar) < omegaHaarCompletion_energy o (r249Eta o b (x::ρ)) +
      -omegaHaarCompletion_energy o (omegaHaarCompletion_reminimize o (r249Base o b)
        (omegaHaarCompletion_responseStep o (r249Base o b) (r249Deep o b d (x::ρ)) (r249Eta o b (x::ρ)))) := by
  rw [p3_sector_mode_defect o _ _ _ _ (r249_eta_angleMode o b d (TreeN.le_of_lt hlt) (x::ρ))]
  have he : (𝟘 : TreeR QStar) < omegaHaarCompletion_energy o (r249Eta o b (x::ρ)) := by
    rw [← omegaHaarCompletion_pair_self,r249_eta_norm,← TreeR.ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (r249C_norm_pos b x ρ)
  have hf : (𝟘 : TreeR QStar) < (𝟙 + -TreeR.ofQ (r249Lambda b d (Word.depth (x::ρ)))) *
      TreeR.ofQ (r249Lambda b d (Word.depth (x::ρ))) := by
    rw [← TreeR.ofQ_one,← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_mul,← TreeR.ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (r249C_factor_pos b d hlt x ρ)
  have ht : (𝟘 : TreeR QStar) < omegaRealTwo := by
    unfold omegaRealTwo
    rw [← TreeR.ofQ_one,← TreeR.ofQ_add,← TreeR.ofQ_zero]
    exact TreeR.ofQ_lt_ofQ r241C_two_pos
  exact TreeR.mul_pos (TreeR.mul_pos (TreeR.mul_pos ht ht) hf) he

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3Observed
#print axioms LocalStar.Rootless.p3_projection_energy_split
#print axioms LocalStar.Rootless.p3_observation_defect
#print axioms LocalStar.Rootless.p3_observation_no_loss_iff
#print axioms LocalStar.Rootless.p3_iter_adjoint
#print axioms LocalStar.Rootless.p3_iter_difference
#print axioms LocalStar.Rootless.p3_observation_memory
#print axioms LocalStar.Rootless.p3AngleFactor
#print axioms LocalStar.Rootless.p3_sector_compression
#print axioms LocalStar.Rootless.p3_sector_mode_defect
#print axioms LocalStar.Rootless.p3_path_strict_loss
