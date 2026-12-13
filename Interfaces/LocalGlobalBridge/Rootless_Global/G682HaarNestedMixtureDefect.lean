import Rootless_Global.G680HaarBinaryMixtureRadical

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

theorem r180Mix_general_defect_cert : polyCheck
    ((vv i0*vv i1+(PE.one + -vv i0)*vv i2)+
      -(vv i0*(vv i0*vv i3+(PE.one + -vv i0)*vv i5)+(PE.one + -vv i0)*(vv i0*vv i6+(PE.one + -vv i0)*vv i4)))
    ((vv i0*(vv i1 + -vv i3)+(PE.one + -vv i0)*(vv i2 + -vv i4))+
      (vv i0*(PE.one + -vv i0))*((vv i3 + -vv i5)+ -(vv i6 + -vv i4)))=true := by decide +kernel

theorem r180Mix_general_defect (p : OmegaNode TreeN.zero) (P Q : R165Endo p) (t : R175Scalar) (U V : R174Vector p) :
    r179Defect p (r179Mix p t P Q) U V =
    (t*r179Defect p P U V+(𝟙 + -t)*r179Defect p Q U V)+
    (t*(𝟙 + -t))*omegaHaarCompletion_pair p (omegaHaarCompletion_difference p (P U) (Q U))
      (omegaHaarCompletion_difference p (P V) (Q V)) := by
  unfold r179Defect r179Mix
  rw [r169Frame_pair_right p (P V) (Q V) U,
    r169Frame_pair_left,r169Frame_pair_right,r169Frame_pair_right,
    omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
    omegaHaarCompletion_pair_difference_right]
  exact polyCheck_sound (lookup [t,omegaHaarCompletion_pair p U (P V),omegaHaarCompletion_pair p U (Q V),
    omegaHaarCompletion_pair p (P U) (P V),omegaHaarCompletion_pair p (Q U) (Q V),
    omegaHaarCompletion_pair p (P U) (Q V),omegaHaarCompletion_pair p (Q U) (P V)]) r180Mix_general_defect_cert

theorem r180Mix_general_nonneg (p : OmegaNode TreeN.zero) (P Q : R165Endo p) (t : R175Scalar)
    (ht : 𝟘 ≤ t) (hs : 𝟘 ≤ 𝟙 + -t) (U : R174Vector p)
    (hP : 𝟘 ≤ r179Defect p P U U) (hQ : 𝟘 ≤ r179Defect p Q U U) :
    𝟘 ≤ r179Defect p (r179Mix p t P Q) U U := by
  rw [r180Mix_general_defect]
  apply (TreeR.nonneg_iff _).2
  have h1 := (TreeR.nonneg_iff _).1 ht
  have h2 := (TreeR.nonneg_iff _).1 hs
  exact TreeR.rnonneg_add (TreeR.rnonneg_add (TreeR.rnonneg_mul h1 ((TreeR.nonneg_iff _).1 hP))
    (TreeR.rnonneg_mul h2 ((TreeR.nonneg_iff _).1 hQ)))
    (TreeR.rnonneg_mul (TreeR.rnonneg_mul h1 h2) ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_pair_nonneg p _)))

inductive R180MixtureTree (p : OmegaNode TreeN.zero) where
  | leaf (P : R165Endo p) (adj : R165SelfAdjoint p P) (idem : ∀ U, P (P U)=P U)
  | blend (t : R175Scalar) (nonneg : 𝟘 ≤ t) (comp : 𝟘 ≤ 𝟙 + -t) (L R : R180MixtureTree p)

def r180MixtureEval (p : OmegaNode TreeN.zero) : R180MixtureTree p → R165Endo p
  | .leaf P _ _ => P
  | .blend t _ _ L R => r179Mix p t (r180MixtureEval p L) (r180MixtureEval p R)

theorem r180Mixture_selfAdjoint (p : OmegaNode TreeN.zero) (T : R180MixtureTree p) : R165SelfAdjoint p (r180MixtureEval p T) := by
  induction T with
  | leaf P adj idem => exact adj
  | blend t hn hc L R ihL ihR => exact r179Mix_selfAdjoint p t _ _ ihL ihR

theorem r180Mixture_defect_nonneg (p : OmegaNode TreeN.zero) (T : R180MixtureTree p) (U : R174Vector p) :
    𝟘 ≤ r179Defect p (r180MixtureEval p T) U U := by
  induction T with
  | leaf P adj idem =>
    change 𝟘 ≤ r179Defect p P U U
    rw [r179Projector_defect_zero p P adj idem]
    exact TreeR.le_refl _
  | blend t hn hc L R ihL ihR => exact r180Mix_general_nonneg p _ _ t hn hc U ihL ihR

theorem r180Mixture_compression_nonneg (p : OmegaNode TreeN.zero) (T : R180MixtureTree p) (E : R165Endo p)
    (hE : R165SelfAdjoint p E) (he : ∀ U, E (E U)=E U) (U : R174Vector p) (hU : E U=U) :
    𝟘 ≤ r179Defect p (r179Compression p E (r180MixtureEval p T)) U U := by
  rw [r179Compression_defect p E _ hE he U U hU]
  exact (TreeR.nonneg_iff _).2 (TreeR.rnonneg_add ((TreeR.nonneg_iff _).1 (r180Mixture_defect_nonneg p T U))
    ((TreeR.nonneg_iff _).1 (omegaHaarCompletion_pair_nonneg p _)))

end Rootless
end LocalStar
