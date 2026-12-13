import Rootless_Global.G594HaarBalancedShellProjection

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r164ShellProjection_overlap (p : OmegaNode TreeN.zero) (F G : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (hG : NodupL G)
    (s z : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t u : TreeR QStar) (e : OmegaOrientedEdge TreeN.zero)
    (hFG : ∀ f, InL f F → InL f G → f = e) (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r164ShellProjection p F s t U) (r164ShellProjection p G z u V) =
      r164EdgeCoord p (r164ShellProjection p F s t U) e * r164EdgeCoord p (r164ShellProjection p G z u V) e := by
  rw [r164EdgeCoord_drop,r164EdgeCoord_drop]
  apply r163Completion_pair_overlap p _ _ F G e
  · intro f hf
    rw [← r164EdgeCoord_drop]
    exact r164ShellProjection_coord_out p F hF s t U f hf
  · intro f hf
    rw [← r164EdgeCoord_drop]
    exact r164ShellProjection_coord_out p G hG z u V f hf
  · exact hFG

theorem r164ShellProjection_transfer (p : OmegaNode TreeN.zero) (F G : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (hG : NodupL G)
    (s z : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t u : TreeR QStar) (e : OmegaOrientedEdge TreeN.zero)
    (hFG : ∀ f, InL f F → InL f G → f = e) (U : OmegaHaarNamedEnergyCompletion p) :
    r164ShellProjection p G z u (r164ShellProjection p F s t U) =
      omegaHaarCompletion_scale p (r164EdgeCoord p (r164ShellProjection p F s t U) e) (r164ShellProjection p G z u (r163EdgeUnit p e)) := by
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [← r164ShellProjection_selfAdjoint p G z u C,omegaHaarCompletion_pair_scale_right,
    ← r164ShellProjection_selfAdjoint p G z u C (r163EdgeUnit p e),
    omegaHaarCompletion_pair_comm p (r164ShellProjection p G z u C) (r164ShellProjection p F s t U),
    r164ShellProjection_overlap p F G hF hG s z t u e hFG] <;> rfl

theorem r164ShellProjection_unitCoord (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F)
    (s : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t : TreeR QStar) (e : OmegaOrientedEdge TreeN.zero) (he : InL e F) :
    r164EdgeCoord p (r164ShellProjection p F s t (r163EdgeUnit p e)) e = 𝟙 + -(t * (s e * s e)) := by
  rw [r164ShellProjection_coord_in p F hF s t _ e he]
  have hn : omegaHaarCompletion_pair p (r163EdgeUnit p e) (r164ShellNormal p F s) = s e := by
    rw [omegaHaarCompletion_pair_comm]
    exact r164EdgeSum_coord_in p F hF s e he
  rw [hn,show r164EdgeCoord p (r163EdgeUnit p e) e = 𝟙 from r163EdgeUnit_pair_self p e,mul_assoc]

theorem r164ShellProjection_compression (p : OmegaNode TreeN.zero) (F G : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (hG : NodupL G)
    (s z : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t u : TreeR QStar) (e : OmegaOrientedEdge TreeN.zero) (heG : InL e G)
    (hFG : ∀ f, InL f F → InL f G → f = e) (U : OmegaHaarNamedEnergyCompletion p) :
    r164ShellProjection p F s t (r164ShellProjection p G z u (r164ShellProjection p F s t U)) =
      omegaHaarCompletion_scale p (r164EdgeCoord p (r164ShellProjection p F s t U) e * (𝟙 + -(u * (z e * z e))))
        (r164ShellProjection p F s t (r163EdgeUnit p e)) := by
  rw [r164ShellProjection_transfer p G F hG hF z s u t e (fun f hf hg => hFG f hg hf),
    r164ShellProjection_transfer p F G hF hG s z t u e hFG]
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_scale_left]
  change omegaHaarCompletion_scale p (r164EdgeCoord p (r164ShellProjection p F s t U) e *
    r164EdgeCoord p (r164ShellProjection p G z u (r163EdgeUnit p e)) e) _ = _
  rw [r164ShellProjection_unitCoord p G hG z u e heG]
  rfl

theorem r164ShellProjection_angle (p : OmegaNode TreeN.zero) (F G : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) (hG : NodupL G)
    (s z : (OmegaOrientedEdge TreeN.zero) → TreeR QStar) (t u : TreeR QStar) (e : OmegaOrientedEdge TreeN.zero) (heF : InL e F) (heG : InL e G)
    (ht : t * SComplex.sumRL F (fun f => s f * s f) = 𝟙)
    (hFG : ∀ f, InL f F → InL f G → f = e) :
    r164ShellProjection p F s t (r164ShellProjection p G z u (r164ShellProjection p F s t
      (r164ShellProjection p F s t (r163EdgeUnit p e)))) =
      omegaHaarCompletion_scale p ((𝟙 + -(t * (s e * s e))) * (𝟙 + -(u * (z e * z e))))
        (r164ShellProjection p F s t (r163EdgeUnit p e)) := by
  rw [r164ShellProjection_idem p F hF s t ht,r164ShellProjection_compression p F G hF hG s z t u e heG hFG,
    r164ShellProjection_unitCoord p F hF s t e heF]

end Rootless
end LocalStar
