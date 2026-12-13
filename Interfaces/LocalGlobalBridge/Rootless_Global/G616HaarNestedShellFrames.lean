import Rootless_Global.G615HaarPolarFrameTransport

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r169ShellProjection_nestedFixed (p : OmegaNode TreeN.zero) (F G : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (hG : NodupL G) (s : OmegaOrientedEdge TreeN.zero → TreeR QStar) (t u : TreeR QStar)
    (ht : t*SComplex.sumRL F (fun e => s e*s e)=𝟙) (hu : u*SComplex.sumRL G (fun e => s e*s e)=𝟙)
    (hsub : ∀ e, InL e F → InL e G) (U : OmegaHaarNamedEnergyCompletion p) :
    r164ShellProjection p G s u (r164ShellProjection p F s t U) = r164ShellProjection p F s t U := by
  let V := r164ShellProjection p F s t U
  have hV := (r164ShellProjection_fixed_iff p F hF s t ht V).mp (r164ShellProjection_idem p F hF s t ht U)
  apply (r164ShellProjection_fixed_iff p G hG s u hu V).mpr
  refine ⟨fun e he => hV.1 e (fun hf => he (hsub e hf)),?_⟩
  exact (SComplex.sumRL_sub_carrier hF hG hsub (f := fun e => s e*r164EdgeCoord p V e)
    (fun e _ he => by rw [hV.1 e he,mul_zero])).symm.trans hV.2

theorem r169MarkedShell_subset (v : OmegaNode TreeN.zero) (cs ds : List TreeN)
    (hsub : ∀ c, InL c cs → InL c ds) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (r164MarkedShellEdges v cs)) : InL e (r164MarkedShellEdges v ds) := by
  change e=(omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) ∨ InL e (omegaMarkedStarEdges v cs) at he
  cases he with
  | inl h => exact Or.inl h
  | inr h =>
    obtain ⟨c,hc,hc'⟩ := inL_mapL_inv h
    rw [hc']
    exact Or.inr (inL_mapL (fun a => (v,a)) (hsub c hc))

theorem r169MarkedShell_nestedFixed (p v : OmegaNode TreeN.zero) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hsub : ∀ c, InL c cs → InL c ds) (U : OmegaHaarNamedEnergyCompletion p) :
    r164MarkedShellProjector p v ds (r164MarkedShellProjector p v cs U) = r164MarkedShellProjector p v cs U :=
  r169ShellProjection_nestedFixed p _ _ (r164MarkedShell_nodup v cs hc) (r164MarkedShell_nodup v ds hd) _ _ _
    (r164MarkedShell_normalizes v cs) (r164MarkedShell_normalizes v ds) (r169MarkedShell_subset v cs ds hsub) U

theorem r169MarkedShell_nestedMode_pair (p v : OmegaNode TreeN.zero) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hsub : ∀ c, InL c cs → InL c ds)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (r164MarkedShellEdges v cs)) :
    omegaHaarCompletion_pair p (r164MarkedShellProjector p v cs (r163EdgeUnit p e))
      (r164MarkedShellProjector p v ds (r163EdgeUnit p e)) = 𝟙 + -r164MarkedShellReciprocal cs := by
  rw [← r164MarkedShellProjector_selfAdjoint p v ds (r164MarkedShellProjector p v cs (r163EdgeUnit p e)) (r163EdgeUnit p e),
    r169MarkedShell_nestedFixed p v cs ds hc hd hsub]
  exact r167MarkedShell_mode_coord_self p v cs hc e he

theorem r169CommonResidual_cross (p : OmegaNode TreeN.zero) (A D B : OmegaHaarNamedEnergyCompletion p)
    (a z m w : TreeR QStar) (hAD : omegaHaarCompletion_pair p A D=w)
    (hAB : omegaHaarCompletion_pair p A B=a*m) (hDB : omegaHaarCompletion_pair p D B=z*m)
    (hBB : omegaHaarCompletion_pair p B B=m) :
    omegaHaarCompletion_pair p (r168Residual p A B a) (r168Residual p D B z) = w + -(a*(z*m)) := by
  have ho := r168Residual_orthogonal p A B a m hAB hBB
  rw [r168Residual_right_pair,ho,mul_zero,neg_zero,add_zero,r168Residual_pair,hAD,
    omegaHaarCompletion_pair_comm p B D,hDB]

theorem r169MarkedLeftChange_cross (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hsub : ∀ i, InL i cs → InL i es) :
    let w := omegaStep TreeN.zero v c
    let A := r165ShellMode p v c cs
    let D := r165ShellMode p v c es
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    let m := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
    omegaHaarCompletion_pair p (r168Residual p A B a) (r168Residual p D B z) = a + -(a*(z*m)) := by
  dsimp only
  exact r169CommonResidual_cross p _ _ _ _ _ _ _
    (r169MarkedShell_nestedMode_pair p v cs es hc he hsub (v,c) (r167MarkedShell_outgoing_mem v c cs hv))
    (r168Marked_mode_pair_adjacent p v c cs ds hc hd hv)
    (r168Marked_mode_pair_adjacent p v c es ds he hd (hsub c hv))
    (r167MarkedShell_mode_pair_self p (omegaStep TreeN.zero v c) ds hd (v,c) (r167MarkedShell_incoming_mem v c ds))

theorem r169MarkedRightChange_cross (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hsub : ∀ i, InL i ds → InL i es) :
    let w := omegaStep TreeN.zero v c
    let A := r165ShellMode p v c cs
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let D := r164MarkedShellProjector p w es (r163EdgeUnit p (v,c))
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let m := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal ds
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    omegaHaarCompletion_pair p (r168Residual p B A m) (r168Residual p D A z) = m + -(m*(z*a)) := by
  dsimp only
  have hBA := (omegaHaarCompletion_pair_comm p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))) (r165ShellMode p v c cs)).trans
    ((r168Marked_mode_pair_adjacent p v c cs ds hc hd hv).trans (mul_comm _ _))
  have hDA := (omegaHaarCompletion_pair_comm p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) es (r163EdgeUnit p (v,c))) (r165ShellMode p v c cs)).trans
    ((r168Marked_mode_pair_adjacent p v c cs es hc he hv).trans (mul_comm _ _))
  exact r169CommonResidual_cross p _ _ _ _ _ _ _
    (r169MarkedShell_nestedMode_pair p (omegaStep TreeN.zero v c) ds es hd he hsub (v,c) (r167MarkedShell_incoming_mem v c ds))
    hBA hDA (r167MarkedShell_mode_pair_self p v cs hc (v,c) (r167MarkedShell_outgoing_mem v c cs hv))

end Rootless
end LocalStar
