import Rootless_Global.G599MarkedShellCliffordPlane

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r167ShellProjection_crossCoord (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (s : OmegaOrientedEdge TreeN.zero → TreeR QStar) (t : TreeR QStar)
    (e f : OmegaOrientedEdge TreeN.zero) (he : InL e F) (hf : InL f F) (hne : f ≠ e) :
    r164EdgeCoord p (r164ShellProjection p F s t (r163EdgeUnit p e)) f = -((t * s e) * s f) := by
  have hn : omegaHaarCompletion_pair p (r163EdgeUnit p e) (r164ShellNormal p F s) = s e := by
    rw [omegaHaarCompletion_pair_comm]
    exact r164EdgeSum_coord_in p F hF s e he
  have hz : r164EdgeCoord p (r163EdgeUnit p e) f = 𝟘 := r163EdgeUnit_pair_distinct p e f hne
  rw [r164ShellProjection_coord_in p F hF s t _ f hf,hn,hz,zero_add]

theorem r167ShellProjection_modes_pair (p : OmegaNode TreeN.zero) (F : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (s : OmegaOrientedEdge TreeN.zero → TreeR QStar) (t : TreeR QStar)
    (ht : t * SComplex.sumRL F (fun e => s e * s e) = 𝟙) (e f : OmegaOrientedEdge TreeN.zero) :
    omegaHaarCompletion_pair p (r164ShellProjection p F s t (r163EdgeUnit p e))
      (r164ShellProjection p F s t (r163EdgeUnit p f)) =
      r164EdgeCoord p (r164ShellProjection p F s t (r163EdgeUnit p e)) f := by
  rw [← r164ShellProjection_selfAdjoint p F s t (r164ShellProjection p F s t (r163EdgeUnit p e)) (r163EdgeUnit p f),
    r164ShellProjection_idem p F hF s t ht] <;> rfl

theorem r167MarkedShell_mode_pair (p v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (e f : OmegaOrientedEdge TreeN.zero) :
    omegaHaarCompletion_pair p (r164MarkedShellProjector p v cs (r163EdgeUnit p e))
      (r164MarkedShellProjector p v cs (r163EdgeUnit p f)) =
      r164EdgeCoord p (r164MarkedShellProjector p v cs (r163EdgeUnit p e)) f :=
  r167ShellProjection_modes_pair p _ (r164MarkedShell_nodup v cs hc) _ _ (r164MarkedShell_normalizes v cs) e f

theorem r167MarkedShell_mode_coord_self (p v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (r164MarkedShellEdges v cs)) :
    r164EdgeCoord p (r164MarkedShellProjector p v cs (r163EdgeUnit p e)) e = 𝟙 + -r164MarkedShellReciprocal cs := by
  have h := r164ShellProjection_unitCoord p _ (r164MarkedShell_nodup v cs hc)
    (r164MarkedShellSign v) (r164MarkedShellReciprocal cs) e he
  rw [r164MarkedShellSign_sq,mul_one] at h
  exact h

theorem r167MarkedShell_mode_pair_self (p v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs)
    (e : OmegaOrientedEdge TreeN.zero) (he : InL e (r164MarkedShellEdges v cs)) :
    omegaHaarCompletion_pair p (r164MarkedShellProjector p v cs (r163EdgeUnit p e))
      (r164MarkedShellProjector p v cs (r163EdgeUnit p e)) = 𝟙 + -r164MarkedShellReciprocal cs := by
  rw [r167MarkedShell_mode_pair p v cs hc,r167MarkedShell_mode_coord_self p v cs hc e he]

theorem r167MarkedShell_incoming_sign (v : OmegaNode TreeN.zero) (c : TreeN) :
    r164MarkedShellSign (omegaStep TreeN.zero v c) (v,c) = -𝟙 := by
  unfold r164MarkedShellSign
  rw [omegaChildStar_parentEdge,ite_eq_left rfl]

theorem r167MarkedShell_outgoing_sign (v : OmegaNode TreeN.zero) (c : TreeN) :
    r164MarkedShellSign v (v,c) = 𝟙 := by
  unfold r164MarkedShellSign
  rw [ite_eq_right (fun h => omega_parent_ne_self TreeN.zero v (congrArg Prod.fst h).symm)]

theorem r167MarkedShell_incoming_mem (v : OmegaNode TreeN.zero) (c : TreeN) (cs : List TreeN) :
    InL (v,c) (r164MarkedShellEdges (omegaStep TreeN.zero v c) cs) :=
  Or.inl (omegaChildStar_parentEdge TreeN.zero v c).symm

theorem r167MarkedShell_outgoing_mem (v : OmegaNode TreeN.zero) (c : TreeN) (cs : List TreeN) (hc : InL c cs) :
    InL (v,c) (r164MarkedShellEdges v cs) := Or.inr (inL_mapL (fun a => (v,a)) hc)

theorem r167MiddleShell_cross_coord (p v : OmegaNode TreeN.zero) (c d : TreeN) (ds : List TreeN)
    (hd : NodupL ds) (he : InL d ds) :
    r164EdgeCoord p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c)))
      (omegaStep TreeN.zero v c,d) = r164MarkedShellReciprocal ds := by
  have h := r167ShellProjection_crossCoord p _ (r164MarkedShell_nodup (omegaStep TreeN.zero v c) ds hd)
    (r164MarkedShellSign (omegaStep TreeN.zero v c)) (r164MarkedShellReciprocal ds)
    (v,c) (omegaStep TreeN.zero v c,d) (r167MarkedShell_incoming_mem v c ds)
    (r167MarkedShell_outgoing_mem (omegaStep TreeN.zero v c) d ds he)
    (fun h => omega_step_ne_self TreeN.zero v c (congrArg Prod.fst h))
  simp only [r167MarkedShell_incoming_sign,r167MarkedShell_outgoing_sign,mul_neg,mul_one,neg_neg] at h
  exact h

theorem r167MiddleShell_modes_pair (p v : OmegaNode TreeN.zero) (c d : TreeN) (ds : List TreeN)
    (hd : NodupL ds) (he : InL d ds) :
    omegaHaarCompletion_pair p
      (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c)))
      (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (omegaStep TreeN.zero v c,d))) =
      r164MarkedShellReciprocal ds := by
  rw [r167MarkedShell_mode_pair p _ ds hd,r167MiddleShell_cross_coord p v c d ds hd he]

end Rootless
end LocalStar
