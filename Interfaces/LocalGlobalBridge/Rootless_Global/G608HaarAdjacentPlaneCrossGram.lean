import Rootless_Global.G607HaarThreeShellTransfer

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

theorem r167TwoStep_ne_start (v : OmegaNode TreeN.zero) (c d : TreeN) :
    omegaStep TreeN.zero (omegaStep TreeN.zero v c) d ≠ v := by
  intro h
  have hw : omegaDescend TreeN.zero v [d,c] = v := h
  have hz := omega_no_forward_cycle TreeN.zero v [d,c] hw
  cases hz

theorem r167TwoStep_ne_parent (v : OmegaNode TreeN.zero) (c d : TreeN) :
    omegaStep TreeN.zero (omegaStep TreeN.zero v c) d ≠ omegaParent TreeN.zero v := by
  intro h
  have hw : omegaDescend TreeN.zero v [omegaIncoming TreeN.zero v,d,c] = v := by
    change omegaStep TreeN.zero (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) (omegaIncoming TreeN.zero v) = v
    rw [h,omegaStep_parent]
  have hz := omega_no_forward_cycle TreeN.zero v _ hw
  cases hz

theorem r167MarkedShell_twoStep_disjoint (v : OmegaNode TreeN.zero) (c d : TreeN) (cs es : List TreeN)
    (f : OmegaOrientedEdge TreeN.zero) (hf : InL f (r164MarkedShellEdges v cs))
    (hg : InL f (r164MarkedShellEdges (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es)) : False := by
  change f = (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) ∨ InL f (omegaMarkedStarEdges v cs) at hf
  change f = (omegaParent TreeN.zero (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d),
    omegaIncoming TreeN.zero (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d)) ∨
    InL f (omegaMarkedStarEdges (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es) at hg
  rw [omegaChildStar_parentEdge TreeN.zero (omegaStep TreeN.zero v c) d] at hg
  cases hf with
  | inl hp =>
    cases hg with
    | inl hq => exact r161Parent_ne_child v c (congrArg Prod.fst (hp.symm.trans hq))
    | inr ho =>
      obtain ⟨a,_,ha⟩ := inL_mapL_inv ho
      exact r167TwoStep_ne_parent v c d (congrArg Prod.fst (ha.symm.trans hp))
  | inr ho =>
    obtain ⟨a,_,ha⟩ := inL_mapL_inv ho
    cases hg with
    | inl hq => exact omega_step_ne_self TreeN.zero v c (congrArg Prod.fst (hq.symm.trans ha))
    | inr hi =>
      obtain ⟨b,_,hb⟩ := inL_mapL_inv hi
      exact r167TwoStep_ne_start v c d (congrArg Prod.fst (hb.symm.trans ha))

theorem r167ShellProjection_disjoint_pair (p : OmegaNode TreeN.zero) (F G : List (OmegaOrientedEdge TreeN.zero))
    (hF : NodupL F) (hG : NodupL G) (s z : OmegaOrientedEdge TreeN.zero → TreeR QStar) (t u : TreeR QStar)
    (hFG : ∀ f, InL f F → InL f G → False) (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r164ShellProjection p F s t U) (r164ShellProjection p G z u V) = 𝟘 := by
  let e : OmegaOrientedEdge TreeN.zero := (p,TreeN.zero)
  have hh : ∀ f, r164EdgeCoord p (r164ShellProjection p F s t U) f *
      r164EdgeCoord p (r164ShellProjection p G z u V) f = 𝟘 := by
    intro f
    cases h : memB f F with
    | false => rw [r164ShellProjection_coord_out p F hF s t U f ((memB_false_iff f F).mp h),zero_mul]
    | true =>
      have hn : ¬ InL f G := fun hg => hFG f ((memB_iff f F).mp h) hg
      rw [r164ShellProjection_coord_out p G hG z u V f hn,mul_zero]
  have h := r164ShellProjection_overlap p F G hF hG s z t u e
    (fun f hf hg => (hFG f hf hg).elim) U V
  exact h.trans (hh e)

theorem r167MarkedShell_twoStep_pair_zero (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs es : List TreeN)
    (hc : NodupL cs) (he : NodupL es) (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r164MarkedShellProjector p v cs U)
      (r164MarkedShellProjector p (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es V) = 𝟘 :=
  r167ShellProjection_disjoint_pair p _ _ (r164MarkedShell_nodup v cs hc)
    (r164MarkedShell_nodup (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es he) _ _ _ _
    (r167MarkedShell_twoStep_disjoint v c d cs es) U V

theorem r167MarkedShell_adjacent_pair (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r164MarkedShellProjector p v cs U)
      (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds V) =
      r164EdgeCoord p (r164MarkedShellProjector p v cs U) (v,c) *
        r164EdgeCoord p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds V) (v,c) :=
  r164ShellProjection_overlap p _ _ (r164MarkedShell_nodup v cs hc)
    (r164MarkedShell_nodup (omegaStep TreeN.zero v c) ds hd) _ _ _ _ (v,c)
    (r164MarkedShell_adjacent_overlap v c cs ds) U V

theorem r167MiddleShell_cross_coord_reverse (p v : OmegaNode TreeN.zero) (c d : TreeN) (ds : List TreeN)
    (hd : NodupL ds) (hm : InL d ds) :
    r164EdgeCoord p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (omegaStep TreeN.zero v c,d))) (v,c) =
      r164MarkedShellReciprocal ds := by
  rw [← r167MarkedShell_mode_pair p (omegaStep TreeN.zero v c) ds hd (omegaStep TreeN.zero v c,d) (v,c),
    omegaHaarCompletion_pair_comm p (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (omegaStep TreeN.zero v c,d)))
      (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c))),
    r167MiddleShell_modes_pair p v c d ds hd hm]

theorem r167AdjacentPlane_first_first (p v : OmegaNode TreeN.zero) (c d : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (hv : InL c cs) (hm : InL d ds) :
    omegaHaarCompletion_pair p (r165ShellMode p v c cs) (r165ShellMode p (omegaStep TreeN.zero v c) d ds) =
      (𝟙 + -r164MarkedShellReciprocal cs) * r164MarkedShellReciprocal ds := by
  unfold r165ShellMode
  rw [r167MarkedShell_adjacent_pair p v c cs ds hc hd,
    r167MarkedShell_mode_coord_self p v cs hc (v,c) (r167MarkedShell_outgoing_mem v c cs hv),
    r167MiddleShell_cross_coord_reverse p v c d ds hd hm]

theorem r167AdjacentPlane_second_second (p v : OmegaNode TreeN.zero) (c d : TreeN) (ds es : List TreeN)
    (hd : NodupL ds) (he : NodupL es) (hm : InL d ds) :
    omegaHaarCompletion_pair p
      (r164MarkedShellProjector p (omegaStep TreeN.zero v c) ds (r163EdgeUnit p (v,c)))
      (r164MarkedShellProjector p (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es (r163EdgeUnit p (omegaStep TreeN.zero v c,d))) =
      r164MarkedShellReciprocal ds * (𝟙 + -r164MarkedShellReciprocal es) := by
  rw [r167MarkedShell_adjacent_pair p (omegaStep TreeN.zero v c) d ds es hd he,
    r167MiddleShell_cross_coord p v c d ds hd hm,
    r167MarkedShell_mode_coord_self p (omegaStep TreeN.zero (omegaStep TreeN.zero v c) d) es he
      (omegaStep TreeN.zero v c,d) (r167MarkedShell_incoming_mem (omegaStep TreeN.zero v c) d es)]

end Rootless
end LocalStar
