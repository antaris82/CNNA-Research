import Phase3_0064.ShellDefectBridge
import Rootless_Global.G596MarkedShellProjector

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p

def p3boMarkedNormal (v : OmegaNode TreeN.zero) (cs : List TreeN) : H :=
  r164ShellNormal p (r164MarkedShellEdges v cs) (r164MarkedShellSign v)

def p3boMarkedDefect (v : OmegaNode TreeN.zero) (cs : List TreeN) (U : H) : H :=
  p3bnShellDefect p (r164MarkedShellEdges v cs) (r164MarkedShellSign v) (r164MarkedShellReciprocal cs) U

theorem p3bo_marked_normal_coord_in (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hc : NodupL cs) (e : OmegaOrientedEdge TreeN.zero) (he : InL e (r164MarkedShellEdges v cs)) :
    r164EdgeCoord p (p3boMarkedNormal p v cs) e = r164MarkedShellSign v e :=
  r164EdgeSum_coord_in p _ (r164MarkedShell_nodup v cs hc) _ e he

theorem p3bo_marked_normal_coord_out (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hc : NodupL cs) (e : OmegaOrientedEdge TreeN.zero) (he : ¬ InL e (r164MarkedShellEdges v cs)) :
    r164EdgeCoord p (p3boMarkedNormal p v cs) e = 𝟘 :=
  r164EdgeSum_coord_out p _ (r164MarkedShell_nodup v cs hc) _ e he

theorem p3bo_adjacent_normal_pair (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) :
    E (p3boMarkedNormal p v cs) (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds) = -𝟙 := by
  let w := omegaStep TreeN.zero v c
  have hF : InL (v,c) (r164MarkedShellEdges v cs) := Or.inr (inL_mapL (fun a => (v,a)) he)
  have hG : InL (v,c) (r164MarkedShellEdges w ds) := Or.inl (omegaChildStar_parentEdge TreeN.zero v c).symm
  have h := r163Completion_pair_overlap p (p3boMarkedNormal p v cs) (p3boMarkedNormal p w ds)
    (r164MarkedShellEdges v cs) (r164MarkedShellEdges w ds) (v,c)
    (fun f hf => (r164EdgeCoord_drop p _ f).symm.trans (p3bo_marked_normal_coord_out p v cs hc f hf))
    (fun f hf => (r164EdgeCoord_drop p _ f).symm.trans (p3bo_marked_normal_coord_out p w ds hd f hf))
    (fun f hf hg => r164MarkedShell_adjacent_overlap v c cs ds f hf hg)
  rw [← r164EdgeCoord_drop,← r164EdgeCoord_drop,p3bo_marked_normal_coord_in p v cs hc _ hF,
    p3bo_marked_normal_coord_in p w ds hd _ hG] at h
  have hn : (v,c) ≠ (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) := by
    intro h0
    exact (omega_parent_ne_self TreeN.zero v) (congrArg Prod.fst h0).symm
  have hw : (v,c) = (omegaParent TreeN.zero w,omegaIncoming TreeN.zero w) :=
    (omegaChildStar_parentEdge TreeN.zero v c).symm
  unfold r164MarkedShellSign at h
  rw [ite_eq_right hn,ite_eq_left hw,one_mul] at h
  exact h

theorem p3bo_adjacent_defect_on_normal (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) :
    p3boMarkedDefect p (omegaStep TreeN.zero v c) ds (p3boMarkedNormal p v cs) =
      omegaHaarCompletion_scale p (-r164MarkedShellReciprocal ds) (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds) := by
  unfold p3boMarkedDefect p3bnShellDefect
  change omegaHaarCompletion_scale p (r164MarkedShellReciprocal ds * E (p3boMarkedNormal p v cs)
    (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds)) (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds) = _
  rw [p3bo_adjacent_normal_pair p v c cs ds hc hd he,mul_neg,mul_one]

theorem p3bo_adjacent_defect_compression (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) :
    p3boMarkedDefect p v cs (p3boMarkedDefect p (omegaStep TreeN.zero v c) ds (p3boMarkedNormal p v cs)) =
      omegaHaarCompletion_scale p (r164MarkedShellReciprocal cs * r164MarkedShellReciprocal ds) (p3boMarkedNormal p v cs) := by
  rw [p3bo_adjacent_defect_on_normal p v c cs ds hc hd he]
  unfold p3boMarkedDefect p3bnShellDefect
  change omegaHaarCompletion_scale p (r164MarkedShellReciprocal cs * E
    (omegaHaarCompletion_scale p (-r164MarkedShellReciprocal ds) (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds))
    (p3boMarkedNormal p v cs)) (p3boMarkedNormal p v cs) = _
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_comm p (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds)
    (p3boMarkedNormal p v cs),p3bo_adjacent_normal_pair p v c cs ds hc hd he,neg_mul_neg,mul_one]

theorem p3bo_retained_shell_child_normal (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (U : H) :
    E (r164EdgeProjection p (r164MarkedShellEdges v cs) U)
      (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds) = -r164EdgeCoord p U (v,c) := by
  let w := omegaStep TreeN.zero v c
  let F := r164MarkedShellEdges v cs
  have hF : InL (v,c) F := Or.inr (inL_mapL (fun a => (v,a)) he)
  have hG : InL (v,c) (r164MarkedShellEdges w ds) := Or.inl (omegaChildStar_parentEdge TreeN.zero v c).symm
  have h := r163Completion_pair_overlap p (r164EdgeProjection p F U) (p3boMarkedNormal p w ds)
    F (r164MarkedShellEdges w ds) (v,c)
    (fun f hf => (r164EdgeCoord_drop p _ f).symm.trans
      (r164EdgeSum_coord_out p F (r164MarkedShell_nodup v cs hc) _ f hf))
    (fun f hf => (r164EdgeCoord_drop p _ f).symm.trans (p3bo_marked_normal_coord_out p w ds hd f hf))
    (fun f hf hg => r164MarkedShell_adjacent_overlap v c cs ds f hf hg)
  rw [← r164EdgeCoord_drop,← r164EdgeCoord_drop,p3bo_marked_normal_coord_in p w ds hd _ hG] at h
  have hcoord : r164EdgeCoord p (r164EdgeProjection p F U) (v,c) = r164EdgeCoord p U (v,c) :=
    r164EdgeSum_coord_in p F (r164MarkedShell_nodup v cs hc) _ _ hF
  have hw : (v,c) = (omegaParent TreeN.zero w,omegaIncoming TreeN.zero w) :=
    (omegaChildStar_parentEdge TreeN.zero v c).symm
  rw [hcoord] at h
  unfold r164MarkedShellSign at h
  rw [ite_eq_left hw,mul_neg,mul_one] at h
  exact h

theorem p3bo_retained_shell_child_defect_energy (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) (U : H) :
    let X := r164EdgeProjection p (r164MarkedShellEdges v cs) U
    E X (p3boMarkedDefect p (omegaStep TreeN.zero v c) ds X) =
      r164MarkedShellReciprocal ds * (r164EdgeCoord p U (v,c) * r164EdgeCoord p U (v,c)) := by
  dsimp only
  unfold p3boMarkedDefect p3bnShellDefect
  rw [omegaHaarCompletion_pair_scale_right]
  change (r164MarkedShellReciprocal ds * E (r164EdgeProjection p (r164MarkedShellEdges v cs) U)
    (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds)) * E (r164EdgeProjection p (r164MarkedShellEdges v cs) U)
    (p3boMarkedNormal p (omegaStep TreeN.zero v c) ds) = _
  rw [p3bo_retained_shell_child_normal p v c cs ds hc hd he,mul_assoc,neg_mul_neg]

theorem p3bo_marked_defect_fixes_normal (v : OmegaNode TreeN.zero) (cs : List TreeN)
    (hc : NodupL cs) : p3boMarkedDefect p v cs (p3boMarkedNormal p v cs) = p3boMarkedNormal p v cs :=
  p3bn_shell_defect_normal p _ _ _ (r164MarkedShell_nodup v cs hc) (r164MarkedShell_normalizes v cs)

theorem p3bo_adjacent_defect_order_sensitive (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (ha : r164MarkedShellReciprocal cs * r164MarkedShellReciprocal ds ≠ 𝟙) :
    p3boMarkedDefect p v cs (p3boMarkedDefect p (omegaStep TreeN.zero v c) ds (p3boMarkedNormal p v cs)) ≠
      p3boMarkedDefect p (omegaStep TreeN.zero v c) ds (p3boMarkedDefect p v cs (p3boMarkedNormal p v cs)) := by
  intro h
  rw [p3bo_adjacent_defect_compression p v c cs ds hc hd he,
    p3bo_marked_defect_fixes_normal p v cs hc,p3bo_adjacent_defect_on_normal p v c cs ds hc hd he] at h
  let w := omegaStep TreeN.zero v c
  have h0 := congrArg (fun U : H => E U (p3boMarkedNormal p w ds)) h
  change E (omegaHaarCompletion_scale p (r164MarkedShellReciprocal cs * r164MarkedShellReciprocal ds) (p3boMarkedNormal p v cs)) (p3boMarkedNormal p w ds) =
    E (omegaHaarCompletion_scale p (-r164MarkedShellReciprocal ds) (p3boMarkedNormal p w ds)) (p3boMarkedNormal p w ds) at h0
  have hn : r164MarkedShellReciprocal ds * E (p3boMarkedNormal p w ds) (p3boMarkedNormal p w ds) = 𝟙 := by
    unfold p3boMarkedNormal
    rw [r164ShellNormal_sq p _ (r164MarkedShell_nodup w ds hd)]
    exact r164MarkedShell_normalizes w ds
  rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    p3bo_adjacent_normal_pair p v c cs ds hc hd he,mul_neg,mul_one,neg_mul,hn] at h0
  have h1 := congrArg (fun z : TreeR QStar => -z) h0
  rw [neg_neg,neg_neg] at h1
  exact ha h1

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3boMarkedNormal
#print axioms LocalStar.Rootless.p3boMarkedDefect
#print axioms LocalStar.Rootless.p3bo_marked_normal_coord_in
#print axioms LocalStar.Rootless.p3bo_marked_normal_coord_out
#print axioms LocalStar.Rootless.p3bo_adjacent_normal_pair
#print axioms LocalStar.Rootless.p3bo_adjacent_defect_on_normal
#print axioms LocalStar.Rootless.p3bo_adjacent_defect_compression

#print axioms LocalStar.Rootless.p3bo_retained_shell_child_normal
#print axioms LocalStar.Rootless.p3bo_retained_shell_child_defect_energy

#print axioms LocalStar.Rootless.p3bo_marked_defect_fixes_normal
#print axioms LocalStar.Rootless.p3bo_adjacent_defect_order_sensitive
