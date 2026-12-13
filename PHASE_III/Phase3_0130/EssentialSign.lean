import Phase3_0120.BranchAccess
import Rootless_Global.G663HaarSignedFrameReflection

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

def p3dotHighLabel (F : List OmegaHaarAnchorIndex) : TreeN :=
  ArityEmbedding.bound (mapL (fun a => r248Arity a.b) F)

theorem p3dot_high_label_omits (F : List OmegaHaarAnchorIndex)
    (a : OmegaHaarAnchorIndex) (ha : InL a F) (v : OmegaNode TreeN.zero) (n : TreeN) :
    ¬ InL (v,p3dotHighLabel F) (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n) := by
  intro h
  obtain ⟨w,c,_,hw⟩ := omegaSectorEdgeCut_member TreeN.zero a.root (r248Arity a.b) n
    (v,p3dotHighLabel F) h
  have he : p3dotHighLabel F = c.idx := congrArg Prod.snd hw
  have hl : TreeN.PathLT (r248Arity a.b) (p3dotHighLabel F) :=
    ArityEmbedding.lt_bound (inL_mapL (fun d => r248Arity d.b) ha)
  exact TreeN.lt_irrefl _ (TreeN.lt_trans hl (he.symm ▸ c.lt))

theorem p3dot_high_label_common_negative (o : OmegaNode TreeN.zero)
    (F : List OmegaHaarAnchorIndex) (a : OmegaHaarAnchorIndex) (ha : InL a F)
    (v : OmegaNode TreeN.zero) :
    omegaHaarCompletion_reflection o a (r163EdgeUnit o (v,p3dotHighLabel F)) =
      omegaHaarCompletion_neg o (r163EdgeUnit o (v,p3dotHighLabel F)) :=
  r177Reflection_kernel o (omegaHaarCompletion_reminimize o a) _ (p3dr_omitted_edge_unit o a _ (p3dot_high_label_omits F a ha v))

theorem p3dot_high_label_unit (o : OmegaNode TreeN.zero)
    (F : List OmegaHaarAnchorIndex) (v : OmegaNode TreeN.zero) :
    omegaHaarCompletion_energy o (r163EdgeUnit o (v,p3dotHighLabel F)) = 𝟙 := by
  rw [← omegaHaarCompletion_pair_self, r163EdgeUnit_pair_self]

theorem p3dot_high_label_orthogonal (o : OmegaNode TreeN.zero)
    (F : List OmegaHaarAnchorIndex) (v w : OmegaNode TreeN.zero) (h : w ≠ v) :
    omegaHaarCompletion_pair o (r163EdgeUnit o (v,p3dotHighLabel F))
      (r163EdgeUnit o (w,p3dotHighLabel F)) = 𝟘 :=
  r163EdgeUnit_pair_distinct o _ _ (fun he => h (congrArg Prod.fst he))

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dot_high_label_omits
#print axioms LocalStar.Rootless.p3dot_high_label_common_negative
#print axioms LocalStar.Rootless.p3dot_high_label_unit
#print axioms LocalStar.Rootless.p3dot_high_label_orthogonal
