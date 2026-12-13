import Rootless_Global.G582OmegaShellSpinBridge

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar
namespace Rootless

def r162ShellGreenAct {b : TreeN} (v : OmegaNode TreeN.zero) (a : Child b → QStar) : Child b → QStar :=
  fun i => sumC b (fun j => omegaGreenUnitColumn (omegaParent TreeN.zero v)
    (omegaStep TreeN.zero v i.idx) (omegaStep TreeN.zero v j.idx) * a j)

def r162ShellReciprocal {b : TreeN} (a : Child b → QStar) : Child b → QStar :=
  fun i => a i + -(inv (natCast (TreeN.succ b)) * sumC b a)

theorem r162ShellGreenAct_eq {b : TreeN} (v : OmegaNode TreeN.zero) (a : Child b → QStar) (i : Child b) :
    r162ShellGreenAct v a i = a i + sumC b a := by
  unfold r162ShellGreenAct
  rw [sumC_congr (fun j => by rw [r161ShellGreen_entry, right_distrib, one_mul]), sumC_add,
    sumC_congr (f := fun j => delta j 𝟙 i * a j) (g := fun j => delta i 𝟙 j * a j) (fun j => by rw [delta_comm]), sumC_delta_mul]

theorem r162ShellGreenAct_total {b : TreeN} (v : OmegaNode TreeN.zero) (a : Child b → QStar) :
    sumC b (r162ShellGreenAct v a) = natCast (TreeN.succ b) * sumC b a := by
  rw [sumC_congr (fun i => r162ShellGreenAct_eq v a i), sumC_add, LocalStar.sumC_const]
  change sumC b a + natCast b * sumC b a = (𝟙 + natCast b)*sumC b a
  rw [right_distrib,one_mul]

theorem r162ShellReciprocal_green {b : TreeN} (v : OmegaNode TreeN.zero) (a : Child b → QStar) :
    r162ShellReciprocal (r162ShellGreenAct v a) = a := by
  funext i
  unfold r162ShellReciprocal
  rw [r162ShellGreenAct_eq,r162ShellGreenAct_total,inv_mul_mul_self (ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ b))),CRing.add_sub_cancel_right]

theorem r162ShellGreen_reciprocal {b : TreeN} (v : OmegaNode TreeN.zero) (a : Child b → QStar) :
    r162ShellGreenAct v (r162ShellReciprocal a) = a := by
  funext i
  rw [r162ShellGreenAct_eq]
  unfold r162ShellReciprocal
  rw [sumC_add, sumC_neg, LocalStar.sumC_const]
  let t : QStar := inv (natCast (TreeN.succ b))*sumC b a
  change (a i + -t) + (sumC b a + -(natCast b*t)) = a i
  have he : sumC b a = t + natCast b*t := by
    have h : natCast (TreeN.succ b)*t = sumC b a := by
      dsimp only [t]
      rw [← mul_assoc,mul_inv_self (ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ b))),one_mul]
    change (𝟙 + natCast b)*t = sumC b a at h
    rw [right_distrib,one_mul] at h
    exact h.symm
  rw [he,CRing.add_sub_cancel_right,add_assoc,neg_add_cancel,add_zero]

end Rootless
end LocalStar
