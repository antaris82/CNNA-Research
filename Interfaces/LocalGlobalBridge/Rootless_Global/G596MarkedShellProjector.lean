import Rootless_Global.G595HaarShellAngleCompression
import Rootless_Global.G133OmegaMarkedStarEnergy
import Rootless_Global.G102AdjacentStarOverlap
import Rootless_Ends.H0CommonPast

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

def r164MarkedShellEdges (v : OmegaNode TreeN.zero) (cs : List TreeN) : List (OmegaOrientedEdge TreeN.zero) :=
  (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) :: omegaMarkedStarEdges v cs

def r164MarkedShellSign (v : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) : TreeR QStar :=
  if e = (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) then -𝟙 else 𝟙

theorem r164MarkedShellSign_sq (v : OmegaNode TreeN.zero) (e : OmegaOrientedEdge TreeN.zero) :
    r164MarkedShellSign v e * r164MarkedShellSign v e = 𝟙 := by
  unfold r164MarkedShellSign
  by_cases h : e = (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)
  · rw [ite_eq_left h,neg_mul_neg,one_mul]
  · rw [ite_eq_right h,one_mul]

theorem r164MarkedOutgoing_nodup (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs) :
    NodupL (omegaMarkedStarEdges v cs) := by
  induction cs with
  | nil => trivial
  | cons c cs ih =>
    change NodupL ((v,c) :: omegaMarkedStarEdges v cs)
    constructor
    · intro h
      obtain ⟨d,hd,he⟩ := inL_mapL_inv h
      have hdc : d = c := (congrArg Prod.snd he).symm
      exact hc.1 (hdc ▸ hd)
    · exact ih hc.2

theorem r164MarkedShell_nodup (v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs) :
    NodupL (r164MarkedShellEdges v cs) := by
  constructor
  · intro h
    obtain ⟨d,_,he⟩ := inL_mapL_inv h
    exact omega_parent_ne_self TreeN.zero v (congrArg Prod.fst he)
  · exact r164MarkedOutgoing_nodup v cs hc

theorem r164MarkedShell_count (v : OmegaNode TreeN.zero) (cs : List TreeN) :
    countL (r164MarkedShellEdges v cs) = TreeN.succ (countL cs) := by
  have h : countL (omegaMarkedStarEdges v cs) = countL cs := by
    induction cs with
    | nil => rfl
    | cons c cs ih => exact congrArg TreeN.succ ih
  exact congrArg TreeN.succ h

theorem r164RealSumOnes {α : Type} (F : List α) :
    SComplex.sumRL F (fun _ => (𝟙 : TreeR QStar)) = TreeR.ofQ (natCast (countL F)) := by
  induction F with
  | nil => rfl
  | cons e F ih =>
    change (𝟙 : TreeR QStar) + SComplex.sumRL F (fun _ => 𝟙) = TreeR.ofQ (𝟙 + natCast (countL F))
    rw [ih,TreeR.ofQ_add,TreeR.ofQ_one]

def r164MarkedShellReciprocal (cs : List TreeN) : TreeR QStar :=
  TreeR.ofQ (inv (natCast (TreeN.succ (countL cs))))

theorem r164MarkedShell_normalizes (v : OmegaNode TreeN.zero) (cs : List TreeN) :
    r164MarkedShellReciprocal cs * SComplex.sumRL (r164MarkedShellEdges v cs)
      (fun e => r164MarkedShellSign v e * r164MarkedShellSign v e) = 𝟙 := by
  rw [SComplex.sumRL_congr _ (fun e _ => r164MarkedShellSign_sq v e),r164RealSumOnes,r164MarkedShell_count]
  unfold r164MarkedShellReciprocal
  rw [← TreeR.ofQ_mul,LocalStar.inv_mul_self (LocalStar.ne_zero_of_pos (natCast_pos (TreeN.zero_lt_succ (countL cs)))),TreeR.ofQ_one]

def r164MarkedShellProjector (p v : OmegaNode TreeN.zero) (cs : List TreeN) (U : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  r164ShellProjection p (r164MarkedShellEdges v cs) (r164MarkedShellSign v) (r164MarkedShellReciprocal cs) U

theorem r164MarkedShellProjector_idem (p v : OmegaNode TreeN.zero) (cs : List TreeN) (hc : NodupL cs) (U : OmegaHaarNamedEnergyCompletion p) :
    r164MarkedShellProjector p v cs (r164MarkedShellProjector p v cs U) = r164MarkedShellProjector p v cs U :=
  r164ShellProjection_idem p _ (r164MarkedShell_nodup v cs hc) _ _ (r164MarkedShell_normalizes v cs) U

theorem r164MarkedShellProjector_selfAdjoint (p v : OmegaNode TreeN.zero) (cs : List TreeN) (U V : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_pair p (r164MarkedShellProjector p v cs U) V = omegaHaarCompletion_pair p U (r164MarkedShellProjector p v cs V) :=
  r164ShellProjection_selfAdjoint p _ _ _ U V

theorem r164MarkedShell_adjacent_overlap (v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN) (f : OmegaOrientedEdge TreeN.zero)
    (hf : InL f (r164MarkedShellEdges v cs)) (hg : InL f (r164MarkedShellEdges (omegaStep TreeN.zero v c) ds)) :
    f = (v,c) := by
  change f = (omegaParent TreeN.zero (omegaStep TreeN.zero v c),omegaIncoming TreeN.zero (omegaStep TreeN.zero v c)) ∨
    InL f (omegaMarkedStarEdges (omegaStep TreeN.zero v c) ds) at hg
  cases hg with
  | inl he => exact he.trans (omegaChildStar_parentEdge TreeN.zero v c)
  | inr he =>
    obtain ⟨d,_,hd⟩ := inL_mapL_inv he
    change f = (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v) ∨ InL f (omegaMarkedStarEdges v cs) at hf
    cases hf with
    | inl hp => exact (r161Parent_ne_child v c (congrArg Prod.fst (hp.symm.trans hd))).elim
    | inr ho =>
      obtain ⟨a,_,ha⟩ := inL_mapL_inv ho
      exact (omega_step_ne_self TreeN.zero v c (congrArg Prod.fst (ha.symm.trans hd)).symm).elim

theorem r164MarkedShell_adjacent_angle (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs) :
    let w := omegaStep TreeN.zero v c
    let U := r164MarkedShellProjector p v cs (r163EdgeUnit p (v,c))
    r164MarkedShellProjector p v cs (r164MarkedShellProjector p w ds (r164MarkedShellProjector p v cs U)) =
      omegaHaarCompletion_scale p ((𝟙 + -r164MarkedShellReciprocal cs) * (𝟙 + -r164MarkedShellReciprocal ds)) U := by
  dsimp only
  have hF : InL (v,c) (r164MarkedShellEdges v cs) := Or.inr (inL_mapL (fun a => (v,a)) he)
  have hG : InL (v,c) (r164MarkedShellEdges (omegaStep TreeN.zero v c) ds) :=
    Or.inl (omegaChildStar_parentEdge TreeN.zero v c).symm
  have h := r164ShellProjection_angle p _ _ (r164MarkedShell_nodup v cs hc)
    (r164MarkedShell_nodup (omegaStep TreeN.zero v c) ds hd)
    (r164MarkedShellSign v) (r164MarkedShellSign (omegaStep TreeN.zero v c))
    (r164MarkedShellReciprocal cs) (r164MarkedShellReciprocal ds) (v,c) hF hG
    (r164MarkedShell_normalizes v cs) (fun f hf hg => r164MarkedShell_adjacent_overlap v c cs ds f hf hg)
  rw [r164MarkedShellSign_sq,r164MarkedShellSign_sq,mul_one,mul_one] at h
  exact h

theorem r164MarkedShell_factor (cs : List TreeN) :
    (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs =
      TreeR.ofQ ((𝟙 : QStar) + -inv (natCast (TreeN.succ (countL cs)))) := by
  unfold r164MarkedShellReciprocal
  rw [TreeR.ofQ_add,TreeR.ofQ_one,TreeR.ofQ_neg]

theorem r164BinaryTernaryShell_factorQ :
    ((𝟙 : QStar) + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one)))) *
      (𝟙 + -inv (natCast (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))))) = eps TreeN.one :=
  of_decide_eq_true (inst := decEqK _ _) rfl

theorem r164BinaryTernaryShell_angleFactor (cs ds : List TreeN)
    (hc : countL cs = TreeN.succ TreeN.one) (hd : countL ds = TreeN.succ (TreeN.succ TreeN.one)) :
    ((𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs) * (𝟙 + -r164MarkedShellReciprocal ds) =
      TreeR.ofQ (eps (K := QStar) TreeN.one) := by
  rw [r164MarkedShell_factor,r164MarkedShell_factor,← TreeR.ofQ_mul,hc,hd,r164BinaryTernaryShell_factorQ]

theorem r164BinaryTernaryShell_angle (p v : OmegaNode TreeN.zero) (c : TreeN) (cs ds : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : InL c cs)
    (h2 : countL cs = TreeN.succ TreeN.one) (h3 : countL ds = TreeN.succ (TreeN.succ TreeN.one)) :
    let w := omegaStep TreeN.zero v c
    let U := r164MarkedShellProjector p v cs (r163EdgeUnit p (v,c))
    r164MarkedShellProjector p v cs (r164MarkedShellProjector p w ds (r164MarkedShellProjector p v cs U)) =
      omegaHaarCompletion_scale p (TreeR.ofQ (eps (K := QStar) TreeN.one)) U := by
  have h := r164MarkedShell_adjacent_angle p v c cs ds hc hd he
  dsimp only at h ⊢
  rw [r164BinaryTernaryShell_angleFactor cs ds h2 h3] at h
  exact h

theorem r164BinaryShell_factorQ_ne_zero :
    (𝟙 : QStar) + -inv (natCast (TreeN.succ (TreeN.succ TreeN.one))) ≠ 𝟘 :=
  of_decide_eq_true (inst := @instDecidableNot _ (decEqK _ _)) rfl

theorem r164BinaryShell_mode_nonzero (p v : OmegaNode TreeN.zero) (c : TreeN) (cs : List TreeN)
    (hc : NodupL cs) (he : InL c cs) (h2 : countL cs = TreeN.succ TreeN.one) :
    r164MarkedShellProjector p v cs (r163EdgeUnit p (v,c)) ≠ omegaHaarCompletion_zero p := by
  have hF : InL (v,c) (r164MarkedShellEdges v cs) := Or.inr (inL_mapL (fun a => (v,a)) he)
  have h := r164ShellProjection_unitCoord p _ (r164MarkedShell_nodup v cs hc)
    (r164MarkedShellSign v) (r164MarkedShellReciprocal cs) (v,c) hF
  rw [r164MarkedShellSign_sq,mul_one,r164MarkedShell_factor,h2] at h
  change r164EdgeCoord p (r164MarkedShellProjector p v cs (r163EdgeUnit p (v,c))) (v,c) = _ at h
  intro hz
  rw [hz] at h
  unfold r164EdgeCoord at h
  rw [omegaHaarCompletion_pair_zero_left] at h
  exact r164BinaryShell_factorQ_ne_zero (TreeR.ofQ_injective (h.symm.trans TreeR.ofQ_zero.symm))

end Rootless
end LocalStar
