import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
-- CL-102 (claim 504245a3009847319eb431f2a951d278): accepted candidate file candidates/CL-102/504245a3009847319eb431f2a951d278/C102Split.lean, body verbatim; integrated as native module Phase3_0212.C102Split.

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless

namespace C102

abbrev N := OmegaNode TreeN.zero
abbrev Coeff := TreeN → QStar

def balanced (k : TreeN) (A : Coeff) : Prop :=
  FinSum.sumC (r248Arity k) (fun i => A i.idx) = 𝟘

def aadd (A D : Coeff) : Coeff := fun i => A i + D i
def ascale (r : QStar) (A : Coeff) : Coeff := fun i => r * A i
def remove (k : TreeN) (j : Child (r248Arity k)) (A : Coeff) : Coeff :=
  fun i => A i + -(A j.idx * r249Amplitude k j i)

theorem remove_zero (k : TreeN) (j : Child (r248Arity k)) (A : Coeff) :
    remove k j A j.idx = 𝟘 := by
  unfold remove
  rw [r249_amp_selected,mul_one,add_neg_cancel]

theorem remove_balanced (k : TreeN) (j : Child (r248Arity k)) (A : Coeff) (hA : balanced k A) :
    balanced k (remove k j A) := by
  unfold balanced remove at *
  rw [FinSum.sumC_add,FinSum.sumC_neg,FinSum.sumC_mul_left,hA,
    r249_amp_balanced,mul_zero,neg_zero,add_zero]

theorem remove_split (k : TreeN) (j : Child (r248Arity k)) (A : Coeff) :
    aadd (remove k j A) (ascale (A j.idx) (r249Amplitude k j)) = A := by
  funext i
  unfold aadd remove ascale
  rw [add_assoc,neg_add_cancel,add_zero]

theorem remove_unique (k : TreeN) (j : Child (r248Arity k)) (A D : Coeff) (a : QStar)
    (hz : D j.idx = 𝟘)
    (hs : ∀ i : Child (r248Arity k), A i.idx = D i.idx + a*r249Amplitude k j i.idx) :
    a = A j.idx ∧ ∀ i : Child (r248Arity k), D i.idx = remove k j A i.idx := by
  have ha := hs j
  rw [hz,r249_amp_selected,mul_one,zero_add] at ha
  refine ⟨ha.symm, fun i => ?_⟩
  unfold remove
  rw [ha,hs i,add_assoc,add_neg_cancel,add_zero]

def factor (k : TreeN) : QStar := 𝟙 + -inv (r249P k)

def qpair (k : TreeN) (A D : Coeff) : QStar :=
  factor k * FinSum.sumC (r248Arity k) (fun i => A i.idx * D i.idx)

theorem actual_qpair (o : N) (k : TreeN) (A D : Coeff) (hA : balanced k A) (hD : balanced k D) :
    omegaHaarCompletion_pair o (r249Block o k [] A) (r249Block o k [] D) =
      ofQ (qpair k A D) :=
  r249_block_pair_same o k [] A D hA hD

theorem qpair_read (k : TreeN) (j : Child (r248Arity k)) (A : Coeff) (hA : balanced k A) :
    qpair k A (r249Amplitude k j) = A j.idx :=
  r249_table_pair k j A hA

private theorem qpair_comm (k : TreeN) (A D : Coeff) : qpair k A D = qpair k D A := by
  unfold qpair
  apply congrArg (fun z : QStar => factor k * z)
  apply FinSum.sumC_congr
  intro i
  exact mul_comm _ _

private theorem qpair_add_l (k : TreeN) (A D X : Coeff) :
    qpair k (aadd A D) X = qpair k A X + qpair k D X := by
  unfold qpair aadd
  rw [← left_distrib,← FinSum.sumC_add]
  apply congrArg (fun z : QStar => factor k * z)
  apply FinSum.sumC_congr
  intro i
  exact right_distrib _ _ _

private theorem qpair_mul_l (k : TreeN) (a : QStar) (A D : Coeff) :
    qpair k (ascale a A) D = a * qpair k A D := by
  have hs : FinSum.sumC (r248Arity k) (fun i => ascale a A i.idx * D i.idx) =
      a * FinSum.sumC (r248Arity k) (fun i => A i.idx * D i.idx) := by
    rw [← FinSum.sumC_mul_left]
    apply FinSum.sumC_congr
    intro i
    exact mul_assoc _ _ _
  unfold qpair
  rw [hs,mul_left_comm (factor k) a]

theorem actual_orthogonal (o : N) (k : TreeN) (j : Child (r248Arity k))
    (A : Coeff) (hA : balanced k A) :
    omegaHaarCompletion_pair o (r249Block o k [] (remove k j A)) (r249Eval o k [] j) = 𝟘 := by
  exact (r249_eval_pair o k [] j _ (remove_balanced k j A hA)).trans
    ((congrArg ofQ (remove_zero k j A)).trans ofQ_zero)

theorem energy_splitQ (k : TreeN) (j : Child (r248Arity k)) (A : Coeff) (hA : balanced k A) :
    qpair k A A = qpair k (remove k j A) (remove k j A) + A j.idx*A j.idx := by
  let D := remove k j A
  let V := r249Amplitude k j
  let a := A j.idx
  have hread : qpair k D V = 𝟘 :=
    (qpair_read k j D (remove_balanced k j A hA)).trans (remove_zero k j A)
  have hv : qpair k V V = 𝟙 :=
    (qpair_read k j V (r249_amp_balanced k j)).trans (r249_amp_selected k j)
  have hdv : qpair k (ascale a V) D = 𝟘 := by
    rw [qpair_mul_l,qpair_comm k V D,hread,mul_zero]
  have hvv : qpair k (ascale a V) (ascale a V) = a*a := by
    rw [qpair_mul_l,qpair_comm k V (ascale a V),qpair_mul_l,hv,mul_one]
  change qpair k A A = qpair k D D + a*a
  calc
    _ = qpair k (aadd D (ascale a V)) (aadd D (ascale a V)) :=
      congrArg (fun u => qpair k u u) (remove_split k j A).symm
    _ = _ := by
      rw [qpair_add_l,qpair_comm k D,qpair_comm k (ascale a V),qpair_add_l,qpair_add_l]
      simp only [qpair_comm k D (ascale a V),hdv,hvv,add_zero,zero_add]

theorem actual_energy_split (o : N) (k : TreeN) (j : Child (r248Arity k))
    (A : Coeff) (hA : balanced k A) :
    omegaHaarCompletion_energy o (r249Block o k [] A) =
      omegaHaarCompletion_energy o (r249Block o k [] (remove k j A)) + ofQ (A j.idx * A j.idx) := by
  rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
    actual_qpair o k A A hA hA,actual_qpair o k _ _ (remove_balanced k j A hA) (remove_balanced k j A hA),
    energy_splitQ k j A hA,ofQ_add]

end C102
