module

public import LocalStar.BarycentricFlowCauchy

@[expose] public section

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ)
namespace LocalStar
namespace SComplex
open FTree Ground

variable {b : TreeN}

def advIota (c : Child b) (n : TreeN) : BaryPtE b := BaryPtE.mk (vertexPt (chainW c n))

def advRootDist (x : BaryPtE b) : QStar := bdistE (BaryPtE.mk (vertexPt ([] : Word (Child b)))) x

def advRho (x : BaryPtE b) : TreeN :=
  TreeQ.findFirst (fun n => decide (advRootDist x ≤ natCast n)) (archBound (advRootDist x))

theorem advRho_iota (c : Child b) (N : TreeN) : advRho (advIota c N) = N := by
  have hd : advRootDist (advIota c N) = natCast N := bdist_root_chain c N
  unfold advRho
  rw [hd]
  let p : TreeN → Bool := fun n => decide ((natCast N : QStar) ≤ natCast n)
  have hpN : p N = true := decide_eq_true (natCast_le (TreeN.le_refl N))
  have hfuel : p (archBound (natCast N : QStar)) = true := decide_eq_true (le_archBound _)
  have hr : p (TreeQ.findFirst p (archBound (natCast N : QStar))) = true := TreeQ.findFirst_true hfuel
  have hmin := (TreeQ.findFirst_spec p (archBound (natCast N : QStar))).1
  apply TreeN.le_antisymm
  · apply TreeN.le_of_not_lt
    intro hlt
    have := hmin N hlt
    rw [hpN] at this
    exact Bool.noConfusion this
  · apply TreeN.le_of_not_lt
    intro hlt
    exact natCast_lt (K := QStar) hlt (of_decide_eq_true hr)

theorem adv_choiceNN_of_baryChoice (c : Child b) (h : BaryChoice b) : TreeR.ChoiceNN := by
  intro P hP
  obtain ⟨f, hf⟩ := h (fun k x => P k (advRho x)) (fun k => by
    obtain ⟨N, hN⟩ := hP k
    exact ⟨advIota c N, by rw [advRho_iota]; exact hN⟩)
  exact ⟨fun k => advRho (f k), hf⟩

theorem adv_baryChoice_iff_choiceNN (c : Child b) : BaryChoice b ↔ TreeR.ChoiceNN :=
  ⟨adv_choiceNN_of_baryChoice c, baryChoice_of_choiceNN⟩

end SComplex
end LocalStar

end
