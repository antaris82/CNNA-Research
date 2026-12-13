import LocalStar.CliffordShell

open CSR CRing TField TOField FinSum

namespace LocalStar.Run2B03

open Cliff

theorem coxeterFifth (a : Child four → QStar) :
    coxF (coxF (coxF (coxF (coxF a)))) = a := by
  apply Shell.shellZ_injective
  simp only [shellZ_coxF, Shell.cox_pow5]

theorem coxeterMovesChildSpike :
    coxF (delta q1 (𝟙 : QStar)) ≠ delta q1 (𝟙 : QStar) := by
  intro fixed
  have entry := congrFun fixed q2
  rw [coxF_q2, delta_self, delta_ne (𝟙 : QStar) (by decide : q2 ≠ q1)] at entry
  exact one_ne_zero' entry

theorem coxeterChildOrbitOrderFive :
    let a := delta q1 (𝟙 : QStar)
    coxF a ≠ a ∧ coxF (coxF a) ≠ a ∧ coxF (coxF (coxF a)) ≠ a ∧
      coxF (coxF (coxF (coxF a))) ≠ a := by
  let a := delta q1 (𝟙 : QStar)
  change coxF a ≠ a ∧ coxF (coxF a) ≠ a ∧ coxF (coxF (coxF a)) ≠ a ∧
    coxF (coxF (coxF (coxF a))) ≠ a
  have first : coxF a ≠ a := coxeterMovesChildSpike
  refine ⟨first, ?_, ?_, ?_⟩
  · intro second
    have three := congrArg coxF second
    have five := congrArg (fun x => coxF (coxF (coxF x))) second
    exact first ((three.symm.trans five.symm).trans (coxeterFifth a))
  · intro third
    have six := congrArg (fun x => coxF (coxF (coxF x))) third
    exact first ((congrArg coxF (coxeterFifth a)).symm.trans (six.trans third))
  · intro fourth
    exact first ((congrArg coxF fourth).symm.trans (coxeterFifth a))

end LocalStar.Run2B03

#print axioms LocalStar.Run2B03.coxeterFifth
#print axioms LocalStar.Run2B03.coxeterMovesChildSpike
#print axioms LocalStar.Run2B03.coxeterChildOrbitOrderFive
