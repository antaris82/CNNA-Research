import Phase3_0260.CL241AdjacentOrbitReadout

open CSR CRing TreeR
namespace LocalStar.Rootless.AdjacentOrbitSeparation
open Energy AdjacentNarrowSplit AdjacentChildPreparation AdjacentThreeSixWitness AdjacentOrbitReadout

theorem preparedThreeReturnsRowNotState (u : OmegaNode TreeN.zero) (m : TreeN) :
    let v := omegaStep TreeN.zero u bfirst.idx
    let x := preparedChild u TreeN.zero m bfirst
    let y := turnThree v TreeN.one widthNine x
    (∀ i, r164EdgeCoord v y (v,i) = r164EdgeCoord v x (v,i)) ∧ y ≠ x ∧
      turnThree v TreeN.one widthNine y = x := by
  let v := omegaStep TreeN.zero u bfirst.idx
  let x := preparedChild u TreeN.zero m bfirst
  let y := turnThree v TreeN.one widthNine x
  refine ⟨actualRowReadThree u m,?_,(preparedOrbitThreeSix u m).2⟩
  intro he
  have ht := actualFreshReadZeroThreeSix u m
  have hr := congrArg (fun z => r164EdgeCoord v z (newlyReachedEdge v)) he
  change r164EdgeCoord v y (newlyReachedEdge v) = r164EdgeCoord v x (newlyReachedEdge v) at hr
  have h0 : r164EdgeCoord v x (newlyReachedEdge v) = 𝟘 := ht.1
  have h1 : r164EdgeCoord v y (newlyReachedEdge v) = TreeR.ofQ AdjacentOrbitRational.freshValue := ht.2.1
  rw [h0,h1] at hr
  exact TreeR.lt_irrefl _ (hr ▸ freshReadPositive)

end LocalStar.Rootless.AdjacentOrbitSeparation
