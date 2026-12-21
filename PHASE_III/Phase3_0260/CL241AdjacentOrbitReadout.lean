import Phase3_0260.CL241AdjacentOrbitRational
import Phase3_0260.CL241AdjacentOrbitCoordinates

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentOrbitReadout
open Energy AdjacentBalancedSpan AdjacentNarrowSplit AdjacentChildPreparation AdjacentPreparedState
open AdjacentThreeSixWitness AdjacentOrbitCoordinates AdjacentOrbitRational

local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "one" => TreeN.one
local notation "nx" => TreeN.succ
local notation "branch" => omegaStep o
local notation "C" => r164EdgeCoord
local notation "T" => p3ckFlowTail

def newlyReachedEdge (v : N) : OmegaOrientedEdge o := (branch v mthird.idx,o)

private theorem freshOffBinaryCut (v : N) (n : TreeN) :
    ¬ InL (newlyReachedEdge v) (omegaSectorEdgeCut o v (r248Arity o) n) := by
  intro h
  obtain ⟨w,j,_,he⟩ := omegaSectorEdgeCut_member o v (r248Arity o) n _ h
  have hp := congrArg (fun e => omegaModeRelativeWord v e.1) he
  change omegaModeRelativeWord v (omegaDescend o v [mthird.idx]) =
    omegaModeRelativeWord v (omegaDescend o v (ArityEmbedding.wordOmega w)) at hp
  rw [omegaModeRelativeWord_descend,omegaModeRelativeWord_descend] at hp
  have hh : InL mthird.idx (mapL ArityEmbedding.letterOmega w) := by
    change InL mthird.idx (ArityEmbedding.wordOmega w)
    rw [← hp]
    exact Or.inl rfl
  obtain ⟨a,_,ha⟩ := inL_mapL_inv hh
  change mthird.idx = a.idx at ha
  have hlt : TreeN.PathLT mthird.idx (r248Arity o) := by rw [ha]; exact a.lt
  exact TreeN.lt_irrefl _ hlt

theorem preparedFreshZero (u : N) (m : TreeN) :
    let v := branch u bfirst.idx
    C v (preparedChild u o m bfirst) (newlyReachedEdge v) = 𝟘 := by
  let v := branch u bfirst.idx
  let f := newlyReachedEdge v
  have hc : OmegaInCone o v f.1 := ⟨[mthird.idx],rfl⟩
  have hz : C u (T u v o) f = 𝟘 := p3ck_tail_off_cut u v o f (freshOffBinaryCut v)
  change C v (preparedChild u o m bfirst) f = 𝟘
  unfold preparedChild
  rw [rebasePreservesEdgeCoordinate,preparedStateChildConeCoordinate u o m bfirst f hc,hz,mul_zero]

theorem freshGap (v : N) :
    C v (mixedGap v one widthNine (fun _ => 𝟙)) (newlyReachedEdge v) =
      TreeR.ofQ (inv (omegaNoteArity (nx one)) + -inv (omegaNoteArity (nx widthNine))) := by
  let w := branch v mthird.idx
  let f := newlyReachedEdge v
  have hc : OmegaInCone o w f.1 := ⟨[],rfl⟩
  rw [mixedGapChildCone v one widthNine _ mthird f hc,TreeR.ofQ_one,one_mul]
  let head : Child (r248Arity widthNine) := ⟨o,TreeN.zero_lt_succ _⟩
  have hn := p3ck_tail_selected v w one [] mfirst
  have hw := p3ck_tail_selected v w widthNine [] head
  change C v (T v w one) f = TreeR.ofQ (omegaGeometricVariationProfile (nx one) o) at hn
  change C v (T v w widthNine) f = TreeR.ofQ (omegaGeometricVariationProfile (nx widthNine) o) at hw
  change C v (T v w one) f + -C v (T v w widthNine) f = _
  rw [hn,hw,omegaGeometricVariationProfile_zero,omegaGeometricVariationProfile_zero,
    ← TreeR.ofQ_neg,← TreeR.ofQ_add]

theorem actualRowReadThree (u : N) (m j : TreeN) :
    let v := branch u bfirst.idx
    let x := preparedChild u o m bfirst
    C v (turnThree v one widthNine x) (v,j) = C v x (v,j) := by
  let v := branch u bfirst.idx
  let x := preparedChild u o m bfirst
  let f : OmegaOrientedEdge o := (v,j)
  let g := mixedGap v one widthNine (fun _ => 𝟙)
  let c := coneCoefficient o bfirst * TreeR.ofQ (inv (omegaNoteArity (nx o)))
  have hh := congrArg (fun y => C v y f) (preparedOrbitThreeSix u m).1
  unfold r164EdgeCoord at hh
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left] at hh
  change C v (turnThree v one widthNine x) f + -C v x f =
    -(c * (TreeR.ofQ rate * omegaRealTwo)) * C v g f at hh
  rw [mixedGapFirstRowZero,mul_zero] at hh
  exact eq_of_add_neg_eq_zero hh

theorem freshReadPositive : (𝟘 : TreeR QStar) < TreeR.ofQ freshValue := by
  have ha : (𝟘 : QStar) < omegaNoteArity (nx one) := natCast_pos (TreeN.zero_lt_succ _)
  have ht : (𝟘 : QStar) < 𝟙 + 𝟙 := natCast_pos (n := nx (nx o)) (TreeN.zero_lt_succ _)
  have hh : (𝟘 : QStar) < freshValue := mul_pos ht (inv_pos (mul_pos ha (mul_pos ha ha)))
  rw [← TreeR.ofQ_zero (K := QStar)]
  exact TreeR.ofQ_lt_ofQ hh

theorem actualFreshReadZeroThreeSix (u : N) (m : TreeN) :
    let v := branch u bfirst.idx
    let x := preparedChild u o m bfirst
    let f := newlyReachedEdge v
    C v x f = 𝟘 ∧ C v (turnThree v one widthNine x) f = TreeR.ofQ freshValue ∧
      C v (turnThree v one widthNine (turnThree v one widthNine x)) f = 𝟘 := by
  let v := branch u bfirst.idx
  let x := preparedChild u o m bfirst
  let f := newlyReachedEdge v
  let g := mixedGap v one widthNine (fun _ => 𝟙)
  let c := coneCoefficient o bfirst * TreeR.ofQ (inv (omegaNoteArity (nx o)))
  have hzero : C v x f = 𝟘 := preparedFreshZero u m
  have h := preparedOrbitThreeSix u m
  refine ⟨hzero,?_,(congrArg (fun y => C v y f) h.2).trans hzero⟩
  have hh := congrArg (fun y => C v y f) h.1
  unfold r164EdgeCoord at hh
  rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_scale_left] at hh
  change C v (turnThree v one widthNine x) f + -C v x f =
    -(c * (TreeR.ofQ rate * omegaRealTwo)) * C v g f at hh
  rw [hzero,neg_zero,add_zero,freshGap] at hh
  have hc : c = TreeR.ofQ prepQ := by
    unfold c coneCoefficient omegaRealTwo prepQ
    rw [← TreeR.ofQ_one (K := QStar),← TreeR.ofQ_add]
    simp only [← TreeR.ofQ_mul]
  have htwo : omegaRealTwo = TreeR.ofQ ((𝟙 + 𝟙) : QStar) := by
    rw [TreeR.ofQ_add,TreeR.ofQ_one]
    rfl
  rw [hc,htwo,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_neg,← TreeR.ofQ_mul,freshArithmetic] at hh
  exact hh

end LocalStar.Rootless.AdjacentOrbitReadout
