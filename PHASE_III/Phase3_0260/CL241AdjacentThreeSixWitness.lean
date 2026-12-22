import Phase3_0260.CL241AdjacentNarrowSplit
import Phase3_0260.CL241AdjacentChildPreparation
import Phase3_0260.CL241AdjacentOrbitReturns

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentThreeSixWitness
open Energy SComplex PolyId AdjacentBalancedSpan AdjacentOrbitPlane AdjacentOrbitReturns AdjacentNarrowSplit AdjacentChildPreparation

local notation "N" => OmegaNode TreeN.zero
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "E" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "W" => StarCompression.turn
local notation "o" => TreeN.zero
local notation "one" => TreeN.one
local notation "nx" => TreeN.succ
def widthNine : TreeN := nx (nx (nx (nx (nx (nx one)))))
def turnThree (u : N) (k d : TreeN) (x : H u) : H u := W u k d (W u k d (W u k d x))

private theorem threeAdd (u : N) (k d : TreeN) (x y : H u) :
    turnThree u k d (A u x y) = A u (turnThree u k d x) (turnThree u k d y) := by
  unfold turnThree
  simp only [NativeCompoundFrame.turn_add]

private theorem threeScale (u : N) (k d : TreeN) (r : TreeR QStar) (x : H u) :
    turnThree u k d (S u r x) = S u r (turnThree u k d x) := by
  unfold turnThree
  simp only [NativeCompoundFrame.turn_scale]

private theorem threeFixed (u : N) (k d : TreeN) (x : H u) (h : W u k d x = x) :
    turnThree u k d x = x := by unfold turnThree; rw [h,h,h]

private theorem middleSubset (c : TreeN)
    (h : InL c (omegaSelectedChildIndices (nx one))) :
    InL c (omegaSelectedChildIndices (nx widthNine)) :=
  omegaSelectedChildIndices_step_subset _ c (omegaSelectedChildIndices_step_subset _ c
    (omegaSelectedChildIndices_step_subset _ c (omegaSelectedChildIndices_step_subset _ c
      (omegaSelectedChildIndices_step_subset _ c (omegaSelectedChildIndices_step_subset _ c h)))))

private theorem widthLe : TreeN.PathLE one widthNine := by decide +kernel

private theorem fixedGap (u : N) : W u one widthNine (narrowGap u) = narrowGap u := by
  unfold narrowGap
  rw [NativeCompoundFrame.turn_add]
  let b (i : TreeN) := D u (p3ckFlowTail u (omegaStep o u i) o) (p3ckFlowTail u (omegaStep o u i) one)
  have h0 : W u one widthNine (b o) = b o :=
    turnFixesNarrowDifference u one o widthNine mfirst
      (omegaSelectedChildIndices_step_subset _) middleSubset
  have h1 : W u one widthNine (b one) = b one :=
    turnFixesNarrowDifference u one o widthNine msecond
      (omegaSelectedChildIndices_step_subset _) middleSubset
  change A u (W u one widthNine (b o)) (W u one widthNine (b one)) = A u (b o) (b one)
  rw [h0,h1]

private theorem tripleContrast (u : N) :
    turnThree u one widthNine (branchFlow u one contrast) = branchFlow u one contrast :=
  balancedPlaneTripleReturn u one widthNine contrast widthLe middleSubset contrastBalanced adjacentQuarter

private theorem doubleUniform (u : N) :
    W u one widthNine (W u one widthNine (branchFlow u one (fun _ => 𝟙))) = branchFlow u one (fun _ => 𝟙) :=
  uniformFlowDoubleReturn u one widthNine widthLe middleSubset

local notation "pc" => PE.var o
local notation "pb" => PE.var one
local notation "pr" => PE.var (nx one)
local notation "ph" => PE.var (nx (nx one))
local notation "ptt" => PE.var (nx (nx (nx one)))
local notation "pg" => PE.var (nx (nx (nx (nx one))))
local notation "pa" => PE.var (nx (nx (nx (nx (nx one)))))
local notation "pz" => PE.var (nx (nx (nx (nx (nx (nx one))))))

private theorem shiftCertificate : polyCheck
    (pc * (pb + (pr * (ph + -(ptt * pg)) + pa)) + pz +
      -(pc * (pb + (pr * ph + pa)) + pz))
    (-(pc * (pr * ptt)) * pg) = true := by decide +kernel

theorem preparedOrbitThreeSix (u : N) (m : TreeN) :
    let v := omegaStep o u bfirst.idx
    let x := preparedChild u o m bfirst
    let g := mixedGap v one widthNine (fun _ => 𝟙)
    let c := coneCoefficient o bfirst * TreeR.ofQ (inv (omegaNoteArity (nx o)))
    D v (turnThree v one widthNine x) x = S v (-(c * (TreeR.ofQ rate * omegaRealTwo))) g ∧
    turnThree v one widthNine (turnThree v one widthNine x) = x := by
  let v := omegaStep o u bfirst.idx
  let x := preparedChild u o m bfirst
  let y := preparedConePart u o bfirst
  let z := D v x y
  let g := mixedGap v one widthNine (fun _ => 𝟙)
  let h := branchFlow v one (fun _ => 𝟙)
  let c := coneCoefficient o bfirst * TreeR.ofQ (inv (omegaNoteArity (nx o)))
  let b := narrowGap v
  let a := branchFlow v one contrast
  let F := turnThree v one widthNine
  change D v (F x) x = S v (-(c * (TreeR.ofQ rate * omegaRealTwo))) g ∧ F (F x) = x
  obtain ⟨hx,hz⟩ := preparedChildSplitFixedResidual u o m one widthNine bfirst
  change x = A v y z at hx
  change W v one widthNine z = z at hz
  have he : x = A v (S v c (A v b (A v (S v (TreeR.ofQ rate) h) a))) z := by
    rw [hx]
    unfold y preparedConePart
    dsimp only
    rw [binaryTailInTernaryPlane,omegaHaarCompletion_scale_mul]
  have hb : F b = b := threeFixed v one widthNine b (fixedGap v)
  have ha : F a = a := tripleContrast v
  have hzz : F z = z := threeFixed v one widthNine z hz
  have hu : F h = D v h (S v omegaRealTwo g) := by
    unfold F turnThree h
    rw [doubleUniform]
    exact (actualTurnsOnUniformPart v one widthNine widthLe middleSubset).1
  have hu₂ : F (F h) = h := by
    unfold F turnThree h
    rw [doubleUniform,doubleUniform,doubleUniform]
  have hx₃ : F x = A v (S v c (A v b (A v (S v (TreeR.ofQ rate) (F h)) a))) z := by
    change turnThree v one widthNine x = _
    rw [he,threeAdd,threeScale,threeAdd,threeAdd,threeScale]
    change A v (S v c (A v (F b) (A v (S v (TreeR.ofQ rate) (F h)) (F a)))) (F z) = _
    rw [hb,ha,hzz]
  constructor
  · have hh := congrArg (fun w => D v (F x) w) he
    refine hh.trans ?_
    rw [hx₃,hu]
    apply omegaHaarCompletion_pair_ext v
    intro X
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_pair_scale_right,neg_mul]
    let vb := E v X b
    let vh := E v X h
    let vg := E v X g
    let va := E v X a
    let vz := E v X z
    change c * (vb + (TreeR.ofQ rate * (vh + -(omegaRealTwo * vg)) + va)) + vz +
      -(c * (vb + (TreeR.ofQ rate * vh + va)) + vz) =
        -(c * (TreeR.ofQ rate * omegaRealTwo) * vg)
    rw [← neg_mul (c * (TreeR.ofQ rate * omegaRealTwo)) vg]
    exact polyCheck_sound (ρ := lookup [c,vb,TreeR.ofQ rate,vh,omegaRealTwo,vg,va,vz]) shiftCertificate
  · rw [hx₃]
    unfold F
    rw [threeAdd,threeScale,threeAdd,threeAdd,threeScale]
    change A v (S v c (A v (F b) (A v (S v (TreeR.ofQ rate) (F (F h))) (F a)))) (F z) = x
    rw [hb,hu₂,ha,hzz,← he]

end LocalStar.Rootless.AdjacentThreeSixWitness
