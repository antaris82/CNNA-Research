import Phase3_0260.CL241AdjacentOrbitGenericSplit

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentOrbitGenericPrepared
open Energy AdjacentBalancedSpan AdjacentNarrowSplit AdjacentChildPreparation AdjacentPreparedState
open AdjacentOrbitAffineEqualization AdjacentOrbitGenericWeights AdjacentOrbitGenericSplit

local notation "o" => TreeN.zero
local notation "one" => TreeN.one
local notation "nx" => TreeN.succ
local notation "N" => OmegaNode o
local notation "J" k => Child (r248Arity k)
local notation "H" u => OmegaHaarNamedEnergyCompletion u
local notation "C" => r164EdgeCoord
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "W" => StarCompression.turn

theorem genericResidualRowZero (u : N) (b m j : TreeN) (i : J b) :
    let v := omegaStep o u i.idx
    let x := preparedChild u b m i
    let y := preparedConePart u b i
    C v (D v x y) (v,j) = 𝟘 := by
  let v := omegaStep o u i.idx
  let f : OmegaOrientedEdge o := (v,j)
  let x := preparedChild u b m i
  let y := preparedConePart u b i
  have hc : OmegaInCone o v f.1 := ⟨[],rfl⟩
  change C v (D v x y) f = 𝟘
  unfold r164EdgeCoord
  rw [omegaHaarCompletion_pair_difference_left]
  change C v x f + -C v y f = 𝟘
  unfold x preparedChild
  rw [rebasePreservesEdgeCoordinate,preparedStateChildConeCoordinate u b m i f hc]
  have ht : C u (p3ckFlowTail u v b) f = C v (p3ckFlowTail v v b) f := by
    rw [← rebasePreservesEdgeCoordinate u v,rebaseTail]
  change coneCoefficient b i * C u (p3ckFlowTail u v b) f + -C v y f = 𝟘
  rw [ht]
  unfold y preparedConePart r164EdgeCoord
  rw [omegaHaarCompletion_pair_scale_left,add_neg_cancel]

private theorem initialSelf (b : TreeN) (i : J b) :
    initialWeight b i i = inv (r249P b) + -𝟙 := by
  unfold initialWeight
  have hh := congrFun (omegaFiniteSectorAmplitudeTable_extend b (fun l => r249Amplitude b i l.idx)) i
  change omegaFiniteSectorAmplitudeExtend b (fun l => r249Amplitude b i l.idx) i.idx =
    r249Amplitude b i i.idx at hh
  rw [hh,r249_amp_selected,one_mul,omegaSectorLevelDrop_decay,one_mul,
    omegaNoteDecay_succ,omegaNoteDecay_zero]
  change inv (r249P b) * 𝟙 + -𝟙 = inv (r249P b) + -𝟙
  rw [mul_one]

private theorem coneMultiplierNe (b : TreeN) (i : J b) :
    coneCoefficient b i * TreeR.ofQ (inv (r249P b)) ≠ 𝟘 := by
  have hp : r249P b ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) (nx b)
  have hm : r249M b ≠ 𝟘 := TField.natCast_succ_ne_zero (K := QStar) b
  have hρ : (𝟙 : QStar) + -inv (r249P b) ≠ 𝟘 := by
    intro he
    have hh := congrArg (fun x => r249P b * x) he
    rw [left_distrib,mul_one,mul_neg,LocalStar.mul_inv_self hp,mul_zero,r249_p_minus_one] at hh
    exact hm hh
  have hw : initialWeight b i i ≠ 𝟘 := by
    rw [initialSelf]
    intro he
    have hh := eq_of_add_neg_eq_zero he
    apply hρ
    rw [hh,add_neg_cancel]
  have lift (q : QStar) (hq : q ≠ 𝟘) : TreeR.ofQ q ≠ 𝟘 := by
    rw [← TreeR.ofQ_zero (K := QStar)]
    exact fun h => hq (TreeR.ofQ_injective h)
  have ht : omegaRealTwo ≠ 𝟘 := by
    have hh : omegaRealTwo = TreeR.ofQ ((𝟙 + 𝟙) : QStar) := by
      rw [TreeR.ofQ_add,TreeR.ofQ_one]
      rfl
    rw [hh]
    exact lift _ (TField.natCast_succ_ne_zero (K := QStar) (nx o))
  unfold coneCoefficient
  exact TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (TreeR.mul_ne_zero' ht (lift _ hρ)) (lift _ hw))
    (lift _ (TOField.inv_ne_zero hp))

theorem preparedStrictArityEqualization (u : N) (b m k d : TreeN) (i : J b)
    (hb : TreeN.PathLT b k) (hd : TreeN.PathLE k d) :
    let v := omegaStep o u i.idx
    let x := preparedChild u b m i
    (∀ i j : J k, C v (W v k d x) (v,i.idx) = C v (W v k d x) (v,j.idx)) ↔
      r248Arity b = TreeN.two ∧ r248Arity k = AdmittedStarClassification.three ∧
        r248Arity d = AdmittedStarClassification.nine := by
  let v := omegaStep o u i.idx
  let x := preparedChild u b m i
  let y := preparedConePart u b i
  let z := D v x y
  let B := narrowGapSum v b k
  let c := coneCoefficient b i * TreeR.ofQ (inv (r249P b))
  let a := generalContrast b k
  let β := c * TreeR.ofQ (meanWeight b k)
  let Z := A v z (S v c B)
  let Y := A v Z (A v (S v β (branchFlow v k (fun _ => 𝟙))) (S v c (branchFlow v k a)))
  have hb' := TreeN.le_of_lt hb
  obtain ⟨hx,hz⟩ := preparedChildSplitFixedResidual u b m k d i
  have h : x = Y := by
    change x = A v y z at hx
    rw [hx]
    unfold y preparedConePart
    dsimp only
    rw [genericRadialTailSplit _ _ _ hb',omegaHaarCompletion_scale_mul]
    change A v (S v c (A v B (A v (S v (TreeR.ofQ (meanWeight b k)) (branchFlow v k (fun _ => 𝟙)))
      (branchFlow v k a)))) z = Y
    unfold Y Z β
    rw [omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul]
    apply omegaHaarCompletion_pair_ext v
    intro w
    simp only [omegaHaarCompletion_pair_add_right]
    rw [add_comm _ (omegaHaarCompletion_pair v w z),← add_assoc]
  have hZ (j : J k) : C v (W v k d Z) (v,j.idx) = 𝟘 := by
    change W v k d z = z at hz
    unfold Z
    rw [NativeCompoundFrame.turn_add,NativeCompoundFrame.turn_scale,hz,narrowGapSumFixed _ _ _ _ hb' hd]
    unfold r164EdgeCoord
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left]
    change C v z (v,j.idx) + c * C v B (v,j.idx) = 𝟘
    rw [genericResidualRowZero u b m j.idx i,narrowGapSumRowZero,mul_zero,add_zero]
  obtain ⟨l,r,hn⟩ := generalContrastHasDistinct b k hb
  have hh := affineActualTurnRowEqualizesIff v k d a hd (selectedLabelsMonotone k d hd)
    (generalContrastBalanced b k hb') l r hn c β 𝟘 (coneMultiplierNe b i) Z hZ
  change (∀ i j : J k, C v (W v k d Y) (v,i.idx) = C v (W v k d Y) (v,j.idx)) ↔ _ at hh
  change (∀ i j : J k, C v (W v k d x) (v,i.idx) = C v (W v k d x) (v,j.idx)) ↔ _
  rw [h,hh]
  unfold AdmittedStarClassification.admittedPairs
  constructor
  · intro h
    cases h with
    | inl hp =>
      have h0 : k = o := AdmittedStarClassification.arity_injective hp.1
      exact False.elim (TreeN.not_lt_zero b (h0 ▸ hb))
    | inr hp =>
      have h1 : k = one := AdmittedStarClassification.arity_injective hp.1
      have hb1 : TreeN.PathLT b one := by rw [← h1]; exact hb
      change TreeN.PathLT b (nx o) at hb1
      have hb0 : b = o := TreeN.le_antisymm (TreeN.le_of_lt_succ hb1) (TreeN.zero_le _)
      exact ⟨congrArg r248Arity hb0,hp.1,hp.2⟩
  · intro h
    exact Or.inr h.2

end LocalStar.Rootless.AdjacentOrbitGenericPrepared
