import ActualEvenMode

open CSR CRing TField TreeR
namespace LocalStar.Rootless.ActualEvenDistance
open PolyId
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "J" k => Child (r248Arity k)
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "V" => StarCompression.visible
local notation "E" => StarCompression.star
local notation "D" => StarCompression.detail
local notation "u" => StarCompression.gain
local notation "nrm" => StarCompression.normalizer
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
abbrev cosine (k m : TreeN) := AdjacentEvenQuarter.doubleCos (u k m)
abbrev coeff (k m : TreeN) := EvenPlaneCoordinates.coeff (u k m)

def defect0 (k m : TreeN) : F := ofQ (u k m*(𝟙 + -u k m))
def phaseSize (k m : TreeN) : F := (-ofQ (coeff k m))*(defect0 k m*nrm k m)
def eta (p : N) (k m : TreeN) (f : (J k) → F) : H p := S p (-𝟙) (StarCompression.transfer p k m f)

theorem normalizes (k m : TreeN) (hkm : TreeN.PathLT k m) :
    nrm k m*nrm k m*defect0 k m = 𝟙 := by
    unfold defect0
    rw [ofQ_mul,ofQ_add,ofQ_one,ofQ_neg]
    exact StarCompression.normalizes k m hkm

theorem phase_product (k m : TreeN) (hkm : TreeN.PathLT k m) :
    phaseSize k m*nrm k m = -ofQ (coeff k m) := by
    unfold phaseSize
    rw [mul_assoc, mul_assoc (defect0 k m), mul_comm (defect0 k m), normalizes k m hkm,mul_one]

theorem phase_square (k m : TreeN) (hkm : TreeN.PathLT k m) :
    phaseSize k m*phaseSize k m = ofQ (RationalQuarterCrossing.defect (cosine k m)) := by
    have hl : phaseSize k m*phaseSize k m =
        (ofQ (coeff k m)*ofQ (coeff k m)*defect0 k m)*(nrm k m*nrm k m*defect0 k m) := by
      let C := PE.var o
      let DD := PE.var TreeN.one
      let NN := PE.var TreeN.two
      have hc : polyCheck (((-C)*(DD*NN))*((-C)*(DD*NN))) ((C*C*DD)*(NN*NN*DD)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [ofQ (coeff k m),defect0 k m,nrm k m]) hc
    rw [hl,normalizes k m hkm,mul_one]
    unfold defect0
    rw [← ofQ_mul,← ofQ_mul,EvenPlaneCoordinates.defect_mode]

private theorem mul_nonneg (x y : F) (hx : 𝟘 ≤ x) (hy : 𝟘 ≤ y) : 𝟘 ≤ x*y := by
    have h := TreeR.mul_le_mul_of_nonneg_left hx hy
    rw [mul_zero] at h
    exact h

theorem phase_nonneg (k m : TreeN) (hkm : TreeN.PathLT k m)
    (hwidth : AdjacentEvenQuarter.eight (u k m) ≤ 𝟙) : 𝟘 ≤ phaseSize k m := by
    obtain ⟨hu,hv⟩ := StarCompression.strict_gain k m hkm
    have hcoeff := EvenPlaneCoordinates.coeff_nonpos (u k m) (TOField.le_of_lt hu) hwidth
    have hc := TreeR.ofQ_le_ofQ (TOField.neg_le_neg hcoeff)
    rw [neg_zero,ofQ_zero,ofQ_neg] at hc
    have hd := TreeR.ofQ_le_ofQ (TOField.mul_nonneg (TOField.le_of_lt hu)
      (TOField.le_of_lt (RationalQuarterCrossing.gap_pos (u k m) hv)))
    rw [ofQ_zero] at hd
    unfold phaseSize defect0 StarCompression.normalizer
    exact mul_nonneg _ _ hc (mul_nonneg _ _ hd (r84C_sqrtR_nonneg _))

theorem coord_as_detail (p : N) (k m : TreeN) (f : (J k) → F) (z : Q × Q) :
    ActualEvenMode.coordEmbed p k m f z = A p (S p (ofQ z.1) (V p k f))
      (S p (ofQ (coeff k m*z.2)) (D p k m f)) := by
    unfold ActualEvenMode.coordEmbed ActualEvenMode.mode EvenPlaneCoordinates.embed StarCompression.detail
    apply omegaHaarCompletion_pair_ext p
    intro w
    repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right] | rw [omegaHaarCompletion_pair_difference_right]
    repeat first | rw [ofQ_add] | rw [ofQ_mul] | rw [ofQ_neg]
    let L := PE.var o
    let X := PE.var TreeN.one
    let C := PE.var TreeN.two
    let Y := PE.var (s TreeN.two)
    let VV := PE.var (s (s TreeN.two))
    let EE := PE.var (s (s (s TreeN.two)))
    have hc : polyCheck ((X+L*(C*Y))*VV + (-(C*Y))*EE) (X*VV+(C*Y)*(L*VV + -EE)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [ofQ (u k m),ofQ z.1,ofQ (coeff k m),ofQ z.2,B p w (V p k f),B p w (E p k m (V p k f))]) hc

theorem coord_lift (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (f : (J k) → F) (z : Q × Q) :
    ActualEvenMode.coordEmbed p k m f z = A p
      (S p (RationalQuarterLift.lift (phaseSize k m) z).1 (V p k f))
      (S p (RationalQuarterLift.lift (phaseSize k m) z).2 (eta p k m f)) := by
    rw [coord_as_detail]
    unfold RationalQuarterLift.lift eta StarCompression.transfer
    rw [omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul]
    have h : ((phaseSize k m*ofQ z.2)*(-𝟙))*nrm k m = ofQ (coeff k m*z.2) := by
      rw [mul_assoc (phaseSize k m*ofQ z.2),neg_mul,one_mul,mul_neg,mul_right_comm (phaseSize k m),phase_product k m hkm,neg_mul,neg_neg,ofQ_mul]
    rw [h]

theorem eta_pair (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (f : (J k) → F) :
    B p (V p k f) (eta p k m f) = 𝟘 ∧ B p (eta p k m f) (eta p k m f) = B p (V p k f) (V p k f) := by
    constructor
    · unfold eta StarCompression.transfer
      rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
        StarCompression.detail_cross p k m (TreeN.le_of_lt hkm),mul_zero,mul_zero]
    · unfold eta
      rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
        StarCompression.transfer_isometry p k m hkm,neg_mul,one_mul,neg_mul,one_mul,neg_neg]

theorem plane_dist (p : N) (x y : H p) (hxy : B p x y = 𝟘) (hn : B p y y = B p x x) (r t : F) :
    r73HaarSqDist p (A p (S p r x) (S p t y)) y = (r*r+(t+-𝟙)*(t+-𝟙))*B p x x := by
    unfold r73HaarSqDist
    rw [← omegaHaarCompletion_pair_self]
    repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_add_left] |
      rw [omegaHaarCompletion_pair_scale_right] | rw [omegaHaarCompletion_pair_scale_left] |
      rw [omegaHaarCompletion_pair_difference_right] | rw [omegaHaarCompletion_pair_difference_left]
    have hyx : B p y x = 𝟘 := by rw [omegaHaarCompletion_pair_comm,hxy]
    simp only [hxy,hyx,hn,mul_zero,zero_add,add_zero,neg_zero]
    let R := PE.var o
    let T := PE.var TreeN.one
    let VV := PE.var TreeN.two
    have hc : polyCheck (R*(R*VV)+T*(T*VV + -VV) + -(T*VV + -VV))
      ((R*R+(T+-PE.one)*(T+-PE.one))*VV) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [r,t,B p x x]) hc

theorem quarter_on_plane (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (f : (J k) → F)
    (hwidth : AdjacentEvenQuarter.eight (u k m) ≤ 𝟙) :
    let n := s (RationalQuarterCrossing.quarterIndex (cosine k m))
    r73HaarSqDist p (UnaryPath.iterate (ActualEvenMode.doubleStep p k m) n (V p k f)) (eta p k m f) ≤
      ofQ (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.eight (u k m)))) * B p (V p k f) (V p k f) := by
    dsimp only
    obtain ⟨hu,hv⟩ := StarCompression.strict_gain k m hkm
    rw [ActualEvenMode.orbit_bind p k m (TreeN.le_of_lt hkm),coord_lift p k m hkm,
      RationalQuarterLift.lift_orbit _ _ (phase_square k m hkm)]
    obtain ⟨hxy,hn⟩ := eta_pair p k m hkm f
    rw [plane_dist p _ _ hxy hn]
    rw [mul_comm _ (B p (V p k f) (V p k f)),mul_comm _ (B p (V p k f) (V p k f))]
    exact TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_pair_nonneg p _) (AdjacentEvenQuarter.even_quarter_bound
      (u k m) hu hv hwidth (phaseSize k m) (phase_square k m hkm) (phase_nonneg k m hkm hwidth))


theorem adjacent_width (k : TreeN) (hk : TreeN.PathLE TreeN.one k) :
    AdjacentEvenQuarter.eight (u k (s k)) ≤ 𝟙 := by
    have hp : (𝟘 : Q) < r249P k := TOField.natCast_pos (TreeN.zero_lt_succ _)
    have hp2 := TOField.mul_pos hp hp
    have h3 : (natCast (s (s TreeN.one)) : Q) ≤ r249P k :=
      TOField.natCast_le (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ hk))
    have hq : (𝟘 : Q) ≤ natCast (s (s TreeN.one)) := TOField.natCast_nonneg _
    have hsq := TOField.mul_le_mul hq h3 hq h3
    have h8 : AdjacentEvenQuarter.eight (𝟙 : Q) ≤ natCast (s (s TreeN.one))*natCast (s (s TreeN.one)) := by decide +kernel
    rw [ActualEvenMode.adjacent_gain]
    exact (AdjacentEvenQuarter.gain_bounds (r249P k) hp2 (TOField.le_trans h8 hsq)).2.2

theorem adjacent_quarter (p : N) (k : TreeN) (hk : TreeN.PathLE TreeN.one k) (f : (J k) → F) :
    let n := s (RationalQuarterCrossing.quarterIndex (cosine k (s k)))
    r73HaarSqDist p (UnaryPath.iterate (ActualEvenMode.doubleStep p k (s k)) n (V p k f)) (eta p k (s k) f) ≤
      ofQ (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.eight (AdjacentEvenQuarter.gain (r249P k))))) * B p (V p k f) (V p k f) := by
    have h := quarter_on_plane p k (s k) (TreeN.lt_succ_self k) f (adjacent_width k hk)
    rw [ActualEvenMode.adjacent_gain] at h
    exact h

end LocalStar.Rootless.ActualEvenDistance
