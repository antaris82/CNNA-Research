import Phase3_0271.DotTrainBounds
import Phase3_0271.FiniteBench
import Phase3_0271.TrainTail
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperEActivation
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperEPrototype
open CNNA.PaperETrain CNNA.PaperEFront CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling CNNA.DotDetectorPairTap CNNA.PaperESpace CNNA.PaperECapture
namespace CNNA.DotActiveDetector
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "two" => TreeN.two
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Z" => TreeZ.ofN
local notation "U" => r173RotationOne
local notation "D" => ffDRPRecordCoordinates
local notation "g" => apparatus
local notation "P" => CNNA.PaperEActivation.price
local notation "L" => TreeN.PathLE
local notation "ideal" => CNNA.PaperEPrototype.ideal

theorem captured_backlog (p : N) (c : Site) (g' : FFLateralSite) (K eps : F)
    {n a : TreeN} {W : H p → H p} {z : TreeZ} {i : Bool}
    (hc : Captures p c ideal n W z i a) (hk : 𝟘 ≤ K) (he : 𝟘 ≤ eps)
    (hgain : 𝟙 ≤ K*eps) (t r : TreeN) :
    let b := travel (step p c g' W K) (start p g' (launchAt p c ideal n z) (t+r)) t
    let y := bank p c i b.wire o t
    𝟘 ≤ y + -(P*mass p g' (b.used i)) ∧ y + -(P*mass p g' (b.used i)) ≤ P+eps := by
  rw [realization]
  change 𝟘 ≤ backlog p g' P K (CNNA.PaperEActivation.drive p c W (launchAt p c ideal n z) i) t ∧
    backlog p g' P K (CNNA.PaperEActivation.drive p c W (launchAt p c ideal n z) i) t ≤ P+eps
  have hy : CNNA.PaperEActivation.drive p c W (launchAt p c ideal n z) i = integrate p ideal n i a :=
    funext (current_bank hc)
  rw [hy]
  exact bounded_backlog p g' P K eps _ (TreeR.le_of_lt price_pos) hk he hgain rfl
    (fun t => ⟨(input_bound p n t i a).1,TreeR.le_of_lt (input_bound p n t i a).2⟩) t

theorem captured_no_complete_at_unit_gain (p : N) (c : Site) (g' : FFLateralSite) (K : F)
    {n a : TreeN} {W : H p → H p} {z : TreeZ} {i : Bool}
    (hc : Captures p c ideal n W z i a) (hk : 𝟘 < K) (hgain : K*P = 𝟙)
    {t r : TreeN} (ht : L (s t) r) :
    lamp p g' (atRound p c g' W K (launchAt p c ideal n z) r i t) < 𝟙 := by
  rw [front p c g' W K _ i ht]
  have hy : CNNA.PaperEActivation.drive p c W (launchAt p c ideal n z) i = integrate p ideal n i a :=
    funext (current_bank hc)
  rw [hy]
  exact no_complete_at_unit_gain p g' P K _ (TreeR.le_of_lt price_pos) hk hgain rfl
    (fun t => input_bound p n t i a) t

theorem captured_unit_backlog (p : N) (c : Site) (g' : FFLateralSite) (K : F)
    {n a : TreeN} {W : H p → H p} {z : TreeZ} {i : Bool}
    (hc : Captures p c ideal n W z i a) (hk : 𝟘 ≤ K)
    (hgain : K*P = 𝟙) (t r : TreeN) :
    let b := travel (step p c g' W K) (start p g' (launchAt p c ideal n z) (t+r)) t
    let y := bank p c i b.wire o t
    𝟘 ≤ y + -(P*mass p g' (b.used i)) ∧ y + -(P*mass p g' (b.used i)) ≤ P := by
  rw [realization]
  change 𝟘 ≤ backlog p g' P K (CNNA.PaperEActivation.drive p c W (launchAt p c ideal n z) i) t ∧
    backlog p g' P K (CNNA.PaperEActivation.drive p c W (launchAt p c ideal n z) i) t ≤ P
  have hy : CNNA.PaperEActivation.drive p c W (launchAt p c ideal n z) i = integrate p ideal n i a :=
    funext (current_bank hc)
  rw [hy]
  exact unit_backlog p g' P K _ (TreeR.le_of_lt price_pos) hk hgain rfl
    (fun t => ⟨(input_bound p n t i a).1,TreeR.le_of_lt (input_bound p n t i a).2⟩) t

theorem total_unit_gain (p : N) (c : Site) (g' : FFLateralSite) (K : F)
    {n a b : TreeN} {W : H p → H p} {z : TreeZ}
    (hA : Captures p c ideal n W z false a) (hB : Captures p c ideal n W z true b)
    (hk : 𝟘 ≤ K) (hgain : K*P = 𝟙) (t r : TreeN)
    (ha : L (tick n+a) t) (hb : L (tick n+b) t) :
    let v := travel (step p c g' W K) (start p g' (launchAt p c ideal n z) (t+r)) t
    let M := mass p g' (v.used false) + mass p g' (v.used true)
    𝟘 ≤ P*((TreeR.natR n : F) + -M) ∧ P*((TreeR.natR n : F) + -M) ≤ P+P := by
  let v := travel (step p c g' W K) (start p g' (launchAt p c ideal n z) (t+r)) t
  let m := mass p g' (v.used false)
  let l := mass p g' (v.used true)
  let A := bank p c false v.wire o t
  let B := bank p c true v.wire o t
  have h₁ : 𝟘 ≤ A + -(P*m) ∧ A + -(P*m) ≤ P :=
    captured_unit_backlog p c g' K hA hk hgain t r
  have h₂ : 𝟘 ≤ B + -(P*l) ∧ B + -(P*l) ≤ P :=
    captured_unit_backlog p c g' K hB hk hgain t r
  have hsum : A+B = (TreeR.natR n : F)*P := by
    have hh : v.wire = travel W (launchAt p c ideal n z) t := by
      unfold v
      rw [realization]
      rfl
    unfold A B
    rw [hh,final_bank hA ha,final_bank hB hb,complete,CNNA.PaperETrain.total,ideal_unit,mul_one]
    rfl
  change 𝟘 ≤ P*((TreeR.natR n : F) + -(m+l)) ∧ P*((TreeR.natR n : F) + -(m+l)) ≤ P+P
  have he : (A+ -(P*m))+(B+ -(P*l)) = P*((TreeR.natR n : F) + -(m+l)) := by
    rw [add_add_add_comm,hsum,← neg_add,← left_distrib,mul_comm (TreeR.natR n : F) P,
      ← mul_neg,← left_distrib]
  have h := TreeR.add_le_add h₁.1 h₂.1
  rw [zero_add,he] at h
  have h' := TreeR.add_le_add h₁.2 h₂.2
  rw [he] at h'
  exact ⟨h,h'⟩

def NoFull (p : N) (c : Site) (g' : FFLateralSite) (W : H p → H p)
    (n : TreeN) (z : TreeZ) : Prop :=
  ∀ (i : Bool) (t l : TreeN), L (s t) l →
    lamp p g' (atRound p c g' W unitK (launchAt p c ideal n z) l i t) < 𝟙

theorem no_full_either_setting {p : N} {c : Site} {T R : H p → H p}
    (hh : Native p c U U T R) (g' : FFLateralSite) (n m d : TreeN) :
    let r := m+d
    let V := recordStep p c T (Z r) (-Z r)
    NoFull p c g' V n 𝟘 ∧ NoFull p c g' V n (-Z d) := by
  obtain ⟨hA,hB,hC,hD⟩ := capture_switch hh ideal n m d
  constructor
  · intro i t l ht
    cases i
    · exact captured_no_complete_at_unit_gain p c g' unitK hA unitK_valid.1 unitK_valid.2 ht
    · exact captured_no_complete_at_unit_gain p c g' unitK hB unitK_valid.1 unitK_valid.2 ht
  · intro i t l ht
    cases i
    · exact captured_no_complete_at_unit_gain p c g' unitK hC unitK_valid.1 unitK_valid.2 ht
    · exact captured_no_complete_at_unit_gain p c g' unitK hD unitK_valid.1 unitK_valid.2 ht

theorem captured_all_fractional (p : N) (c : Site) (g' : FFLateralSite)
    {n a : TreeN} {W : H p → H p} {z : TreeZ} {i : Bool}
    (hc : Captures p c ideal n W z i a) (t r : TreeN) :
    let b := travel (step p c g' W unitK) (start p g' (launchAt p c ideal n z) (t+r)) t
    ∀ v ∈ b.used i, lamp p g' v < 𝟙 := by
  rw [realization]
  change ∀ v ∈ walk p g' P unitK (CNNA.PaperEActivation.drive p c W (launchAt p c ideal n z) i) t,
    lamp p g' v < 𝟙
  have hy : CNNA.PaperEActivation.drive p c W (launchAt p c ideal n z) i = integrate p ideal n i a :=
    funext (current_bank hc)
  rw [hy]
  exact unit_tape_no_complete p g' P unitK _ (TreeR.le_of_lt price_pos) unitK_valid.1 unitK_valid.2 rfl
    (fun t => input_bound p n t i a) t

end CNNA.DotActiveDetector
