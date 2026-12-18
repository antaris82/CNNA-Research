import NativeEventWindowDraft
import NativeSiblingWordDraft
import NativeRotatingOutletDraft
import Phase3_0179.GenesisRegionalSeparation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFSibling CNNA.PaperFSiblingWord
open CNNA.PaperFOutletLimit CNNA.PaperFRotatingOutlet CNNA.PaperFEventWindow
open CNNA.PaperFNativeBinary
namespace CNNA.PaperFCoupledRead

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Ch" k => Child (r248Arity k)
local notation "T" => c106Cross
local notation "G" => cl104WitnessSite
local notation "K" => cl104WitnessChild
local notation "D" => ffRegionalSeparationSite
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale

theorem unit_reference (z : C) : T z U = z := by
  have he : r173RotationInv U = U := by
    change ((𝟙 : F),-(𝟘 : F)) = (𝟙,𝟘)
    rw [neg_zero]
  rw [c106Cross,he,r173Rotation_mul_one]

def measuredStep (p : N) {b : TreeN} (i j : Ch (s b)) (d : F) : C :=
  M (creal d) (actualCross p i j U U TreeN.one)

theorem calibrated_joint_step (p : N) {b : TreeN} (i j : Ch (s b)) (hij : i ≠ j) :
    ∃ d : F, measuredStep p i j d = siblingPhase (s b) ∧
      (∀ X Y, jointPair p (jointStep p G K (s b) (measuredStep p i j d) X)
        (jointStep p G K (s b) (measuredStep p i j d) Y) = jointPair p X Y) ∧
      ∀ z w n, fresh p G K (s b) (T z w) (measuredStep p i j d) n =
        M (creal (pulse (s b) n)) (M (creal d) (actualCross p i j z w n)) := by
  obtain ⟨d,hd⟩ := calibrated_orbit p i j hij
  have he : measuredStep p i j d = siblingPhase (s b) := by
    unfold measuredStep
    rw [hd,unit_reference,outletPhase,r240_power_one,r173Rotation_mul_comm U,r173Rotation_mul_one]
  refine ⟨d,he,?_,?_⟩
  · rw [he]
    exact joint_step_pair p G K cl104_witness_separate.1 _ _ (siblingPhase_unit _)
  · intro z w n
    rw [he,orbit_fresh p G K cl104_witness_separate.1 cl104_witness_separate.2,hd]

def linearPort (p : N) {b : TreeN} (i j : Ch (s b)) (d : F) (X : H p) : C :=
  M (creal d) (read p i j true X)

theorem port_add (p : N) {b : TreeN} (i j : Ch (s b)) (d : F) (X Y : H p) :
    linearPort p i j d (A p X Y) = cadd (linearPort p i j d X) (linearPort p i j d Y) := by
  unfold linearPort
  rw [← cmul_add]
  apply congrArg (M (creal d))
  unfold CNNA.PaperFSiblingWord.read cadd c106Add
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,left_distrib]

theorem port_scale (p : N) {b : TreeN} (i j : Ch (s b)) (d t : F) (X : H p) :
    linearPort p i j d (S p t X) = M (creal t) (linearPort p i j d X) := by
  unfold linearPort
  rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (creal t),r173Rotation_mul_assoc]
  apply congrArg (M (creal d))
  rw [creal_scale]
  unfold CNNA.PaperFSiblingWord.read r179ComplexScale
  rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
    ← mul_assoc,mul_comm (normFactor _ _),mul_assoc]

theorem fixed_reference_interface (p : N) {b : TreeN} (i j : Ch (s b)) (hij : i ≠ j) :
    ∃ d e : F, measuredStep p i j e = siblingPhase (s b) ∧
      ∀ z, linearPort p i j d (superposition p i j z U) = z ∧
        ∀ n, fresh p G K (s b) (linearPort p i j d (superposition p i j z U))
          (measuredStep p i j e) n =
          M (creal (pulse (s b) n)) (M (creal e) (actualCross p i j z U n)) := by
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr (gain_pos p i j hij true))
  obtain ⟨e,he,_,hf⟩ := calibrated_joint_step p i j hij
  refine ⟨d,e,he,?_⟩
  intro z
  have hport : linearPort p i j d (superposition p i j z U) = z := by
    rw [linearPort,(read_superposition p i j hij z U).1,← r173Rotation_mul_assoc,
      ← creal_mul,mul_comm d,hd]
    change M U z = z
    rw [r173Rotation_mul_comm U,r173Rotation_mul_one]
  refine ⟨hport,?_⟩
  intro n
  have ht := hf z U n
  rw [unit_reference] at ht
  rw [hport]
  exact ht

def readout (p : N) (b : TreeN) (x : C) (side : Bool) (n : TreeN) : F :=
  simultaneousRead p G D o ffRegionalSeparationSite.arity ffRegionalSeparationSite.out side (orbit p G K b x (siblingPhase b) n) n

theorem readout_sums (p : N) (b : TreeN) (x : C) (hx : r173RotationUnit x) :
    readout p b x false = leftSum b x (siblingPhase b) ∧
    readout p b x true = rightSum b x (siblingPhase b) := by
  have he := recorded_energy p G K cl104_witness_separate.1 cl104_witness_separate.2 D rfl o ffRegionalSeparationSite.arity ffRegionalSeparationSite.out b x (siblingPhase b) hx (siblingPhase_unit b)
  constructor
  · funext n
    unfold readout
    rw [simultaneous_prefix p G K cl104_witness_separate.1]
    exact sumRL_congr _ (fun j _ => (he j).1)
  · funext n
    unfold readout
    rw [simultaneous_prefix p G K cl104_witness_separate.1]
    exact sumRL_congr _ (fun j _ => (he j).2)

theorem readout_quarter_turn (p : N) (b : TreeN) :
    readout p b quadrature false = readout p b U true ∧
    readout p b quadrature true = readout p b U false := by
  have he := same_step_axis_swap p G K cl104_witness_separate.1 cl104_witness_separate.2 D rfl o ffRegionalSeparationSite.arity ffRegionalSeparationSite.out b (siblingPhase b) (siblingPhase_unit b)
  constructor
  · funext n
    unfold readout
    rw [simultaneous_prefix p G K cl104_witness_separate.1,simultaneous_prefix p G K cl104_witness_separate.1]
    exact sumRL_congr _ (fun j _ => (he j).1)
  · funext n
    unfold readout
    rw [simultaneous_prefix p G K cl104_witness_separate.1,simultaneous_prefix p G K cl104_witness_separate.1]
    exact sumRL_congr _ (fun j _ => (he j).2)

theorem first_record_agreement (p : N) (b : TreeN) (side : Bool) :
    readout p b U side TreeN.one = readout p b quadrature side TreeN.one := by
  have he : readout p b U false TreeN.one = readout p b U true TreeN.one := by
    rw [(readout_sums p b U r173Rotation_one_unit).1,(readout_sums p b U r173Rotation_one_unit).2]
    have h₃ : outletPhase U (siblingPhase b) o = U := r173Rotation_mul_one U
    change outletMass _ o * responseWeight (outletPhase U (siblingPhase b) o) + 𝟘 =
      outletMass _ o * complementaryWeight (outletPhase U (siblingPhase b) o) + 𝟘
    rw [h₃,responseWeight,complementaryWeight,csq,r173Rotation_mul_one]
    change _ = _*((𝟙 + -(𝟘 : F))*c109Half) + 𝟘
    rw [neg_zero]
    rfl
  cases side
  · rw [(readout_quarter_turn p b).1,he]
  · rw [(readout_quarter_turn p b).2,he]

theorem readout_limits (p : N) (n : TreeN → TreeN) (hn : LongWindow n) :
    ConvergesTo (fun b => readout p b U false (n b)) (ofQ (halfQ + fifthQ)) ∧
    ConvergesTo (fun b => readout p b U true (n b)) (ofQ (quarterQ + quarterQ*fifthQ)) := by
  have hl : (fun b => readout p b U false (n b)) = fun b => left b (n b) :=
    funext (fun b => congrFun (readout_sums p b U r173Rotation_one_unit).1 (n b))
  have hr : (fun b => readout p b U true (n b)) = fun b => right b (n b) :=
    funext (fun b => congrFun (readout_sums p b U r173Rotation_one_unit).2 (n b))
  rw [hl,hr]
  exact actual_register_limits n hn

theorem same_step_opposite_sides (p : N) :
    ∃ B, ∀ b, TreeN.PathLE B b →
      (∀ side, readout p b U side TreeN.one = readout p b quadrature side TreeN.one) ∧
      (Reached (readout p b U false) c109Half ∧ ¬ Reached (readout p b U true) c109Half) ∧
      (¬ Reached (readout p b quadrature false) c109Half ∧ Reached (readout p b quadrature true) c109Half) := by
  obtain ⟨B,hB⟩ := three_threshold_regimes cubicWindow cubic_long_window
  refine ⟨B,?_⟩
  intro b hb
  refine ⟨first_record_agreement p b,?_⟩
  rw [(readout_quarter_turn p b).1,(readout_quarter_turn p b).2,
    (readout_sums p b U r173Rotation_one_unit).1,(readout_sums p b U r173Rotation_one_unit).2]
  have hh := (hB b hb).2.1
  exact ⟨hh,hh.2,hh.1⟩

end CNNA.PaperFCoupledRead
