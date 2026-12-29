import AngleRadianCost
import Phase3_0271.LagOrient

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.D2AnglePair CNNA.D2AngleGlobal CNNA.D2AngleDyadic CNNA.D2AngleNames
open CNNA.D2AngleRefinement CNNA.D2AngleLimit CNNA.D2Radian CNNA.D2RadianPower CNNA.D2RadianLimit CNNA.D2RadianSymmetry CNNA.D2RadianNorm CNNA.D2RadianCost
open CNNA.JointStep CNNA.SixArmBudget CNNA.HeldTurns CNNA.HeldBudget CNNA.PaperFNativeSampling LocalStar.SComplex
open CNNA.PaperEWaiting.RealAngle CNNA.SeriesD2Arc CNNA.SeriesD2ArcCost CNNA.SeriesD2Scale
open CNNA.PaperFNativeBinary CNNA.PaperELagCoding

namespace CNNA.D2PhaseOrbitOrientation
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "N" => CSeq QStar × CSeq QStar
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => TreeN.PathLT
local notation "num" => (TreeR.natR : TreeN → F)
local notation "gd" => D2AngleGlobal.ground
local notation "S" => r162SqrtSevenReal

def direction (k : TreeN) : Bool :=
  @decide (𝟘 < CNNA.PaperELagCoding.ordinate k) (TOField.decLT _ _)

theorem direction_iff (k : TreeN) : direction k = true ↔
    𝟘 < CNNA.PaperELagCoding.ordinate k :=
  CNNA.PaperELag.orientation k

def endpoint (k : TreeN) : C := phasePoint (phaseOrbit k)

def endpointName (k : TreeN) : N :=
  (constSeq (phaseOrbit k).1,mulSeq (constSeq (phaseOrbit k).2) r162SqrtSevenCSeq)

theorem endpoint_val (k : TreeN) : value (endpointName k)=endpoint k := rfl

theorem endpoint_unit (c : Child (r248Arity o)) (k : TreeN) : G (endpoint k) :=
  phase_unit c k

theorem endpoint_actual (p : OmegaNode o) (c : Child (r248Arity o)) (k : TreeN) :
    ffFoilAdjacentRead p o c (omegaHaarCompletion_responseIterate p (r249Base p o)
      (r249Deep p o (s o) [c]) k (ffFoilAdjacentChart p o c 𝟙 𝟘)) = endpoint k :=
  phase_actual_read p c k

theorem direction_compatible (k : TreeN) : 𝟘 ≤ gd (direction k) (endpoint k) (s o) := by
  unfold D2AngleGlobal.ground
  rw [ref_one]
  unfold endpoint phasePoint
  cases h : direction k with
  | true =>
    change 𝟘 ≤ ofQ (CNNA.PaperELagCoding.ordinate k)*S
    have hp : 𝟘 < CNNA.PaperELagCoding.ordinate k := (direction_iff k).mp h
    have hq := TreeR.ofQ_le_ofQ (TOField.le_of_lt hp)
    rw [ofQ_zero] at hq
    exact r84C_mul_nonneg hq (TreeR.le_of_lt r162SqrtSevenReal_pos)
  | false =>
    change 𝟘 ≤ -(ofQ (CNNA.PaperELagCoding.ordinate k)*S)
    have hn : ¬ (𝟘 < CNNA.PaperELagCoding.ordinate k) := by
      intro hp
      have ht := (direction_iff k).mpr hp
      rw [h] at ht
      exact Bool.noConfusion ht
    have hq := TreeR.ofQ_le_ofQ (TOField.le_of_not_lt hn)
    rw [ofQ_zero] at hq
    have hqn := TreeR.neg_le_neg hq
    rw [neg_zero] at hqn
    rw [← neg_mul]
    exact r84C_mul_nonneg hqn (TreeR.le_of_lt r162SqrtSevenReal_pos)

theorem name_unit (c : Child (r248Arity o)) (k : TreeN) : G (value (endpointName k)) := by
  rw [endpoint_val]
  exact endpoint_unit c k

theorem name_compatible (k : TreeN) : 𝟘 ≤ gd (direction k) (value (endpointName k)) (s o) := by
  rw [endpoint_val]
  exact direction_compatible k

theorem orbit_chord_attainment (c : Child (r248Arity o)) (k n : TreeN) (hn : P o n) :
    ∃ w : C, G w ∧ ref w n=endpoint k ∧
      ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v n=endpoint k →
        chordSum U (fun _ => w) n ≤ chordSum U v n :=
  signed_attainment_total (direction k) (endpoint k) n hn (endpoint_unit c k) (direction_compatible k)

theorem orbit_bank_attainment (c₀ : Child (r248Arity o)) (k n : TreeN) (hn : P o n)
    (p : OmegaNode o) (c : CNNA.SixArm.Site) (b : TreeN) (u x : C) (hu : G u) :
    ∃ w : C, G w ∧ ref w n=endpoint k ∧ ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v n=endpoint k →
          let t := turns u (fun _ => w)
          let a := turns u v
          CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x a n) n) =
            CNNA.SixArm.bank p c (CNNA.SixArm.path p c b u (prepare p c b u x t n) n) ∧
          inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n ≤
            inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x a n)) n ∧
          (cl104Beta b*cl104Beta b)*inputPrefix (CNNA.SixArm.inlet p c (prepare p c b u x t n)) n =
            (natR n*baseCost b+cl104A b*(natR n*((𝟙+𝟙) + -((𝟙+𝟙)*w.1))))*D x :=
  signed_bank_attainment_total (direction k) (endpoint k) n hn (endpoint_unit c₀ k) (direction_compatible k)
    p c b u x hu

theorem orbit_bogenmass (c : Child (r248Arity o)) (k : TreeN) :
    ConvergesTo (fun n => num n*D2Radian.ordinate (direction k)
      (rootLimit (direction k) (endpointName k) n (name_unit c k) (name_compatible k)))
      (pi*normalizedAngle (endpoint k).1) := by
  rw [← endpoint_val k]
  exact all_counts_bogenmass (direction k) (endpointName k) (name_unit c k) (name_compatible k)

theorem direction_strict (c : Child (r248Arity o)) (k : TreeN) :
    𝟘 < gd (direction (s k)) (endpoint (s k)) (s o) := by
  unfold D2AngleGlobal.ground
  rw [ref_one]
  unfold endpoint phasePoint
  cases h : direction (s k) with
  | true =>
    change 𝟘 < ofQ (CNNA.PaperELagCoding.ordinate (s k))*S
    have hp : 𝟘 < CNNA.PaperELagCoding.ordinate (s k) := (direction_iff (s k)).mp h
    have hq := TreeR.ofQ_lt_ofQ hp
    rw [ofQ_zero] at hq
    exact TreeR.mul_pos hq r162SqrtSevenReal_pos
  | false =>
    change 𝟘 < -(ofQ (CNNA.PaperELagCoding.ordinate (s k))*S)
    have hn : ¬ (𝟘 < CNNA.PaperELagCoding.ordinate (s k)) := by
      intro hp
      have ht := (direction_iff (s k)).mpr hp
      rw [h] at ht
      exact Bool.noConfusion ht
    have hle := TOField.le_of_not_lt hn
    have hzero : CNNA.PaperELagCoding.ordinate (s k) ≠ 𝟘 :=
      CNNA.PaperFNativeBinary.SeedInvariant.second_ne c k
    have hneg := TOField.lt_of_le_of_ne hle hzero
    have hpos := TOField.neg_lt_neg hneg
    rw [neg_zero] at hpos
    have hq := TreeR.ofQ_lt_ofQ hpos
    rw [ofQ_neg,ofQ_zero] at hq
    rw [← neg_mul]
    exact TreeR.mul_pos hq r162SqrtSevenReal_pos

theorem opposite_ground (i : Bool) (z : C) : gd (!i) z (s o) = -gd i z (s o) := by
  unfold D2AngleGlobal.ground
  cases i
  · change (ref z (s o)).2 = -(-(ref z (s o)).2)
    rw [neg_neg]
  · rfl

theorem direction_unique (c : Child (r248Arity o)) (k : TreeN) (i : Bool) :
    𝟘 ≤ gd i (endpoint (s k)) (s o) → i=direction (s k) := by
  intro hi
  have hnot : ¬ (i= !(direction (s k))) := by
    intro he
    rw [he,opposite_ground] at hi
    have hn := TreeR.neg_le_neg hi
    rw [neg_zero,neg_neg] at hn
    exact TreeR.not_lt_of_le hn (direction_strict c k)
  cases h : direction (s k) <;> cases i <;> first | rfl | exact False.elim (hnot (by rw [h]; rfl))

theorem orbit_cost_limit (c₀ : Child (r248Arity o)) (k : TreeN)
    (n : TreeN → TreeN) (hn : ∀ b, P o (n b))
    (u : C) (hu : G u) (τ h : F) (hi : h*τ=𝟙)
    (ht : ConvergesTo (fun b => EarlyInlet.scaledTime b (n b)) τ) :
    let θ := pi*normalizedAngle (endpoint k).1
    ∃ w : TreeN → C, (∀ b, G (w b) ∧ ref (w b) (n b)=endpoint k ∧
      ∀ v : TreeN → C, (∀ j, G (v j)) → desired U v (n b)=endpoint k →
        chordSum U (fun _ => w b) (n b) ≤ chordSum U v (n b)) ∧
      ConvergesTo (fun b => relativeCost u (w b) (n b) b)
        (ofQ (inv sixteenQ) * (τ * (oct * oct) + h*(θ*θ))) ∧
      ∀ (p : OmegaNode o) (c : CNNA.SixArm.Site) (x : C),
      ConvergesTo (fun b => cost p c b u x (turns u (fun _ => w b)) (n b))
        ((ofQ (inv sixteenQ) * (τ * (oct * oct) + h*(θ*θ)))*D x) := by
  rw [← endpoint_val k]
  exact attained_radian_limit (direction k) (endpointName k) (name_unit c₀ k)
    (name_compatible k) n hn u hu τ h hi ht

end CNNA.D2PhaseOrbitOrientation
