import OrbitClockObstruction
import Phase3_0212.CR1aefTrace
import Phase3_0263.NativePhaseMetric

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling CNNA.D2AnglePair CNNA.D2RadianNorm CNNA.D2RadianSymmetry
open CNNA.PaperEWaiting.RealAngle CNNA.PaperEWaiting.RealAngleModulus
namespace CNNA.ActualAdjacentClock

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "G" => r173RotationUnit
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "P" => TreeN.PathLT
local notation "B" => ffFoilAdjacentCoord
def tick (z : C) : F := pi * normalizedAngle z.1

def read (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (n : TreeN) : C :=
    ffFoilAdjacentRead p b c (omegaHaarCompletion_responseIterate p (r249Base p b)
      (r249Deep p b (s b) [c]) n (ffFoilAdjacentChart p b c z.1 z.2))

theorem read_formula (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (n : TreeN) :
    read p b c z n = M (r240Powers (B b) n) z :=
  ff_foil_adjacent_actual_read p b c n z.1 z.2

theorem read_unit (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : G z) (n : TreeN) : G (read p b c z n) := by
  rw [read_formula]
  apply r173Rotation_mul_unit _ _ _ hz
  induction n with
  | nil => exact r173Rotation_one_unit
  | cons d n ih =>
    cases d
    exact r173Rotation_mul_unit _ _ (c109_coord_unit b c) ih

theorem read_succ (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (n : TreeN) :
    read p b c z (s n) = M (B b) (read p b c z n) := by
  rw [read_formula,read_formula,r240_power_succ,r173Rotation_mul_assoc]

def increment (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (n : TreeN) : C :=
    relative (read p b c z n) (read p b c z (s n))

theorem increment_constant (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : G z) (n : TreeN) :
    increment p b c z n = B b := by
  unfold increment relative
  rw [read_succ, r173Rotation_mul_comm (B b) (read p b c z n)]
  exact undo _ _ (read_unit p b c z hz n)

theorem tick_positive (b : TreeN) (c : Child (r248Arity b)) : 𝟘 < tick (B b) := by
  have hB := unit_coord_bounds (B b) (c109_coord_unit b c)
  have hlow : -(𝟙 : F) ≤ (B b).1 := by
    have h := TreeR.neg_le_neg hB.2.1
    rwa [neg_neg] at h
  have hLam := p3cy_adjacent_angle_strict b c
  change (𝟘 : QStar) < ffGapAdjacent b ∧ ffGapAdjacent b < 𝟙 at hLam
  have hhigh : (B b).1 < 𝟙 := by
    rw [c109_coord_first,← ofQ_one]
    apply ofQ_lt_ofQ
    unfold c109FirstCoord
    rw [right_distrib,one_mul]
    have hp := TOField.add_lt_add_right (ffGapAdjacent b) hLam.2
    have hq := TOField.add_lt_add_left 𝟙 hLam.2
    have hr := TOField.lt_trans hp hq
    have h := TOField.add_lt_add_right (-𝟙) hr
    rw [show (𝟙:QStar)+𝟙 + -𝟙 = 𝟙 from by rw [add_assoc,add_neg_cancel,add_zero]] at h
    exact h
  have ho : -(𝟙:F)≤𝟙 := by
    have hh := TreeR.neg_le_neg (TreeR.le_of_lt (TreeR.zero_lt_one (K:=QStar)))
    rw [neg_zero] at hh
    exact TreeR.le_trans hh (TreeR.le_of_lt TreeR.zero_lt_one)
  have h := real_angle_strict (B b).1 𝟙 ⟨hlow,hB.1⟩ ⟨ho,TreeR.le_refl _⟩ hhigh
  exact TreeR.mul_pos pi_pos (TreeR.lt_of_le_of_lt (normalizedAngle_range 𝟙).1 h)

def elapsed (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) : TreeN → F
  | [] => 𝟘
  | _::n => elapsed p b c z n + tick (increment p b c z n)

theorem elapsed_succ (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : G z) (n : TreeN) :
    elapsed p b c z (s n) = elapsed p b c z n + tick (B b) := by
  change elapsed p b c z n + tick (increment p b c z n) = _
  rw [increment_constant p b c z hz]

theorem elapsed_formula (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : G z) (n : TreeN) :
    elapsed p b c z n = CNNA.NativePhaseMetric.count n * tick (B b) := by
  induction n with
  | nil =>
    change 𝟘 = CNNA.NativePhaseMetric.count o * tick (B b)
    rw [CNNA.NativePhaseMetric.count_zero,zero_mul]
  | cons d n ih =>
    cases d
    change elapsed p b c z (s n) = CNNA.NativePhaseMetric.count (s n) * tick (B b)
    rw [elapsed_succ p b c z hz,ih,CNNA.NativePhaseMetric.count_succ,right_distrib,one_mul,add_comm]

theorem elapsed_add (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : G z) (m n : TreeN) :
    elapsed p b c z (m+n) = elapsed p b c z m + elapsed p b c z n := by
  rw [elapsed_formula p b c z hz,elapsed_formula p b c z hz,elapsed_formula p b c z hz]
  unfold CNNA.NativePhaseMetric.count
  rw [natCast_add,ofQ_add,right_distrib]

theorem elapsed_nonnegative (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : G z) (n : TreeN) :
    𝟘 ≤ elapsed p b c z n := by
  induction n with
  | nil => exact TreeR.le_refl _
  | cons d n ih =>
    cases d
    change 𝟘 ≤ elapsed p b c z (s n)
    rw [elapsed_succ p b c z hz]
    exact c109_add_nonneg ih (TreeR.le_of_lt (tick_positive b c))

theorem elapsed_strict (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : G z) {m n : TreeN}
    (h : P m n) : elapsed p b c z m < elapsed p b c z n := by
  obtain ⟨k,hk⟩ := TreeN.exists_of_lt h
  rw [hk, elapsed_add p b c z hz, elapsed_succ p b c z hz]
  have hp := TreeR.add_le_add_right (tick (B b)) (elapsed_nonnegative p b c z hz k)
  rw [zero_add] at hp
  have hpos := TreeR.lt_of_lt_of_le (tick_positive b c) hp
  have hh := TreeR.add_lt_add_right (elapsed p b c z m) hpos
  rwa [zero_add, add_comm (elapsed p b c z k + tick (B b))] at hh

theorem read_gap (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : G z) (m k : TreeN) :
    relative (read p b c z m) (read p b c z (m+k)) = r240Powers (B b) k := by
  have h : read p b c z (m+k) = M (read p b c z m) (r240Powers (B b) k) := by
    rw [read_formula,read_formula,CNNA.NativePhaseMetric.power_add,r173Rotation_mul_assoc,r173Rotation_mul_comm (r240Powers (B b) k) z,← r173Rotation_mul_assoc]
  unfold relative
  rw [h]
  exact undo _ _ (read_unit p b c z hz m)

theorem read_ne_of_lt (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : G z) {m n : TreeN} (h : P m n) :
    read p b c z m ≠ read p b c z n := by
  obtain ⟨k,hk⟩ := TreeN.exists_of_lt h
  intro he
  have hg := read_gap p b c z hz m (s k)
  rw [← hk,← he] at hg
  unfold relative at hg
  rw [r173Rotation_mul_comm (r173RotationInv _) _,r173Rotation_mul_inv _ (read_unit p b c z hz m)] at hg
  exact cr1aef_no_positive_return b k (congrArg Prod.fst hg.symm)

theorem read_injective (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (hz : G z) {m n : TreeN}
    (h : read p b c z m = read p b c z n) : m=n := by
  cases TreeN.compare m n with
  | lt hlt => exact False.elim (read_ne_of_lt p b c z hz hlt h)
  | eq he => exact he
  | gt hgt => exact False.elim (read_ne_of_lt p b c z hz hgt h.symm)

theorem read_norm (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (n : TreeN) :
    r173RotationNorm (read p b c z n) = r173RotationNorm z := by
  rw [read_formula,r173Rotation_norm_mul]
  have h : G (r240Powers (B b) n) := by
    induction n with
    | nil => exact r173Rotation_one_unit
    | cons d n ih =>
      cases d
      exact r173Rotation_mul_unit _ _ (c109_coord_unit b c) ih
  rw [show r173RotationNorm (r240Powers (B b) n)=𝟙 from h,one_mul]

theorem conjugate_product (z : C) : M (r173RotationInv z) z = (r173RotationNorm z,𝟘) := by
  apply Prod.ext
  · change z.1*z.1 + -((-z.2)*z.2) = z.1*z.1+z.2*z.2
    rw [neg_mul,neg_neg]
  · change (-z.2)*z.1+z.1*z.2=𝟘
    rw [neg_mul,mul_comm z.2 z.1,neg_add_cancel]

theorem raw_increment (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b)) (z : C) (n : TreeN) :
    increment p b c z n = CNNA.NativePhaseMetric.scale (r173RotationNorm z) (B b) := by
  unfold increment relative
  rw [read_succ, r173Rotation_mul_comm (B b) (read p b c z n),← r173Rotation_mul_assoc,conjugate_product,read_norm]
  apply Prod.ext
  · change r173RotationNorm z*(B b).1 + -(𝟘*(B b).2) = r173RotationNorm z*(B b).1
    rw [zero_mul,neg_zero,add_zero]
  · change 𝟘*(B b).1+r173RotationNorm z*(B b).2 = r173RotationNorm z*(B b).2
    rw [zero_mul,zero_add]

theorem raw_increment_identifies (p : OmegaNode o) (b : TreeN) (c : Child (r248Arity b))
    (z w : C) (n : TreeN) (hp : 𝟘<r173RotationNorm z)
    (h : increment p b c z n = CNNA.NativePhaseMetric.scale (r173RotationNorm z) w) : w=B b := by
  rw [raw_increment] at h
  apply Prod.ext
  · exact TreeR.mul_left_cancel_of_apart (Or.inr hp) (congrArg Prod.fst h.symm)
  · exact TreeR.mul_left_cancel_of_apart (Or.inr hp) (congrArg Prod.snd h.symm)

theorem binary_read (p : OmegaNode o) (c : Child (r248Arity o)) (n : TreeN) :
    read p o c r173RotationOne n = CNNA.OrbitClockObstruction.actualRead p c n := rfl

theorem binary_main_angle_decreases_but_elapsed_increases (p : OmegaNode o) (c : Child (r248Arity o)) :
    normalizedAngle (read p o c r173RotationOne (s (s o))).1 < normalizedAngle (read p o c r173RotationOne (s o)).1 ∧
      elapsed p o c r173RotationOne (s o) < elapsed p o c r173RotationOne (s (s o)) := by
  constructor
  · rw [binary_read,binary_read,CNNA.OrbitClockObstruction.actual_read,CNNA.OrbitClockObstruction.actual_read]
    exact CNNA.OrbitClockObstruction.principal_angle_decreases c
  · exact elapsed_strict p o c r173RotationOne r173Rotation_one_unit (TreeN.lt_succ_self _)

theorem relative_width_clock (p : OmegaNode o) (b d : TreeN) (c : Child (r248Arity b)) (e : Child (r248Arity d))
    (z : C) (hz : G z) (n : TreeN) :
    ffFoilAdjacentTransport p b d c e (ffFoilAdjacentChart p b c z.1 z.2) = ffFoilAdjacentChart p d e z.1 z.2 ∧
      tick (B d) * elapsed p b c z n = tick (B b) * elapsed p d e z n := by
  refine ⟨ff_foil_adjacent_transport_chart p b d c e z.1 z.2,?_⟩
  rw [elapsed_formula p b c z hz,elapsed_formula p d e z hz]
  calc
    tick (B d) * (CNNA.NativePhaseMetric.count n * tick (B b)) =
        CNNA.NativePhaseMetric.count n * (tick (B d) * tick (B b)) := mul_left_comm _ _ _
    _ = CNNA.NativePhaseMetric.count n * (tick (B b) * tick (B d)) := by rw [mul_comm (tick (B d))]
    _ = tick (B b) * (CNNA.NativePhaseMetric.count n * tick (B d)) := (mul_left_comm _ _ _).symm

end CNNA.ActualAdjacentClock
