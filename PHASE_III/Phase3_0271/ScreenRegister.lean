import Phase3_0271.ScreenSeries
import Phase3_0270.RateRecovery

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.NullScreen CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open CNNA.PaperETemporal CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperEScreen

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "A" => Cliff.addV4
local notation "S" => Cliff.smulV4
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "num" => (TreeR.natR : TreeN → F)
local notation "O" => ffFoilAdjacentCoord o
local notation "G" => ffDRPRecordGain apparatus u
local notation "P" => NullPair.pair
local notation "T" => NullPair.rate
local notation "N" => OmegaNode o

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

theorem rotor_unit : r173RotationUnit O := c109_coord_unit o apparatus.out

def rotor := transverse O rotor_unit

def winding := inPlane (M O O) (r173Rotation_mul_unit _ _ rotor_unit rotor_unit)

variable (p : N) (q : C)

def state (k : TreeN) := point (recover p (journey p q k))

theorem native_step (k : TreeN) :
    move rotor ray ray (fixed_ray O rotor_unit) (state p q k) = state p q (s k) := by
  rw [state,state,read_journey,read_journey,turn_succ]
  exact screen_step O rotor_unit (turn q k)

def projection (L : Lorentz) (x : Screen ray) (a : C) :=
  pair (L.run ray) (NullScreen.map L ray x) (NullScreen.map L ray (point a))

theorem analyzer (L : Lorentz) (k n : TreeN) :
    let x := projection L (state p q k) (𝟙,𝟘)
    let y := projection L (state p q k) (𝟘,𝟙)
    P p q k n = (G*(x*x),G*(y*y)) ∧ T p q k n = G*(x*y) := by
  dsimp only [projection,state]
  rw [pair_map,pair_map,read_journey,pair_point,pair_point]
  simp only [mul_zero,mul_one,add_zero,zero_add]
  exact NullPair.coordinates p q k n

def total (q : C) := (G+G)*capacity q

def reading (k n : TreeN) : V := stokes (P p q k n).1 (P p q k n).2 (T p q k n)

theorem read_two (k n m : TreeN) :
    let b := (P p q (s k) m).2
    reading p q k n = stokes (P p q k n).1 (P p q k n).2
      (RateRecovery.infer (P p q k n) b) := by
  dsimp only
  rw [RateRecovery.infer_ok]
  rfl

theorem read_null (k n : TreeN) : metric (reading p q k n) (reading p q k n) = 𝟘 :=
  stokes_null _ _ _ (NullPair.saturated p q k n)

theorem read_total (k n : TreeN) : (reading p q k n).y1 = total q :=
  NullPair.conserved p q k n

theorem read_step (k n m : TreeN) :
    reading p q (s k) m = winding.run (reading p q k n) := by
  rw [reading,reading,(NullPair.coordinates p q (s k) m).1,(NullPair.coordinates p q (s k) m).2,
    (NullPair.coordinates p q k n).1,(NullPair.coordinates p q k n).2,turn_succ]
  exact stokes_step G (turn q k) O rotor_unit

theorem total_pos (hp : 𝟘 < capacity q) : 𝟘 < total q := by
  have hh := TreeR.add_lt_add_right G site_gain.2
  rw [zero_add] at hh
  exact TreeR.mul_pos (TreeR.lt_trans site_gain.2 hh) hp

theorem sine_pos : 𝟘 < O.2 := by
  have hh := TreeR.ofQ_lt_ofQ (show 𝟘 < quarterQ from eps_pos (s u))
  rw [ofQ_zero] at hh
  rw [binary_second apparatus.out]
  exact TreeR.mul_pos hh r162SqrtSevenReal_pos

theorem read_future (hp : 𝟘 < capacity q) (k n : TreeN) :
    ∃ L : Lorentz, L.run ray = reading p q k n :=
  reaches _ (read_null p q k n) (by rw [read_total]; exact total_pos q hp)

def chain (k : TreeN) (age : TreeN → TreeN) (i : TreeN) := reading p q (k+i) (age i)

theorem chain_step (k : TreeN) (age : TreeN → TreeN) (i : TreeN) :
    chain p q k age (s i) = planar (M O O) (chain p q k age i) := by
  rw [chain,chain,TreeN.add_succ,read_step]
  rfl

theorem chain_total (k : TreeN) (age : TreeN → TreeN) (n : TreeN) :
    (segment (chain p q k age) n).y1 = num n * total q ∧
    (segment (chain p q k age) n).y4 = 𝟘 := by
  have h := segment_components O _ (chain_step p q k age) n rfl
  rw [chain,read_total] at h
  exact h

theorem full_interval (k : TreeN) (age : TreeN → TreeN) (n : TreeN) (L : Lorentz) :
    let X := L.run (segment (chain p q k age) n)
    (O.2*O.2)*metric X X =
      ((num n*O.2)*(num n*O.2) + -((z n).2*(z n).2))*(total q*total q) := by
  dsimp only
  rw [L.preserve]
  have h0 : z o = r173RotationOne := phase_power apparatus.out o
  have h := segment_law O z h0 (advance apparatus.out) rotor_unit _
    (chain_step p q k age) n (phase_unit apparatus.out n) rfl
      (read_null p q (k+o) (age o))
  rw [chain,read_total] at h
  exact h

theorem read_gap (k n m : TreeN) (L : Lorentz) :
    let X := L.run (A (reading p q k n) (S (-𝟙) (reading p q (s k) m)))
    let d := O.2*total q * (O.2*total q)
    metric X X = -((d+d)+(d+d)) := by
  dsimp only
  rw [L.preserve,plus_minus _ _ (read_null p q k n) (read_null p q (s k) m),
    reading,reading,stokes_add,stokes_pair]
  have h := NullPair.joint_defect p q k n m
  unfold NullPair.defect at h
  rw [h]
  rfl

theorem spacelike (hp : 𝟘 < capacity q) (k n m : TreeN) (L : Lorentz) :
    let X := L.run (A (reading p q k n) (S (-𝟙) (reading p q (s k) m)))
    metric X X < 𝟘 := by
  dsimp only
  rw [read_gap]
  have double {x : F} (h : 𝟘 < x) : 𝟘 < x+x := by
    have hh := TreeR.add_lt_add_right x h
    rw [zero_add] at hh
    exact TreeR.lt_trans h hh
  have hp' := TreeR.mul_pos sine_pos (total_pos q hp)
  have hn := double (double (TreeR.mul_pos hp' hp'))
  have flip {x : F} (h : 𝟘 < x) : -x < 𝟘 := by
    have hh := TreeR.add_lt_add_right (-x) h
    rwa [zero_add,add_neg_cancel] at hh
  exact flip hn

theorem twice_sine : 𝟙 < O.2+O.2 := by
  have hp := TreeR.ofQ_lt_ofQ (show 𝟘 < halfQ from eps_pos u)
  rw [ofQ_zero] at hp
  have h := TreeR.mul_lt_mul_of_pos_left hp root_gt_two
  rw [left_distrib,mul_one,← ofQ_add,half_double,ofQ_one] at h
  rw [binary_second apparatus.out,← right_distrib,← ofQ_add,quarter_double]
  exact h

theorem norm_factor (n : TreeN) :
    let j := s (s n)
    𝟘 < (num j*O.2)*(num j*O.2) + -((z j).2*(z j).2) := by
  let j := s (s n)
  have low : 𝟙 < num j*O.2 := by
    have nonneg (i : TreeN) : 𝟘 ≤ num i := by
      induction i with
      | nil =>
        change (𝟘:F) ≤ num o
        rw [show num o = 𝟘 from ofQ_zero]
        exact TreeR.le_refl _
      | cons a i ih =>
        cases a
        change 𝟘 ≤ num (s i)
        rw [← TreeN.add_one,natR_add,natR_one]
        have h := TreeR.add_le_add ih (TreeR.le_of_lt TreeR.zero_lt_one)
        rwa [zero_add] at h
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt sine_pos) (nonneg n)
    rw [mul_zero,mul_comm] at h
    have r := TreeR.add_le_add_right (O.2+O.2) h
    rw [zero_add] at r
    rw [show j = s (s n) from rfl,← TreeN.add_one,← TreeN.add_one,
      natR_add,natR_add,natR_one,right_distrib,right_distrib,one_mul,add_assoc]
    exact TreeR.lt_of_lt_of_le twice_sine r
  have hn := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans TreeR.zero_lt_one low) low
  rw [mul_one] at hn
  have hu : (z j).1*(z j).1 + (z j).2*(z j).2 = 𝟙 := phase_unit apparatus.out j
  have ub := TreeR.add_le_add_right ((z j).2*(z j).2) (c109_mul_self_nonneg (z j).1)
  rw [zero_add,hu] at ub
  have h := TreeR.add_lt_add_right (-((z j).2*(z j).2))
    (TreeR.lt_of_le_of_lt ub (TreeR.lt_trans low hn))
  rwa [add_neg_cancel] at h

theorem timelike (hp : 𝟘 < capacity q) (k : TreeN) (age : TreeN → TreeN) (n : TreeN)
    (L : Lorentz) :
    let X := L.run (segment (chain p q k age) (s (s n)))
    𝟘 < metric X X := by
  dsimp only
  apply c109_pos_of_mul_pos (TreeR.mul_pos sine_pos sine_pos)
  rw [mul_comm,full_interval]
  exact TreeR.mul_pos (norm_factor n) (TreeR.mul_pos (total_pos q hp) (total_pos q hp))

end CNNA.PaperEScreen
