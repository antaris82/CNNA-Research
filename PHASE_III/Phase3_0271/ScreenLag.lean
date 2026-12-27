import Phase3_0271.ScreenCone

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
local notation "num" => (TreeR.natR : TreeN → F)
local notation "O" => ffFoilAdjacentCoord o
local notation "N" => OmegaNode o

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

private theorem dot_turn (a b : C) :
    a.1*(M b a).1+a.2*(M b a).2 = b.1*D a := by
  let x := PE.var o
  let y := PE.var TreeN.one
  let c := PE.var TreeN.two
  let d := PE.var (s TreeN.two)
  exact polyCheck_sound (lookup [a.1,a.2,b.1,b.2]) (show polyCheck
    (x*(c*x + -(d*y))+y*(d*x+c*y)) (c*(x*x+y*y)) = true from by decide +kernel)

theorem null_correlation (b : C) (x : V) (hb : r173RotationUnit b)
    (hx : x.y4 = 𝟘) (hn : metric x x = 𝟘) :
    metric x (planar (M b b) x) = (b.2*b.2+b.2*b.2)*(x.y1*x.y1) := by
  rw [space_interval _ hx] at hn
  have he : 𝟙 + -(M b b).1 = b.2*b.2+b.2*b.2 := by
    change 𝟙 + -(b.1*b.1 + -(b.2*b.2)) = _
    rw [← hb,r173RotationNorm,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]
  rw [formula,hx,zero_mul,neg_zero,add_zero,add_assoc,← neg_add]
  change x.y1*x.y1 + -((side x).1*(M (M b b) (side x)).1+
    (side x).2*(M (M b b) (side x)).2) = _
  rw [dot_turn,← eq_of_add_neg_eq_zero hn,← he,right_distrib,neg_mul,one_mul]

private theorem sine_square (t : TreeN) : 𝟘 < (z (s t)).2*(z (s t)).2 := by
  let b := (phaseOrbit (s t)).2
  have hn : b ≠ 𝟘 := second_ne apparatus.out t
  have h : 𝟘 < b*b := by
    rcases TOField.le_total 𝟘 b with ha|ha
    · have hp := TOField.lt_of_le_of_ne ha (fun e => hn e.symm)
      exact TOField.mul_pos hp hp
    · have hp := TOField.add_lt_add_right (-b) (TOField.lt_of_le_of_ne ha hn)
      rw [add_neg_cancel,zero_add] at hp
      have hh := TOField.mul_pos hp hp
      rwa [neg_mul_neg] at hh
  have hq := TreeR.ofQ_lt_ofQ h
  rw [ofQ_zero,ofQ_mul] at hq
  change 𝟘 < ofQ b*r162SqrtSevenReal*(ofQ b*r162SqrtSevenReal)
  rw [mul_mul_mul_comm]
  exact TreeR.mul_pos hq (TreeR.mul_pos r162SqrtSevenReal_pos r162SqrtSevenReal_pos)

variable (p : N) (q : C)

theorem read_lag (k t n m : TreeN) :
    reading p q (k+t) m = planar (M (z t) (z t)) (reading p q k n) := by
  rw [reading,reading,(NullPair.coordinates p q (k+t) m).1,(NullPair.coordinates p q (k+t) m).2,
    (NullPair.coordinates p q k n).1,(NullPair.coordinates p q k n).2]
  have h : turn q (k+t) = M (z t) (turn q k) := by
    rw [turn,turn,orbit_add,r173Rotation_mul_comm (z k),r173Rotation_mul_assoc]
  rw [h]
  exact stokes_step _ (turn q k) (z t) (phase_unit apparatus.out t)

theorem correlation (k t n m : TreeN) (L : Lorentz) :
    metric (L.run (reading p q k n)) (L.run (reading p q (k+t) m)) =
      ((z t).2*(z t).2+(z t).2*(z t).2)*(total q*total q) := by
  rw [L.preserve,read_lag p q k t n m,
    null_correlation (z t) _ (phase_unit apparatus.out t) rfl (read_null p q k n),read_total]

theorem lag_gap (k t n m : TreeN) (L : Lorentz) :
    let X := L.run (A (reading p q k n) (S (-𝟙) (reading p q (k+t) m)))
    let h := ((z t).2*(z t).2+(z t).2*(z t).2)*(total q*total q)
    metric X X = -(h+h) := by
  dsimp only
  have h := correlation p q k t n m L
  rw [L.preserve] at h
  let x := reading p q k n
  let y := reading p q (k+t) m
  rw [L.preserve,plus_minus _ _ (read_null p q k n) (read_null p q (k+t) m),
    additive,symmetric (reading p q k n) (A x y),symmetric (reading p q (k+t) m) (A x y),
    additive,additive,read_null,read_null,zero_add,add_zero,symmetric y x,h]

theorem spacelike_lag (hp : 𝟘 < capacity q) (k t n m : TreeN) (L : Lorentz) :
    let X := L.run (A (reading p q k n) (S (-𝟙) (reading p q (k+s t) m)))
    metric X X < 𝟘 := by
  dsimp only
  rw [lag_gap]
  have double {x : F} (h : 𝟘 < x) : 𝟘 < x+x := by
    have hh := TreeR.add_lt_add_right x h
    rw [zero_add] at hh
    exact TreeR.lt_trans h hh
  have flip {x : F} (h : 𝟘 < x) : -x < 𝟘 := by
    have hh := TreeR.add_lt_add_right (-x) h
    rwa [zero_add,add_neg_cancel] at hh
  exact flip (double (TreeR.mul_pos (double (sine_square t))
    (TreeR.mul_pos (total_pos q hp) (total_pos q hp))))

theorem bounded_defect (hp : 𝟘 < capacity q) (k : TreeN) (age : TreeN → TreeN) (n : TreeN)
    (L : Lorentz) :
    let j := s n
    let X := L.run (segment (chain p q k age) j)
    let e := (O.2*O.2)*((num j*total q)*(num j*total q) + -metric X X)
    𝟘 < e ∧ e ≤ total q*total q := by
  dsimp only
  rw [left_distrib,mul_neg,full_interval,mul_mul_mul_comm (num (s n)) (total q),
    ← mul_assoc,mul_comm (O.2*O.2),← mul_mul_mul_comm (num (s n)) (num (s n)) O.2 O.2,
    right_distrib,neg_mul,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  have hh := TreeR.mul_pos (total_pos q hp) (total_pos q hp)
  have hu : (z (s n)).1*(z (s n)).1+(z (s n)).2*(z (s n)).2 = 𝟙 := phase_unit apparatus.out _
  have hb := TreeR.add_le_add_right ((z (s n)).2*(z (s n)).2) (c109_mul_self_nonneg (z (s n)).1)
  rw [zero_add,hu] at hb
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hh) hb
  rw [mul_one,mul_comm (total q*total q)] at h
  exact ⟨TreeR.mul_pos (sine_square n) hh,h⟩

end CNNA.PaperEScreen
