import Phase3_0270.RunningMeter
import Phase3_0267.PacketTime

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperETemporal CNNA.RelativeClock
open LocalStar.Rootless.PortBridge
namespace CNNA.PaperEPrototype.NullPair

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "C" => r173RotationCoord
local notation "g" => apparatus
local notation "G" => ffDRPRecordGain g u
local notation "O" => ffFoilAdjacentCoord o
local notation "M" => CNNA.ModeClock.total
local notation "T" => CNNA.ModeClock.compareRate

variable (p : N) (q : C)

def profile (k n : TreeN) : List C :=
  let z := recover p (journey p q k)
  PacketTime.rows p g u z.1 (-z.2) n

def pair (k n : TreeN) : ResponseCone.NullPair :=
  (M ahead (profile p q k n),M behind (profile p q k n))

def rate (k n : TreeN) : F := M T (profile p q k n)

theorem deposits (k n : TreeN) :
    pair p q k n = ((G+G)*deposit false (turn q k),(G+G)*deposit true (turn q k)) := by
  unfold pair profile
  rw [read_journey]
  obtain ⟨hl,hr⟩ := PacketTime.weights p g u rfl (TreeN.zero_le u)
    (turn q k).1 (-(turn q k).2) n
  exact Prod.ext (hl.trans (hardware p q k n false)) (hr.trans (hardware p q k n true))

theorem coordinates (k n : TreeN) :
    let z := turn q k
    pair p q k n = (G*(z.1*z.1),G*(z.2*z.2)) ∧ rate p q k n = G*(z.1*z.2) := by
  dsimp only
  constructor
  · rw [deposits]
    have h (x : F) : (G+G)*(c109Half*x) = G*x := by
      rw [← mul_assoc,right_distrib,← left_distrib,c109_half_double,mul_one]
    exact Prod.ext (h _) (h _)
  · unfold rate profile
    rw [read_journey,PacketTime.signed_rate p g u rfl (TreeN.zero_le u),mul_neg,mul_neg,neg_neg]

theorem saturated (k n : TreeN) :
    (pair p q k n).1 * (pair p q k n).2 = rate p q k n * rate p q k n := by
  unfold pair rate profile
  dsimp only
  rw [read_journey]
  obtain ⟨hl,hr⟩ := PacketTime.weights p g u rfl (TreeN.zero_le u)
    (turn q k).1 (-(turn q k).2) n
  rw [hl,hr]
  exact PacketTime.saturated p g u rfl (TreeN.zero_le u) _ _ _

theorem boost (k n : TreeN) (ht : 𝟘 < rate p q k n) :
    ∃ L, ResponseCone.boost L (rate p q k n,rate p q k n) = pair p q k n := by
  let z := recover p (journey p q k)
  obtain ⟨L,_,h⟩ := PacketTime.register_boost p g u rfl (TreeN.zero_le u) z.1 (-z.2) n ht
  obtain ⟨hl,hr⟩ := PacketTime.weights p g u rfl (TreeN.zero_le u) z.1 (-z.2) n
  rw [← hl,← hr] at h
  exact ⟨L,h⟩

theorem conserved (k n : TreeN) : (pair p q k n).1 + (pair p q k n).2 = (G+G)*capacity q := by
  rw [deposits]
  dsimp only
  rw [← left_distrib,sum_deposit]

def transform (c d : F) (z : ResponseCone.NullPair) (r : F) : ResponseCone.NullPair × F :=
  ((c*c*z.1 + d*d*z.2 + -((c*d+c*d)*r),d*d*z.1 + c*c*z.2 + (c*d+c*d)*r),
    (c*c + -(d*d))*r + c*d*(z.1 + -z.2))

private theorem rotate (c d x y a : F) :
    let X := c*x + -(d*y)
    let Y := d*x + c*y
    ((a*(X*X),a*(Y*Y)),a*(X*Y)) =
      transform c d (a*(x*x),a*(y*y)) (a*(x*y)) := by
  let C' := PE.var o
  let D' := PE.var u
  let X' := PE.var TreeN.two
  let Y' := PE.var (s TreeN.two)
  let A' := PE.var (s (s TreeN.two))
  let Z := C'*X' + -(D'*Y')
  let W := D'*X' + C'*Y'
  let a' := A'*(X'*X')
  let b' := A'*(Y'*Y')
  let r' := A'*(X'*Y')
  let l := lookup [c,d,x,y,a]
  dsimp only [transform]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · exact polyCheck_sound l (show polyCheck (A'*(Z*Z))
      (C'*C'*a' + D'*D'*b' + -((C'*D'+C'*D')*r')) = true from by decide +kernel)
  · exact polyCheck_sound l (show polyCheck (A'*(W*W))
      (D'*D'*a' + C'*C'*b' + (C'*D'+C'*D')*r') = true from by decide +kernel)
  · exact polyCheck_sound l (show polyCheck (A'*(Z*W))
      ((C'*C' + -(D'*D'))*r' + C'*D'*(a' + -b')) = true from by decide +kernel)

theorem update (k n m : TreeN) :
    (pair p q (s k) m,rate p q (s k) m) =
      transform O.1 O.2 (pair p q k n) (rate p q k n) := by
  rw [(coordinates p q (s k) m).1,(coordinates p q (s k) m).2,
    (coordinates p q k n).1,(coordinates p q k n).2,turn_succ]
  exact rotate O.1 O.2 (turn q k).1 (turn q k).2 G

def defect (v w : ResponseCone.NullPair) (r t : F) : F :=
  (v.1+w.1)*(v.2+w.2) + -((r+t)*(r+t))

private theorem determinant (x y a b h : F) :
    defect (h*(x*x),h*(y*y)) (h*(a*a),h*(b*b)) (h*(x*y)) (h*(a*b)) =
      (h*(x*b + -(y*a)))*(h*(x*b + -(y*a))) := by
  let X := PE.var o
  let Y := PE.var u
  let A := PE.var TreeN.two
  let B := PE.var (s TreeN.two)
  let H := PE.var (s (s TreeN.two))
  let D := H*(X*B + -(Y*A))
  let R := H*(X*Y)+H*(A*B)
  exact polyCheck_sound (lookup [x,y,a,b,h]) (show polyCheck
    ((H*(X*X)+H*(A*A))*(H*(Y*Y)+H*(B*B)) + -(R*R)) (D*D) = true from by decide +kernel)

private theorem area (x y c d : F) :
    x*(d*x+c*y) + -(y*(c*x + -(d*y))) = d*(x*x+y*y) := by
  let X := PE.var o
  let Y := PE.var u
  let C' := PE.var TreeN.two
  let D := PE.var (s TreeN.two)
  exact polyCheck_sound (lookup [x,y,c,d]) (show polyCheck
    (X*(D*X+C'*Y) + -(Y*(C'*X + -(D*Y)))) (D*(X*X+Y*Y)) = true from by decide +kernel)

theorem joint_defect (k n m : TreeN) :
    let totalRead := (G+G)*capacity q
    defect (pair p q k n) (pair p q (s k) m) (rate p q k n) (rate p q (s k) m) =
      (O.2*totalRead)*(O.2*totalRead) := by
  have hc : G*r173RotationNorm q = (G+G)*capacity q := by
    rw [capacity,← mul_assoc,right_distrib,← left_distrib,c109_half_double,mul_one]
  have ha :
      (turn q k).1*(turn q (s k)).2 + -((turn q k).2*(turn q (s k)).1) =
        O.2*r173RotationNorm (turn q k) := by
    rw [turn_succ]
    exact area _ _ O.1 O.2
  rw [(coordinates p q k n).1,(coordinates p q k n).2,
    (coordinates p q (s k) m).1,(coordinates p q (s k) m).2,determinant,ha,
    turn_norm,mul_left_comm G O.2,hc]

private theorem boost_defect (L : ResponseCone.Boost) (x y : F) :
    defect (ResponseCone.boost L (x,x)) (ResponseCone.boost L (y,y)) x y = 𝟘 := by
  dsimp only [defect,ResponseCone.boost]
  rw [← left_distrib,← left_distrib,mul_mul_mul_comm,L.unit,one_mul,add_neg_cancel]

theorem no_common_boost (k n m : TreeN) (hp : 𝟘 < capacity q) :
    ¬ ∃ L, ResponseCone.boost L (rate p q k n,rate p q k n) = pair p q k n ∧
      ResponseCone.boost L (rate p q (s k) m,rate p q (s k) m) = pair p q (s k) m := by
  have hd : 𝟘 < O.2 := by
    have hh := TreeR.ofQ_lt_ofQ (show 𝟘 < quarterQ from eps_pos (s u))
    rw [ofQ_zero] at hh
    rw [binary_second apparatus.out]
    exact TreeR.mul_pos hh r162SqrtSevenReal_pos
  have hg : 𝟘 < G+G := by
    have hh := TreeR.add_lt_add_right G site_gain.2
    rw [zero_add] at hh
    exact TreeR.lt_trans site_gain.2 hh
  have ht := TreeR.mul_pos hd (TreeR.mul_pos hg hp)
  rintro ⟨L,hk,hs⟩
  have hh := joint_defect p q k n m
  rw [← hk,← hs,boost_defect] at hh
  have h := TreeR.mul_pos ht ht
  rw [← hh] at h
  exact TreeR.lt_irrefl _ h

end CNNA.PaperEPrototype.NullPair
