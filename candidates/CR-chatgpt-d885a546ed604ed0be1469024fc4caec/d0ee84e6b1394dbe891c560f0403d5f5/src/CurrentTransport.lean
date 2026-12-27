import AxisCurrent
import FundedFlux
import Phase3_0251.CR270e0dabPacketScreen

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.LoopCharacters CNNA.NullScreen
namespace CNNA.AxisCurrent

local notation "N" => OmegaNode TreeN.zero
local notation "K" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "P" => r173RotationMul
local notation "R" => r173RotationNorm
local notation "J" => r173RotationInv
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "O" => ((𝟘,𝟘) : C)
local notation "V" => R175Coordinates
local notation "L" => Quat.hmulS (𝟙 : K)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

local notation "G" => ResponseCone.Boost
local notation "rt" => r84C_sqrtR
local notation "S" => ModeClock.scale
local notation "h" => c109Half

def gammaCoeff (g : G) : K := h*g.u + h*g.v
def driftCoeff (g : G) : K := h*g.u + -(h*g.v)
def squeeze (g : G) (x : Plane) : Plane := (S (rt g.u) x.1,S (rt g.v) x.2)

theorem factors (g : G) :
    gammaCoeff g + driftCoeff g = g.u ∧ gammaCoeff g + -driftCoeff g = g.v := by
    unfold gammaCoeff driftCoeff
    constructor
    · rw [add_add_add_comm,add_neg_cancel,add_zero,← right_distrib,c109_half_double,one_mul]
    · rw [neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,← right_distrib,c109_half_double,one_mul]

theorem normalized (g : G) :
    gammaCoeff g*gammaCoeff g + -(driftCoeff g*driftCoeff g) = 𝟙 := by
    have e := g.unit
    have k (a b : K) : (a+b)*(a+ -b) = a*a + -(b*b) := by
        rw [right_distrib,left_distrib,left_distrib,mul_neg,mul_neg,mul_comm b a,add_assoc,
            ← add_assoc (-(a*b)),neg_add_cancel,zero_add]
    rw [← k,(factors g).1,(factors g).2,e]

def frame (g : G) := NullScreen.boost (gammaCoeff g) (driftCoeff g) (normalized g)

theorem ray_factors (g : G) :
    (frame g).run ray = Cliff.smulV4 g.u ray ∧
    (frame g).run opposite = Cliff.smulV4 g.v opposite := by
    have e := boost_ray _ _ (normalized g)
    rw [(factors g).1,(factors g).2] at e
    exact e

theorem root_pair (g : G) : rt g.u * rt g.v = 𝟙 := by
    apply r83C_nonneg_square_root_unique
    · exact c109_mul_nonneg (r84C_sqrtR_nonneg _) (r84C_sqrtR_nonneg _)
    · exact TreeR.le_of_lt TreeR.zero_lt_one
    · rw [mul_mul_mul_comm,r84C_sqrtR_square _ (TreeR.le_of_lt g.up),
          r84C_sqrtR_square _ (TreeR.le_of_lt g.vp),g.unit,one_mul]

theorem squeeze_amp (g : G) (x : Plane) : amp (squeeze g x) = amp x := by
    apply Prod.ext <;> simp only [amp,squeeze,ModeClock.scale,r173RotationMul,r173RotationInv,
        mul_neg,neg_neg] <;> rw [mul_mul_mul_comm (rt g.u) _ (rt g.v),root_pair,one_mul,
            mul_mul_mul_comm (rt g.u) _ (rt g.v),root_pair,one_mul]

theorem squeeze_action (g : G) (x : Plane) :
    current (squeeze g x) = (frame g).run (current x) := by
    have sc (a : K) (ha : 𝟘 < a) (v : C) : R (S (rt a) v) = a*R v := by
        simp only [r173RotationNorm,ModeClock.scale]
        rw [mul_mul_mul_comm _ v.1,mul_mul_mul_comm _ v.2,r84C_sqrtR_square _ (TreeR.le_of_lt ha),
            left_distrib]
    have plus (a b u v : K) : a*(u+v)+b*(u+ -v) = (a+b)*u+(a+ -b)*v := by
        rw [left_distrib,left_distrib,add_add_add_comm,right_distrib,right_distrib,mul_neg,neg_mul]
    have minus (a b u v : K) : b*(u+v)+a*(u+ -v) = (a+b)*u+ -((a+ -b)*v) := by
        rw [plus,add_comm b a,right_distrib b (-a),right_distrib a (-b),neg_mul,neg_mul,neg_add,neg_neg,add_comm (b*v)]
    rw [current,squeeze_amp]
    apply Cliff.v4_ext
    · change R (S (rt g.u) x.1)+R (S (rt g.v) x.2) = gammaCoeff g*(R x.1+R x.2)+driftCoeff g*(R x.1+ -R x.2)
      rw [sc _ g.up,sc _ g.vp,plus,(factors g).1,(factors g).2]
    · change R (S (rt g.u) x.1)+ -R (S (rt g.v) x.2) = driftCoeff g*(R x.1+R x.2)+gammaCoeff g*(R x.1+ -R x.2)
      rw [sc _ g.up,sc _ g.vp,minus,(factors g).1,(factors g).2]
    · rfl
    · rfl

theorem screen_energy_obstruction (p : N) (c : CNNA.PaperFO6Concurrent.Ports) (j : TreeN)
    (x : C) (g : G) (hu : g.u ≠ 𝟙) (readout : OmegaHaarNamedEnergyCompletion p → K)
    (hne : readout (PairedRadiation.pulse p c j x) ≠ 𝟘) :
    let a := PairedRadiation.pulse p c j x
    readout (PairedRadiation.waveAct p c j (frame g) a) ≠ g.u*readout a := by
    dsimp only
    rw [frame,PairedRadiation.wave_axial]
    intro he
    apply hu
    apply TreeR.mul_left_cancel_of_ne hne
    rw [mul_one,mul_comm]
    exact he.symm

def realPair (x : C) : Plane := ((x.1,𝟘),(x.2,𝟘))
def totalCurrent : List C → V
    | [] => ⟨𝟘,𝟘,𝟘,𝟘⟩
    | x::xs => Cliff.addV4 (current (realPair x)) (totalCurrent xs)

theorem components (xs : List C) :
    totalCurrent xs = ⟨ModeClock.total R xs,ModeClock.total ModeClock.current xs,
        ModeClock.total ModeClock.compareRate xs,𝟘⟩ := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        rw [totalCurrent,ih]
        apply Cliff.v4_ext <;> simp only [Cliff.addV4,ModeClock.total,realPair,current,amp,twice,
            r173RotationMul,r173RotationNorm,r173RotationInv,ModeClock.current,ModeClock.compareRate,
            mul_zero,zero_mul,neg_zero,add_zero]

theorem spread_metric (xs : List C) :
    metric (totalCurrent xs) (totalCurrent xs) = ModeClock.spread xs := by
    rw [components,formula]
    dsimp only
    rw [zero_mul,neg_zero,add_zero,ModeClock.packet_clock]
    have e (u v w : K) : u+v+w+ -u+ -v = w := by
        rw [add_assoc (u+v),add_comm w,← add_assoc,add_comm u v,add_assoc v,
            add_neg_cancel,add_zero,add_comm v w,add_assoc,add_neg_cancel,add_zero]
    exact e _ _ _

theorem funded_nonnull (p : N) (c : CNNA.SixArm.Site) (b n : TreeN) :
    let y := totalCurrent (FundedRead.pairWindow p c b n)
    metric y y ≠ 𝟘 := by
    dsimp only
    rw [spread_metric]
    exact FundedRead.packet_defect_ne p c b n
end CNNA.AxisCurrent
