import Flow14Prices

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeSampling
open CNNA.PaperEFront CNNA.SixArm CNNA.OmegaCellTreeN CNNA.DotDetectorPairTap
open CNNA.PaperEClock CNNA.PaperESpace CNNA.PaperEPadding
open CNNA.PaperERadar
namespace CNNA.PaperELive

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "V" => R175Coordinates
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "Z" => TreeZ.ofN
local notation "portAt" => CNNA.PaperESpace.port
local notation "side" => CNNA.PaperEPadding.mode

set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable {p : N} (r : Setup p)

open CNNA.PaperETemporal LocalStar.Rootless.PortBridge

private theorem product (x y : QStar) : x*x*(y*y) = x*y*(x*y) := by
    rw [← mul_assoc (x*x) y y,mul_right_comm x x y,mul_assoc (x*y) x y]

theorem weight_polynomial :
    let a := qc*qc
    weight = ofQ (a+a*a*a) := by
    let t := (𝟙 : QStar)+𝟙
    have ht : t ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) (by decide +kernel)
    rw [weight,site_gain.1,c109Half,← ofQ_mul,qGain]
    dsimp only
    rw [← right_distrib,mul_assoc,_root_.TField.mul_inv_cancel' ht,mul_one,← product]

theorem weight_exact :
    let t := (𝟙 : QStar)+𝟙
    let x := t+𝟙
    let y := t+t
    let n := x*x
    let m := y*y
    weight * ofQ (m*m*m) = ofQ (n*(n*n+m*m)) := by
    let t := (𝟙 : QStar)+𝟙
    let x := t+𝟙
    let y := t+t
    let n := x*x
    let m := y*y
    let a := qc*qc
    have eq : a*m = n := by
        unfold a m n
        have h : qc*y = -x := splitQ_exact.1
        rw [product,h,neg_mul,mul_neg,neg_neg]
    have eq' : a*a*a*(m*m*m) = n*n*n := by
        rw [mul_mul_mul_comm,product,eq]
    change weight * ofQ (m*m*m) = ofQ (n*(n*n+m*m))
    have hw : weight = ofQ (a+a*a*a) := weight_polynomial
    rw [hw,← ofQ_mul,right_distrib,eq',mul_comm a (m*m*m),mul_assoc (m*m),mul_comm m a,eq,
        mul_comm (m*m) n,add_comm,mul_assoc n n n,left_distrib]

theorem weight_bounds : 𝟘 < weight ∧ weight < 𝟙 := by
    let t := (𝟙 : QStar)+𝟙
    let z := t * inv (t+𝟙)
    let a := qc*qc
    have h : a < z := by decide +kernel
    have e : z+z*z*z < 𝟙 := by decide +kernel
    have hp : (𝟘 : QStar) < a :=
        mul_self_pos (of_decide_eq_false (inst := decEqK _ _) (by decide +kernel))
    have ha := TOField.le_of_lt hp
    have hz := TOField.le_of_lt h
    have h' := TOField.mul_le_mul (TOField.mul_nonneg ha ha) (TOField.mul_le_mul ha hz ha hz) ha hz
    have hu := TOField.lt_trans (TOField.add_lt_add_of_lt_of_le h h') e
    have hl := TOField.lt_trans hp (TOField.lt_add_of_pos_right (TOField.mul_pos (TOField.mul_pos hp hp) hp) (x:=a))
    have hw : weight = ofQ (a+a*a*a) := weight_polynomial
    rw [hw,← ofQ_zero,← ofQ_one]
    exact ⟨ofQ_lt_ofQ hl,ofQ_lt_ofQ hu⟩

end CNNA.PaperELive
