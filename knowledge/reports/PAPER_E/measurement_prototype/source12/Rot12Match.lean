import Rot12Budget

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.CellLayerLimit CNNA.CellNamedLayer CNNA.CellLayerInverse CNNA.CellAutonomousStep
open CNNA.PaperFNativeSampling CNNA.PaperEPrototype
namespace CNNA.PaperESource

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => r173RotationMul
local notation "O" => ffFoilAdjacentCoord TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "L" => TreeN.PathLE
local notation "X" => TreeN.PathLT
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} {c : Site} (r : Machine p c)
local notation "a" => cl104A r.b
local notation "β" => cl104Beta r.b
local notation "S" => r179ComplexScale
local notation "D" => r173RotationNorm


def advanceBank (x q : C) : C := (a*x.1 + β*q.1,a*x.2 + β*q.2)
def squareGap (x y : C) : F := D (x.1 + -y.1,x.2 + -y.2)

theorem one_coordinate (d x t : F) :
    let y := d*x+t
    let z := d*y+t
    z*z + d*(x*x) = (𝟙+d)*(y*y) + d*(𝟙+d)*((y + -x)*(y + -x)) := by
    let u := PE.var o
    let v := PE.var TreeN.one
    let w := PE.var TreeN.two
    let j := u*v + w
    let k := u*j + w
    have e : polyCheck (k*k+u*(v*v))
      ((PE.one+u)*(j*j)+u*(PE.one+u)*((j + -v)*(j + -v))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [d,x,t]) e

theorem two_costs (x q : C) :
    D (advanceBank r (advanceBank r x q) q) + a*D x =
    (𝟙+a)*D (advanceBank r x q) + a*(𝟙+a)*squareGap (advanceBank r x q) x := by
    have h := congr (congrArg (fun t z : F => t+z) (one_coordinate a x.1 (β*q.1))) (one_coordinate a x.2 (β*q.2))
    unfold squareGap r173RotationNorm
    rw [left_distrib a (_ * _) (_ * _),left_distrib (𝟙+a),left_distrib (a*(𝟙+a)),
        add_add_add_comm,add_add_add_comm ((𝟙+a)*_)]
    exact h

theorem advance_iff (x q : C) :
    advanceBank r x q = x ↔ x = S r.charge q := by
    have main (u t : F) (e : a*u+β*t = u) : u = r.charge*t := by
      have ne : (𝟙 : F) + -a ≠ 𝟘 := by
        intro h
        have h1 := (eq_of_add_neg_eq_zero h).symm
        have h2 := cl104_beta_sq r.b
        rw [h1,one_mul] at h2
        have h3 : β*β = 𝟘 := add_right_cancel (h2.trans (zero_add _).symm)
        have h4 := leak_pos r.b
        rw [h3] at h4
        exact TreeR.lt_irrefl _ h4
      have k (w : F) (hw : a*w+β*t=w) : (𝟙 + -a)*w=β*t := by
        rw [right_distrib,one_mul,neg_mul]
        exact add_right_cancel (c:=a*w) (by rw [add_assoc,neg_add_cancel,add_zero,add_comm (β*t),hw])
      apply TreeR.mul_left_cancel_of_ne ne
      rw [k u e,k (r.charge*t) (by rw [← mul_assoc,← right_distrib,restoration])]
    constructor
    · intro h
      exact Prod.ext (main _ _ (congrArg Prod.fst h)) (main _ _ (congrArg Prod.snd h))
    · intro h
      rw [h]
      have e (u : F) : a*(r.charge*u)+β*u = r.charge*u := by
        rw [← mul_assoc,← right_distrib,restoration]
      exact Prod.ext (e _) (e _)

theorem force (x q : C) (h1 : D (advanceBank r x q) = D x)
    (h2 : D (advanceBank r (advanceBank r x q) q) = D x) :
    x = S r.charge q := by
    have h := two_costs r x q
    rw [h1,h2,right_distrib (𝟙 : F) a,one_mul] at h
    have hh := add_left_cancel ((add_zero _).trans h)
    have hp := native_outlet_amplitude_pos r.b
    have nz : a*(𝟙+a) ≠ 𝟘 := by
      intro hk
      have hl := TreeR.mul_pos hp (CNNA.Elastic.sum_pos TreeR.zero_lt_one hp)
      rw [hk] at hl
      exact TreeR.lt_irrefl _ hl
    have eq := TreeR.mul_left_cancel_of_ne nz (hh.symm.trans (mul_zero _).symm)
    have eq' := r174SquareSum_zero _ _ eq
    exact (advance_iff r x q).1 (Prod.ext (eq_of_add_neg_eq_zero eq'.1) (eq_of_add_neg_eq_zero eq'.2))

theorem bank_update (x : V p) (q : C) (h : inlet p c x o = (-q.1,-q.2)) :
    bank p c (step r x) = M O (advanceBank r (bank p c x) q) := by
    have t := congrArg Prod.fst (bank_write r x)
    rw [h] at t
    change bank p c (step r x) = M O (a*(bank p c x).1 + -(β*(-q.1)),a*(bank p c x).2 + -(β*(-q.2))) at t
    rw [mul_neg,neg_neg,mul_neg,neg_neg] at t
    exact t

theorem covariant_bank (z x q : C) : advanceBank r (M z x) (M z q) = M z (advanceBank r x q) := by
    have e (u v t w : F) (f : F) :
        a*(u*t + v*w) + β*(u*f + v*q.2) = u*(a*t+β*f) + v*(a*w+β*q.2) := by
        rw [left_distrib,left_distrib,left_distrib,left_distrib,
            mul_left_comm a u,mul_left_comm a v,mul_left_comm β u,mul_left_comm β v,add_add_add_comm]
    unfold advanceBank r173RotationMul
    dsimp only
    apply Prod.ext
    · have h := e z.1 (-z.2) x.1 x.2 q.1
      rw [neg_mul,neg_mul,neg_mul] at h
      exact h
    · exact e z.2 z.1 x.1 x.2 q.1

theorem same_cost (x : C) : D (M O x) = D x := by
    rw [r173Rotation_norm_mul,show D O = 𝟙 from cr1aef_unit o,one_mul]

theorem steady_iff (x : V p) (q : C) (h0 : inlet p c x o = (-q.1,-q.2))
    (h1 : inlet p c x (s o) = (-q.1,-q.2)) :
    (D (bank p c (step r x)) = D (bank p c x) ∧
     D (bank p c (step r (step r x))) = D (bank p c x)) ↔ bank p c x = S r.charge q := by
    have h : inlet p c (step r x) o = (-(M O q).1,-(M O q).2) := by
      rw [stream_step,h1,opposite]
    rw [bank_update r _ _ h,bank_update r _ _ h0,covariant_bank,same_cost,same_cost,same_cost]
    refine ⟨fun h => force r _ _ h.1 h.2,?_⟩
    intro ht
    have he := (advance_iff r _ _).2 ht
    rw [he,he]
    exact ⟨rfl,rfl⟩

end CNNA.PaperESource
