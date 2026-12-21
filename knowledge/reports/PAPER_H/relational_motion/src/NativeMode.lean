import SymbolRead
import Phase3_0212.C109Main

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling
namespace CNNA.ModeClock
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "a" => cl104A

theorem gap_pos (b : TreeN) : 𝟘 < gap b := by
    have hn : 𝟘 ≤ gap b := (c109_Q_data b ⟨o, TreeN.zero_lt_succ _⟩).2.1
    apply RelativeClock.positive_pair _ _ hn hn
    rw [gap,r67C_id7,cl104_beta_sq_rational,← ofQ_zero]
    exact ofQ_lt_ofQ (cl104_beta_sq_pos b)

def edgeOfBand : C := (𝟘,𝟙)
def spinor (b : TreeN) : C := (cl104C b,-cl104S b)

theorem spinor_unit (b : TreeN) : G (spinor b) := by
    change cl104C b*cl104C b+ -cl104S b*(-cl104S b) = 𝟙
    rw [r67C_id7,cl104_unit]

theorem edge_unit : G edgeOfBand := by
    change (𝟘 : F)*𝟘+𝟙*𝟙=𝟙
    rw [zero_mul,zero_add,one_mul]

theorem spinor_current (b : TreeN) : current (spinor b) = a b := by
    unfold current spinor cl104A
    dsimp only
    rw [r67C_id7]

theorem spinor_rate (b : TreeN) : compareRate (spinor b) = gap b := by
    unfold compareRate spinor gap cl104Beta
    dsimp only
    rw [mul_neg,mul_comm (cl104S b),neg_add]

theorem bloch_real (x : C) (hx : G x) : eigen (current x) (compareRate x) 𝟙 x := by
    have h : central (current x) (compareRate x) x = scale (D x) x := by
        let X := PE.var o
        let Y := PE.var (s o)
        let P := X*X+ -(Y*Y)
        let T := X*Y+X*Y
        apply Prod.ext
        · exact polyCheck_sound (lookup [x.1,x.2]) (show polyCheck
            (P*X+T*Y) ((X*X+Y*Y)*X) = true from by decide +kernel)
        · exact polyCheck_sound (lookup [x.1,x.2]) (show polyCheck
            (T*X+ -(P*Y)) ((X*X+Y*Y)*Y) = true from by decide +kernel)
    change D x = 𝟙 at hx
    rw [hx] at h
    exact h

theorem concrete_mode (b : TreeN) :
        eigen (shift b edgeOfBand) (gap b) 𝟙 (spinor b) := by
    have h := bloch_real _ (spinor_unit b)
    rw [spinor_current,spinor_rate] at h
    change eigen (a b*𝟙) _ _ _
    rw [mul_one]
    exact h

theorem native_clock (b : TreeN) :
        ∃ g : ResponseCone.Boost, g.u*gap b = 𝟙+a b ∧ g.v*gap b = 𝟙+ -(a b) := by
    have h := (RelativeClock.moving_mode _ _ _ _ (concrete_mode b)
        (spinor_unit b) (gap_pos b) TreeR.zero_lt_one).2.2.2
    rw [spinor_current,spinor_rate] at h
    exact h

def neighbour (b : TreeN) (q w : C) : F := traceHalf b q*w.1 + -(gap b*w.2)
def onsite (b : TreeN) (q w : C) : F := (a b*w.1+ -(gap b*w.2))*q.1

theorem neighbour_difference (b : TreeN) (q w : C) :
        neighbour b q (r173RotationInv w)+ -neighbour b q w = (gap b+gap b)*w.2 := by
    unfold neighbour r173RotationInv
    dsimp only
    rw [mul_neg,neg_neg,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,right_distrib]

theorem onsite_difference (b : TreeN) (q w : C) :
        onsite b q (r173RotationInv w)+ -onsite b q w = (gap b+gap b)*w.2*q.1 := by
    unfold onsite r173RotationInv
    dsimp only
    rw [← neg_mul _ q.1,← right_distrib,mul_neg,neg_neg,neg_add,neg_neg,
        add_add_add_comm,add_neg_cancel,zero_add,right_distrib (gap b) (gap b)]

theorem rest_agreement (b : TreeN) (w : C) :
        onsite b r173RotationOne w = neighbour b r173RotationOne w := by
    unfold onsite neighbour traceHalf r173RotationOne
    dsimp only
    rw [mul_one,mul_one]

theorem moving_disagreement (b : TreeN) (w : C) (hw : 𝟘 < w.2) :
        onsite b edgeOfBand (r173RotationInv w)+ -onsite b edgeOfBand w = 𝟘 ∧
        𝟘 < neighbour b edgeOfBand (r173RotationInv w)+ -neighbour b edgeOfBand w := by
    rw [onsite_difference,neighbour_difference]
    have ha := TreeR.add_lt_add_right (gap b) (gap_pos b)
    rw [zero_add] at ha
    exact ⟨mul_zero _,TreeR.mul_pos (TreeR.lt_trans (gap_pos b) ha) hw⟩

end CNNA.ModeClock
