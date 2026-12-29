import Phase3_0270.NativeEuler
import Phase3_0269.HeldRefinement

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.SixArmBudget CNNA.InletMotion CNNA.ExteriorChoice
open CNNA.HeldTurns CNNA.HeldBudget

namespace CNNA.SeriesD2Scale

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "N" => OmegaNode TreeN.zero
local notation "a" => cl104A
local notation "q" => cl104Beta
local notation "L" => scaleArity
local notation "T" => EarlyInlet.scaledTime

def oct : F := (𝟙+𝟙)*((𝟙+𝟙)*(𝟙+𝟙))
def rate (b : TreeN) : F := L b * (𝟙 + -a b)

theorem width_inverse (b : TreeN) :
        (r249P b*r249P b) * (c109T b*c109T b) = 𝟙 := by
    rw [mul_mul_mul_comm (r249P b) (r249P b) (c109T b),c109_Pt,mul_one]

theorem width_time (b n : TreeN) : T b n * L b = natR n := by
    unfold EarlyInlet.scaledTime scaleArity natR
    rw [← ofQ_mul,mul_assoc,mul_comm (c109T b*c109T b),width_inverse,mul_one]

theorem width_gap (b : TreeN) : L b * ofQ (ffGapAdjacent b) = 𝟙 + -ofQ (c109T b) := by
    unfold scaleArity
    rw [← ofQ_mul,c109_lam_t,← mul_assoc,width_inverse,one_mul,ofQ_add,ofQ_one,ofQ_neg]

theorem rate_formula (b : TreeN) :
        rate b = oct * ((𝟙 + -ofQ (c109T b)) * (𝟙 + -ofQ (ffGapAdjacent b))) := by
    unfold rate oct
    rw [cl104_a_closed,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    rw [mul_left_comm (L b),← mul_assoc (L b),width_gap]

theorem rate_limit : ConvergesTo rate oct := by
    have h₁ := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
        (TreeR.converges_neg native_inverse_arity_converges)
    have h₂ := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
        (TreeR.converges_neg native_lambda_converges)
    have h := TreeR.converges_mul (omegaRealConverges_constant oct)
        (TreeR.converges_mul h₁ h₂)
    simp only [neg_zero,add_zero,mul_one] at h
    have he : rate = fun b => oct * ((𝟙 + -ofQ (c109T b)) * (𝟙 + -ofQ (ffGapAdjacent b))) :=
        funext rate_formula
    rw [he]
    exact h

theorem amplitude_limit : ConvergesTo cl104A (𝟙 : F) := by
    have hl := native_lambda_converges
    have ht := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F)) (TreeR.converges_neg hl)
    have h := TreeR.converges_add (omegaRealConverges_constant (𝟙 : F))
        (TreeR.converges_neg (TreeR.converges_mul (omegaRealConverges_constant oct)
            (TreeR.converges_mul hl ht)))
    simp only [neg_zero,add_zero,zero_mul,mul_zero] at h
    have he : cl104A = fun b => 𝟙 + -(oct * (ofQ (ffGapAdjacent b) * (𝟙 + -ofQ (ffGapAdjacent b)))) :=
        funext cl104_a_closed
    rw [he]
    exact h

theorem base_scale (b n : TreeN) :
        L b * (natR n * baseCost b) = T b n * (rate b * rate b) := by
    unfold baseCost rate
    rw [mul_mul_mul_comm (L b) (𝟙 + -a b) (L b),← mul_assoc (T b n),
        ← mul_assoc (T b n) (L b),width_time,mul_comm (natR n) (L b),mul_assoc]

def cost (p : N) (c : SixArm.Site) (b : TreeN) (u x : C) (v : TreeN → C) (n : TreeN) : F :=
    inputPrefix (SixArm.inlet p c (HeldTurns.prepare p c b u x v n)) n

theorem scaled_cost (p : N) (c : SixArm.Site) (b : TreeN) (u x : C)
        (v : TreeN → C) (n : TreeN) (hu : r173RotationUnit u) (hv : ∀ j, r173RotationUnit (v j)) :
        (L b * (q b * q b)) * cost p c b u x v n =
            (T b n * (rate b * rate b) + a b * (L b * chordSum u v n)) * D x := by
    have h := actual_budget p c b u x v n hu hv
    dsimp only at h
    unfold cost
    rw [mul_assoc (L b),h,← mul_assoc (L b),left_distrib,base_scale,
        mul_left_comm (L b) (a b)]

theorem weighted_limit (p : N) (c : SixArm.Site) (u x : C)
        (v : TreeN → TreeN → C) (n : TreeN → TreeN) (τ σ : F)
        (hu : r173RotationUnit u) (hv : ∀ b j, r173RotationUnit (v b j))
        (ht : ConvergesTo (fun b => T b (n b)) τ)
        (hd : ConvergesTo (fun b => L b * chordSum u (v b) (n b)) σ) :
        ConvergesTo (fun b => (L b * (q b * q b)) * cost p c b u x (v b) (n b))
            ((τ * (oct * oct) + σ) * D x) := by
    have h := TreeR.converges_mul
        (TreeR.converges_add (TreeR.converges_mul ht (TreeR.converges_mul rate_limit rate_limit))
            (TreeR.converges_mul amplitude_limit hd)) (omegaRealConverges_constant (D x))
    rw [one_mul] at h
    have he := funext (fun b => scaled_cost p c b u x (v b) (n b) hu (hv b))
    rw [he]
    exact h

end CNNA.SeriesD2Scale
