import TimeOpt
import Phase3_0269.AdjacentBeat

/-! Check lemma (Claude, 29 Dec 2026). The squared ratio of two neighbouring native outlet rotors
turns by 8/P^2 per tick. Motion with this constant tick has the D.2 cost 8*tau for every schedule,
with no endpoint, target or stopping rule supplied. -/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.D2AnglePair CNNA.SeriesD2Scale CNNA.SeriesD2ArcCost CNNA.D2TimeOpt CNNA.PaperEWaiting.RealAngle
open CNNA.D2RadianCost CNNA.D2RadianLimit CNNA.SeriesD2Arc

namespace CNNA.BeatCost
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "D" => r173RotationNorm
local notation "T" => EarlyInlet.scaledTime
local notation "S" => scaleArity
local notation "κ" => ofQ (TField.inv sixteenQ)

def drive (b : TreeN) : C := csq (AdjacentBeat.comparison b)

theorem drive_unit (b : TreeN) : G (drive b) := by
  unfold drive
  rw [← AdjacentBeat.exact_rotor_ratio]
  exact r173Rotation_mul_unit _ _ (AdjacentBeat.adjacent_unit b) (AdjacentBeat.adjacent_unit b)

theorem square_gap (z : C) : M (csub z U) (cadd z U) = csub (csq z) U := by
  let X := PE.var TreeN.zero
  let Y := PE.var (TreeN.succ TreeN.zero)
  apply Prod.ext
  · exact polyCheck_sound (lookup [z.1,z.2]) (show polyCheck
      ((X + -PE.one)*(X+PE.one) + -((Y + -PE.zero)*(Y+PE.zero)))
      ((X*X + -(Y*Y)) + -PE.one)=true from by decide +kernel)
  · exact polyCheck_sound (lookup [z.1,z.2]) (show polyCheck
      ((Y + -PE.zero)*(X+PE.one)+(X + -PE.one)*(Y+PE.zero))
      ((Y*X+X*Y) + -PE.zero)=true from by decide +kernel)

theorem chord_swap (z : C) : chord z = D (csub z U) := by
  let X := PE.var TreeN.zero
  let Y := PE.var (TreeN.succ TreeN.zero)
  exact polyCheck_sound (lookup [z.1,z.2]) (show polyCheck
      ((PE.one + -X)*(PE.one + -X) + (PE.zero + -Y)*(PE.zero + -Y))
      ((X + -PE.one)*(X + -PE.one) + (Y + -PE.zero)*(Y + -PE.zero))=true from by decide +kernel)

theorem drive_scaled :
    CConverges (fun b => M (creal (S b)) (csub (drive b) U)) (𝟘,ofQ fourQ*(𝟙+𝟙)) := by
  have hk : CConverges (fun _ : TreeN => U) U :=
    ⟨omegaRealConverges_constant 𝟙,omegaRealConverges_constant 𝟘⟩
  have hh := AdjacentBeat.conv_mul AdjacentBeat.adjacent_scaled
    (cconverges_add AdjacentBeat.adjacent (fun _ => U) U U AdjacentBeat.adjacent_limit hk)
  have he : (fun b => M (creal (S b)) (csub (drive b) U)) =
      fun b => M (M (creal (S b)) (csub (AdjacentBeat.adjacent b) U)) (cadd (AdjacentBeat.adjacent b) U) := by
    funext b
    rw [r173Rotation_mul_assoc,square_gap,drive,← AdjacentBeat.exact_rotor_ratio]
  have hv : M ((𝟘 : F),ofQ fourQ) (cadd U U) = (𝟘,ofQ fourQ*(𝟙+𝟙)) := by
    apply Prod.ext
    · change (𝟘 : F)*(𝟙+𝟙) + -(ofQ fourQ*(𝟘+𝟘)) = 𝟘
      rw [zero_mul,zero_add,zero_add,mul_zero,neg_zero]
    · change ofQ fourQ*((𝟙 : F)+𝟙) + 𝟘*(𝟘+𝟘) = ofQ fourQ*(𝟙+𝟙)
      rw [zero_mul,add_zero]
  rw [hv] at hh
  rw [he]
  exact hh

theorem four_twice : ofQ fourQ*(𝟙+𝟙 : F) = oct := by
  unfold oct fourQ twoQ
  rw [ofQ_mul,ofQ_add,ofQ_one,mul_comm]

theorem scale_chord (b : TreeN) :
    (S b*S b)*chord (drive b) = D (M (creal (S b)) (csub (drive b) U)) := by
  rw [r173Rotation_norm_mul,chord_swap]
  congr 1
  change S b*S b = S b*S b + 𝟘*𝟘
  rw [zero_mul,add_zero]

theorem drive_chord : ConvergesTo (fun b => (S b*S b)*chord (drive b)) (oct*oct) := by
  have h := drive_scaled
  have hh := TreeR.converges_add (TreeR.converges_mul h.1 h.1) (TreeR.converges_mul h.2 h.2)
  rw [zero_mul,zero_add,four_twice] at hh
  rw [funext scale_chord]
  exact hh

/-- Accumulated squared turn along any schedule whose scaled time converges. -/
theorem turned (n : TreeN → TreeN) (τ : F) (ht : ConvergesTo (fun b => T b (n b)) τ) :
    ConvergesTo (fun b => natR (n b)*natR (n b)*chord (drive b)) ((τ*τ)*(oct*oct)) := by
  have hh := TreeR.converges_mul (TreeR.converges_mul ht ht) drive_chord
  have he : (fun b => natR (n b)*natR (n b)*chord (drive b)) =
      fun b => (T b (n b)*T b (n b))*((S b*S b)*chord (drive b)) := by
    funext b
    rw [← mul_assoc,mul_mul_mul_comm (T b (n b)) (T b (n b)) (S b) (S b),width_time]
  rw [he]
  exact hh

/-- The constant native tick costs exactly eight times the elapsed scaled time. No endpoint,
target or stopping rule occurs in the statement. -/
theorem constant_tick_cost (u : C) (hu : G u) (n : TreeN → TreeN) (τ h : F) (hi : h*τ=𝟙)
    (hb : Escapes (fun b => b)) (ht : ConvergesTo (fun b => T b (n b)) τ) :
    ConvergesTo (fun b => relativeCost u (drive b) (n b) b) (oct*τ) := by
  have hh := cost_limit u drive n (fun b => b) τ h _ hu hb hi ht (turned n τ ht)
  have hv : ofQ (TField.inv sixteenQ)*(τ*(oct*oct)+h*((τ*τ)*(oct*oct))) = (oct*τ : F) := by
    have h1 : h*((τ*τ)*(oct*oct)) = τ*(oct*oct) := by
      rw [← mul_assoc,← mul_assoc h,hi,one_mul]
    rw [h1]
    have h4 : τ*(oct*oct)+τ*(oct*oct) = (oct+oct)*(oct*τ) := by
      rw [right_distrib,mul_comm τ,mul_assoc]
    rw [h4,← mul_assoc]
    change (κ*(oct+oct))*(oct*τ) = oct*τ
    rw [double_oct_coeff,one_mul]
  rw [hv] at hh
  exact hh

theorem widths_escape : Escapes (fun b : TreeN => b) := fun j => ⟨j,fun _ h => h⟩

/-- Closed form: the constant native tick reaches the lower bound of `TimeOpt.minimum_bound`
at its own accumulated angle `oct*τ`, for every positive scaled time. -/
theorem constant_tick_attains (u : C) (hu : G u) (n : TreeN → TreeN) (τ h : F) (hi : h*τ=𝟙)
    (ht : ConvergesTo (fun b => T b (n b)) τ) :
    ConvergesTo (fun b => relativeCost u (drive b) (n b) b) (price τ h (oct*τ)) ∧
      price τ h (oct*τ) = oct*τ := by
  have hp : price τ h (oct*τ) = oct*τ := by
    have hs := price_square τ h (oct*τ) hi
    rw [add_neg_cancel,mul_zero,mul_zero] at hs
    have hq := congrArg (fun x : F => x+oct*τ) hs
    rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at hq
  exact ⟨by rw [hp]; exact constant_tick_cost u hu n τ h hi widths_escape ht,hp⟩

end CNNA.BeatCost
