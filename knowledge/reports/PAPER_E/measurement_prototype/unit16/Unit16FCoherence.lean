import Unit16FBudget
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Cascade
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => ffDRPPhaseReady
local notation "Q" => ffDRPPhaseRecord
local notation "V" => R180ComplexVector
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit
local notation "I" => ffDRPRegisterSite
local notation "J" => c109Half
set_option maxHeartbeats 600000
set_option maxRecDepth 8192
variable (p : N) (g : FFLateralSite)

def coherence (n : TreeN) (x : Bank p (s n)) := J*(form p n x.1 x.2).1

theorem before_cross (n : TreeN) (a b : F) :
    coherence p n (extend p n (start p g a b)) = a*b := by
  rw [coherence,start_pair]
  change J*(form p n (path p false n (arm p (R p g) a)) (path p false n (arm p (R p g) b))).1 = _
  rw [path_pair]
  change J*(form p o (arm p (R p g) a) (arm p (R p g) b)).1 = _
  rw [arm_form,ready_norm,mul_left_comm,left_distrib,mul_one,c109_half_double,mul_one]

theorem after_cross (n : TreeN) (a b : F) : coherence p n (state p g n a b) = 𝟘 := by
  rw [coherence,output]
  change J*(form p n (path p false n (arm p (R p g) a)) (path p true n (arm p (Q p g u) b))).1 = _
  cases n with
  | nil =>
    change J*(form p o (arm p (R p g) a) (arm p (Q p g u) b)).1 = _
    rw [arm_form,ready_record,mul_zero,mul_zero]
  | cons i n =>
    change J*(join
        (form p n (path p false n _) (vac p n))
        (form p n (vac p n) (path p true n _))).1 = _
    rw [vac_inner,inner_vac]
    change J*((𝟘:F)+𝟘)=_
    rw [add_zero,mul_zero]

theorem low {v : H p} (h : B p v v = 𝟙+𝟙) (i : Bool) (n : TreeN) (a : F) :
    weight p n (path p i n (arm p v a)) = a*a := by
  rw [weight,path_pair]
  change J*(form p o (arm p v a) (arm p v a)).1 = _
  rw [arm_form,h,mul_left_comm,left_distrib,mul_one,c109_half_double,mul_one]

theorem preserved (n : TreeN) (a b : F) :
    let x := extend p n (start p g a b)
    let y := state p g n a b
    (weight p n x.1 = a*a ∧ weight p n x.2 = b*b) ∧
    (weight p n y.1 = a*a ∧ weight p n y.2 = b*b) ∧
    coherence p n x = a*b ∧ coherence p n y = 𝟘 ∧
    coherence p n (rewind p g n y) = a*b := by
  refine ⟨?_,?_,before_cross p g n a b,after_cross p g n a b,?_⟩
  · rw [start_pair]
    exact ⟨low p (ready_norm p g) false n a,low p (ready_norm p g) false n b⟩
  · rw [output]
    exact ⟨low p (ready_norm p g) false n a,low p (written_norm p g) true n b⟩
  · rw [state,restored,before_cross]

end CNNA.PaperEUnit.Cascade
