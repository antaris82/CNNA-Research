import Unit16LVector
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Tag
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

def flip (x : Bank p (s u)) : Bank p (s u) := (side p g x.1 x.2,side p g x.2 x.1)

theorem twiceF (x : Bank p (s u)) : flip p g (flip p g x) = x :=
  Prod.ext (twiceB p g x.1 x.2) (twiceB p g x.2 x.1)

theorem reversible : Iso p (s u) (flip p g) (flip p g) := by
  refine ⟨twiceF p g,twiceF p g,?_,?_,?_⟩
  · intro x y
    exact Prod.ext (sumB p g x.1 y.1 x.2 y.2) (sumB p g x.2 y.2 x.1 y.1)
  · intro q x
    exact Prod.ext (scaleB p g q x.1 x.2) (scaleB p g q x.2 x.1)
  · intro x y
    exact pairB p g x.1 x.2 y.1 y.2

theorem proj_zero : proj p g (Z p) = Z p := by
  rw [proj,omegaHaarCompletion_pair_zero_right,mul_zero,omegaHaarCompletion_scale_zero]

theorem off_zero : off p g (Z p) = Z p := by
  have he := recover p g (Z p)
  rwa [proj_zero,omegaHaarCompletion_zero_add] at he

theorem from_zero (x : H p) : mix p g (Z p) x = off p g x := by
  rw [mix,proj_zero,omegaHaarCompletion_zero_add]

theorem onto_zero (x : H p) : mix p g x (Z p) = proj p g x := by
  rw [mix,off_zero,omegaHaarCompletion_add_zero]

theorem off_input (x : H p) (a : F) :
    paired p g (Cascade.vac p o) (arm p x a) = arm p (off p g x) a := by
  apply Prod.ext
  · change mix p g (Z p) (S p a x) = S p a (off p g x)
    rw [← from_zero p g x,← mix_scale,omegaHaarCompletion_scale_zeroVector]
  · change mix p g (Z p) (Z p) = Z p
    rw [from_zero,off_zero]

theorem ready_input (x : H p) (a : F) :
    paired p g (arm p x a) (Cascade.vac p o) = arm p (proj p g x) a := by
  apply Prod.ext
  · change mix p g (S p a x) (Z p) = S p a (proj p g x)
    rw [← onto_zero p g x,← mix_scale,omegaHaarCompletion_scale_zeroVector]
  · change mix p g (Z p) (Z p) = Z p
    rw [from_zero,off_zero]

theorem first (v w : H p) (a b : F) :
    (flip p g ((arm p v a, arm p w b),Cascade.vac p u)).1 =
      (arm p (proj p g v) a, arm p (proj p g w) b) :=
  Prod.ext (ready_input p g v a) (ready_input p g w b)

theorem second (v w : H p) (a b : F) :
    (flip p g ((arm p v a, arm p w b),Cascade.vac p u)).2 =
      (arm p (D p v (proj p g v)) a, arm p (D p w (proj p g w)) b) :=
  Prod.ext (off_input p g v a) (off_input p g w b)


local notation "Ar" => ffDRPPhaseArmed
theorem armed_off : off p g (Ar p g) = Ar p g := by
  have he : proj p g (Ar p g) = Z p := by
    rw [proj,omegaHaarCompletion_pair_comm _ (R p g),(ff_drp_phase_release_gram p g).2.2.2.1,
      mul_zero,omegaHaarCompletion_scale_zero]
  have h := recover p g (Ar p g)
  rwa [he,omegaHaarCompletion_zero_add] at h

theorem armed_control :
    let x : Bank p u := (arm p (Ar p g) 𝟙, arm p (Ar p g) 𝟘)
    let y := flip p g (x,Cascade.vac p u)
    meter p g u x = 𝟘 ∧ y.2 = x ∧ J*(form p u y.2 y.2).1 = 𝟙 := by
  have e : lamp p g (Ar p g) = 𝟘 := by
    have hz : omegaHaarCompletion_reminimize p (lampCut g) (Ar p g) = Z p :=
      (ff_drp_phase_release_initial_dark p g).2
    rw [lamp,hz,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
  let x : Bank p u := (arm p (Ar p g) 𝟙, arm p (Ar p g) 𝟘)
  have he : (flip p g (x,Cascade.vac p u)).2 = x := by
    have h := second p g (Ar p g) (Ar p g) 𝟙 𝟘
    change (flip p g (x,Cascade.vac p u)).2 = (arm p (off p g (Ar p g)) 𝟙,arm p (off p g (Ar p g)) 𝟘) at h
    rwa [armed_off] at h
  refine ⟨?_,he,?_⟩
  · change meter p g o (arm p (Ar p g) 𝟙) + meter p g o (arm p (Ar p g) 𝟘) = 𝟘
    rw [arm_meter,arm_meter,e,mul_zero,mul_zero,zero_add]
  · change J*(form p u (flip p g (x,Cascade.vac p u)).2 (flip p g (x,Cascade.vac p u)).2).1 = 𝟙
    rw [he]
    change J*((form p o (arm p (Ar p g) 𝟙) (arm p (Ar p g) 𝟙)).1 +
      (form p o (arm p (Ar p g) 𝟘) (arm p (Ar p g) 𝟘)).1) = 𝟙
    rw [arm_form,arm_form,(ff_drp_phase_release_gram p g).1,one_mul,one_mul,zero_mul,zero_mul,
      add_zero,left_distrib,mul_one,c109_half_double]

end CNNA.PaperEUnit.Tag
