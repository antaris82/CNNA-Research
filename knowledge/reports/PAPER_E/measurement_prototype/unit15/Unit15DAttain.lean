import Unit15DAttainLine
import Unit15Observable
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Detector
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
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "M" => PE.var (s (s (s o)))
local notation "K" => kernel
theorem supply_real (v w : H p) (a b c d : F) (n : TreeN) (x y : F) :
    (form p n (supply p v a b n x) (supply p w c d n y)).2 = 𝟘 := by
  induction n generalizing x y with
  | nil =>
    change (externalHermitian p (arm p v x) (arm p w y)).2 = 𝟘
    rw [externalHermitian_coordinates]
    change B p (S p x v) (Z p) + -B p (Z p) (S p y w) = 𝟘
    rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right,
      neg_zero,add_zero]
  | cons i n ih =>
    change (form p n (supply p v a b n (x*a)) (supply p w c d n (y*c))).2 +
        (form p n (supply p v a b n (x*b)) (supply p w c d n (y*d))).2 = 𝟘
    rw [ih,ih,add_zero]

variable (n : TreeN)

theorem normalized_dark : K p n (dark p g n) (dark p g n) = 𝟙 :=
  normalized_kernel p g _ (ready_live p g) _ _ (by rw [mul_one,mul_zero,add_zero]) n

def Attains (f : Bank p n → Bank p n) : Prop :=
  let d := f (dark p g n)
  Channels p n (accepted p n d) (rejected p n d) ∧
  accepted p n d d d = 𝟘 ∧
  ∀ (v : H p), Live p g v → ∀ a b : F, a*a+b*b=𝟙 →
      let y := f (supply p v a b n 𝟙)
      accepted p n d y y = outcome p g v a b n

theorem attain (f : Bank p n → Bank p n)
    (hf : ∀ x y, form p n (f x) (f y) = form p n x y) : Attains p g n f := by
  let d := f (dark p g n)
  have hk (x y : Bank p n) : K p n (f x) (f y) = K p n x y := by
    rw [kernel,hf,kernel]
  have hd : K p n d d = 𝟙 := (hk _ _).trans (normalized_dark p g n)
  have h := realize p n d hd
  refine ⟨h,?_,?_⟩
  · have hu0 := h.split d d
    rw [rejected,onto_kernel p n d hd,(compressed p n d hd d).1] at hu0
    exact add_right_cancel (hu0.trans (zero_add _).symm)
  · intro v hv a b hab
    let x := supply p v a b n 𝟙
    have hu := h.split (f x) (f x)
    have hi : imag p n d (f x) = 𝟘 := by
      dsimp only [imag,d,x,dark]
      rw [hf,supply_real,mul_zero]
    rw [rejected,onto_kernel p n d hd,onto_pair,hi,mul_zero,add_zero,hk x x] at hu
    have hvv : K p n x x = 𝟙 := normalized_kernel p g v hv a b hab n
    rw [hvv] at hu
    have hb : K p n d (f x)*K p n d (f x) =
        repeatProduct (a*a) n*(𝟙 + -lamp p g v) := by
      dsimp only [d,x]
      rw [hk]
      exact overlap p g v hv a b n
    rw [hb] at hu
    exact add_right_cancel (hu.trans (actual_yield p g v hv a b hab n).symm)

theorem before_scan : Attains p g n id := attain p g n id (fun _ _ => rfl)

theorem after_scan : Attains p g n (scan p g n id) :=
  attain p g n _ (unitary p g n).inner
end CNNA.PaperEUnit.Detector
