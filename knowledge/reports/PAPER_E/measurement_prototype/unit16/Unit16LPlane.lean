import Unit16LAngle
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
namespace CNNA.PaperEUnit.Limits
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
local notation "X" => PE.var o
local notation "Y" => PE.var (s o)
local notation "W" => PE.var (s (s o))
local notation "M" => PE.var (s (s (s o)))
local notation "T" => PE.var (s (s (s (s o))))
local notation "K" => kernel

variable (p : N) (g : FFLateralSite)

def cell (a b : F) := A p (S p a (R p g)) (S p b (Q p g u))

theorem record_self : B p (Q p g u) (Q p g u) = (𝟙:F)+𝟙 := by
  have he : contact p g 𝟙 𝟙 (R p g) = Q p g u :=
    contact_fire p g 𝟙 𝟙 (by rw [mul_one];exact TreeR.le_refl _)
  rw [← he,contact_pair,ready_norm]

theorem gram_plane (a b c d : F) :
    B p (cell p g a b) (cell p g c d) = (a*c + b*d)*(𝟙+𝟙) := by
  have hx : B p (R p g) (Q p g u) = 𝟘 := ready_record p g u
  have hy : B p (Q p g u) (R p g) = 𝟘 :=
    (omegaHaarCompletion_pair_comm _ _ _).trans hx
  simp only [cell,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hx,hy,
    ready_norm,record_self,mul_zero,add_zero,zero_add]
  rw [right_distrib,← mul_assoc,← mul_assoc,mul_comm c a,mul_comm d b]

theorem gram_ready (a b : F) : B p (R p g) (cell p g a b) = a*(𝟙+𝟙) := by
  have hx : B p (R p g) (Q p g u) = 𝟘 := ready_record p g u
  rw [cell,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
     omegaHaarCompletion_pair_scale_right,hx,mul_zero,add_zero,ready_norm]

theorem live_cell {a b : F} (h : a*a + b*b = 𝟙) : Live p g (cell p g a b) := by
  refine ⟨.add (.scale a (.ready trivial)) (.scale b (.old o)),?_⟩
  rw [← omegaHaarCompletion_pair_self,gram_plane,h,one_mul]

theorem cell_lamp (a b : F) : lamp p g (cell p g a b) = b*b :=
  DotActiveDetector.lamp_form p g a b u

theorem cube_cell {r t : F} (h : r*r+t*t=𝟙) (hr : 𝟘 < r) (ht : 𝟘 < t) :
    lamp p g (renew p g 𝟙 (cell p g r t)) = target r*target r := by
  have hg := (lower_data h hr ht).1
  have he := unit_cube p g (live_cell p g h)
  have ht' : 𝟙 + -(t*t) = r*r := by rw [← h,add_assoc,add_neg_cancel,add_zero]
  have hw : r*r*(r*r*(r*r)) = residual r*residual r := by
    unfold residual
    rw [mul_mul_mul_comm r (r*r) r (r*r)]
  rw [cell_lamp,ht',hw] at he
  rw [← he,add_left_comm] at hg
  have hh := add_left_cancel (a := (𝟙:F)) (hg.trans (add_zero _).symm)
  exact add_right_cancel (c := -lamp p g (renew p g 𝟙 (cell p g r t))) (by
    rw [add_neg_cancel,hh])

variable {p} {n : TreeN} {f : H p → Bank p n}

theorem point (hf : Protocol p n f) (a b : F) :
    K p n (f (R p g)) (f (cell p g a b)) = a := by
  rw [realgram hf,gram_ready,mul_left_comm,left_distrib,mul_one,c109_half_double,mul_one]

theorem overlap_plane (hf : Protocol p n f) (a b c d : F) :
    K p n (f (cell p g a b)) (f (cell p g c d)) = a*c+b*d := by
  rw [realgram hf,gram_plane,mul_left_comm,left_distrib J,mul_one,c109_half_double,mul_one]

end CNNA.PaperEUnit.Limits
