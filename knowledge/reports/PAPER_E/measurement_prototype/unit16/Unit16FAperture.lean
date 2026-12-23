import Unit16FMarginal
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

local notation "T" => (𝟙+𝟙:F)
local notation "lt" => TreeN.PathLT
local notation "res" => omegaHaarCompletion_residual

def held (v : H p) := E p (res p (lampCut g) v)

theorem split (v : H p) : lamp p g v + held p g v = E p v :=
  (omegaHaarCompletion_reminimize_pythagoras p (lampCut g) v).symm

theorem written_norm : B p (Q p g u) (Q p g u) = T := by
  rw [← pulse_fires,pulse_pair]
  exact ready_norm p g

theorem slot_norm (a b : F) :
    E p (localCell p g a b) = (a*a+b*b)*T := by
  rw [localCell,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left]
  simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right,ready_record,ready_norm,written_norm,
    show B p (Q p g u) (R p g) = 𝟘 by rw [omegaHaarCompletion_pair_comm,ready_record],
    mul_zero,add_zero,zero_add]
  rw [right_distrib,← mul_assoc,← mul_assoc]

theorem slot_cost (a b : F) :
    b*b + held p g (localCell p g a b) = (a*a+b*b)*T := by
  have h := split p g (localCell p g a b)
  rwa [slot_lamp,slot_norm] at h

theorem reserves : held p g (R p g) = T ∧ held p g (Q p g u) = 𝟙 := by
  have h := split p g (R p g)
  have k := split p g (Q p g u)
  rw [lamp_ready,ready_energy,zero_add] at h
  rw [lamp_record,← omegaHaarCompletion_pair_self,written_norm] at k
  exact ⟨h,add_left_cancel k⟩

def onWeight (n j : TreeN) (x : Bank p (s n)) := weight p (s n) (keep p (s n) (s j) x)

def remaining (n j : TreeN) (x : Bank p (s n)) :=
  (weight p (s n) x + -onWeight p n j x)*held p g (R p g) +
    onWeight p n j x*held p g (Q p g u)

theorem reserve_identity (n j : TreeN) (x : Bank p (s n)) :
    onWeight p n j x + remaining p g n j x = (form p (s n) x x).1 := by
  have t := reserves p g
  rw [remaining,t.1,t.2,mul_one,add_left_comm,left_distrib,mul_one,add_add_add_comm,
    add_assoc (weight p (s n) x),neg_add_cancel,add_zero,weight,← right_distrib,c109_half_double,one_mul]

theorem before {n j : TreeN} (hj : lt j n) (x : Bank p u) :
    onWeight p n j (extend p n x) = 𝟘 := by
  have hv : keep p (s n) (s j) (extend p n x) = vac p (s n) :=
    Prod.ext (single_path p n j hj x.1).1 (single_path p n j hj x.2).1
  rw [onWeight,hv,weight,vac_inner]
  exact mul_zero _

theorem one_debit {n j : TreeN} (hj : lt j n) (a b : F) :
    b*b + remaining p g n j (state p g n a b) =
      remaining p g n j (extend p n (start p g a b)) := by
  have h := reserve_identity p g n j (state p g n a b)
  have k := reserve_identity p g n j (extend p n (start p g a b))
  have hk : lt (s j) (s n) := TreeN.lt_succ_of_le (TreeN.succ_le_of_lt hj)
  have he := (reversible p g n).inner (extend p n (start p g a b)) (extend p n (start p g a b))
  rw [onWeight,marginal p g hk] at h
  rw [before p hj,zero_add] at k
  exact h.trans ((congrArg Prod.fst he).trans k.symm)

end CNNA.PaperEUnit.Cascade
