import Unit16Angle
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration LocalStar.Rootless.Run2B05
open CNNA.DotActiveDetector CNNA.PaperFNativeBinary CNNA.PaperEPrototype LocalStar.Rootless.PortBridge
namespace CNNA.PaperEUnit.Exchange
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
local notation "O" => ffFoilAdjacentCoord o
local notation "W" => ofQ quarterQ
local notation "Y" => ofQ threeQuarterQ
variable (p : N) (g : FFLateralSite)

def residual (n : TreeN) := repeatProduct Y n
def stored (n : TreeN) := lamp p g (driven p g n)

theorem split (n : TreeN) : ∃ w, Stored p g w ∧
    driven p g n = A p (S p (residual n) (R p g)) w := by
  induction n with
  | nil =>
    have h : Stored p g (S p 𝟘 (Q p g (s o))) := .scale 𝟘 (.old o)
    rw [omegaHaarCompletion_scale_zero] at h
    refine ⟨_,h,?_⟩
    change R p g = A p (S p 𝟙 (R p g)) (Z p)
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero]
  | cons i n ih =>
    obtain ⟨w,hw,hv⟩ := ih
    have hc : Stored p g (contact p g 𝟙 W w) := contact_span p g 𝟙 W hw False.elim
    refine ⟨_,.add (.scale (residual n*O.2) (.old o)) hc,?_⟩
    change contact p g 𝟙 W (driven p g n) = A p (S p (Y*residual n) (R p g)) _
    rw [hv,contact_add,contact_scale,initial_contact,omegaHaarCompletion_scale_add,
      omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,omegaHaarCompletion_add_assoc,
      mul_comm (residual n) Y]
    rfl

theorem ledger (n : TreeN) : stored p g n + residual n * residual n = 𝟙 := by
  obtain ⟨w,hw,e⟩ := split p g n
  exact split_balance p g (driven_live p g n).2 _ hw e

theorem surviving (n : TreeN) : J*B p (R p g) (driven p g n) = residual n := by
  obtain ⟨w,hw,e⟩ := split p g n
  rw [e,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      stored_orthogonal p g hw,add_zero,ready_norm,mul_left_comm,left_distrib,mul_one,
      c109_half_double,mul_one]

theorem newest (n : TreeN) :
    J * B p (Q p g (s o)) (driven p g (s n)) = residual n * O.2 := by
  obtain ⟨w,hw,e⟩ := split p g n
  have he : B p (Q p g (s o)) (Q p g (s o)) = 𝟙 + 𝟙 := by
    have ht := record_pair p g (s o) (s o)
    have hl : lampPair p g (Q p g (s o)) (Q p g (s o)) = 𝟙 := by
      rw [lampPair,omegaHaarCompletion_pair_self]
      exact lamp_record p g (s o)
    rwa [hl] at ht
  change J*B p (Q p g (s o)) (contact p g 𝟙 W (driven p g n)) = _
  rw [e,contact_add,omegaHaarCompletion_pair_add_right,stored_no_repeat p g _ _ hw,add_zero,
     contact_scale,initial_contact,omegaHaarCompletion_pair_scale_right,
     omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
     omegaHaarCompletion_pair_scale_right,show u = s o from rfl,he,omegaHaarCompletion_pair_comm _ _ (R p g),
     ready_record,mul_zero,zero_add,mul_left_comm,mul_left_comm J O.2,
     left_distrib J,mul_one,c109_half_double,mul_one]

theorem at_age (n j : TreeN) :
    J * B p (Q p g (s j)) (driven p g (s n + j)) = residual n * O.2 := by
  induction j with
  | nil => change J*B p (Q p g (s o)) (driven p g (s n + o)) = _;rw [TreeN.add_zero]; exact newest p g n
  | cons i j ih =>
    cases i
    change J*B p (Q p g (s (s j))) (driven p g (s n + s j)) = _
    rw [TreeN.add_succ]
    change J*B p (Q p g (s (s j))) (contact p g 𝟙 W (driven p g (s n+j))) = _
    rw [← contact_old p g 𝟙 W j,contact_pair]
    exact ih

end CNNA.PaperEUnit.Exchange
