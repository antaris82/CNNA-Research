import LiveStability
import Res17Neighbourhood

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless

open CNNA.SixArm (Site)

namespace CNNA.CapacityComparison

/- The parameter b and total energy budget m are identical on both sides.
   RadiativeBound.cap is an intermediate bound. Its final bound is envelope. -/
local notation "F" => TreeR QStar
local notation "two" => ((𝟙 : F) + 𝟙)
local notation "f" => DurationBound.four

private theorem normalize (q m : F) :
    (f*q+(q+q))+(f*f+f*q)*(f*m*m) =
        (f*q+two*q)+(f*q+f*f)*f*(m*m) := by
    rw [right_distrib (𝟙 : F) 𝟙 q,one_mul,add_comm (f*f) (f*q),
        mul_assoc f m m,mul_assoc (f*q+f*f) f (m*m)]

theorem same_cap (b : TreeN) (m : F) :
    RadiativeBound.cap b m = Radiative.capacity b m :=
    normalize (cl104Beta b * cl104Beta b) m

theorem envelope_identity (b : TreeN) (m : F) :
    let q := cl104Beta b * cl104Beta b
    RadiativeBound.envelope b m = (f*q+q*q) + two * Radiative.capacity b m := by
    rw [RadiativeBound.envelope,same_cap,right_distrib (𝟙 : F) 𝟙,one_mul]

theorem strict_doubling (b : TreeN) (m : F) :
    two * Radiative.capacity b m < RadiativeBound.envelope b m := by
    let q := cl104Beta b * cl104Beta b
    have hq : 𝟘 < q := RadiativeBound.weight_pos b
    have h₁ : 𝟘 < f*q := by
        have h : (𝟘 : F) < 𝟙 := by
            rw [← ofQ_zero,← ofQ_one]
            exact TreeR.ofQ_lt_ofQ TOField.zero_lt_one
        have h₂ : (𝟘 : F) < two := by
            have hh := TreeR.add_lt_add_right 𝟙 h
            rw [zero_add] at hh
            exact TreeR.lt_trans h hh
        have hh := TreeR.add_lt_add_right two h₂
        rw [zero_add] at hh
        exact TreeR.mul_pos (TreeR.lt_trans h₂ hh) hq
    have h₂ := TreeR.lt_of_lt_of_le h₁ (RadiativeBound.add_bound (omegaReal_square_nonneg q))
    have hh := TreeR.add_lt_add_right (two * Radiative.capacity b m) h₂
    rw [zero_add] at hh
    rw [envelope_identity]
    exact hh

theorem positive_input (b : TreeN) (m e : F) (he : 𝟘 < e) :
    two * (Radiative.capacity b m * e) < RadiativeBound.envelope b m * e := by
    have ht := TreeR.mul_lt_mul_of_pos_left he (strict_doubling b m)
    rw [mul_comm e,mul_comm e,mul_assoc two] at ht
    exact ht

local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "E" => omegaHaarCompletion_energy
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

theorem compared_bounds (p : OmegaNode TreeN.zero) (c : Site) (b : TreeN)
    (r u : F) (z : V p) (m : F)
    (hm : E p (A p (LoadedContact.loaded p c r u) z) ≤ m) (n : TreeN) :
    let x := A p (LoadedContact.loaded p c r u) z
    let y := Radiative.orbit p c b x n
    let q := cl104Beta b * cl104Beta b
    let release := ClosedReturn.activeEnergy p c.toPorts y + Radiative.occupation p c y n
    let debit := LoadedContact.charge p c x + -LoadedContact.charge p c y
    (q+q)*debit ≤ (q+q)*release ∧
        (q+q)*release ≤ Radiative.capacity b m * E p z ∧
        two * (Radiative.capacity b m * E p z) ≤ RadiativeBound.envelope b m * E p z := by
    let q := cl104Beta b * cl104Beta b
    have hq : 𝟘 ≤ q := TreeR.le_of_lt (RadiativeBound.weight_pos b)
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (c109_add_nonneg hq hq)
        (Radiative.charge_bound p c b (A p (LoadedContact.loaded p c r u) z) n)
    have h₂ := Radiative.relative_stability p c b r u z m hm n
    rw [right_distrib (𝟙 : F) 𝟙,one_mul] at h₂
    have h₃ := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p z)
        (TreeR.le_of_lt (strict_doubling b m))
    rw [mul_comm (E p z),mul_comm (E p z),mul_assoc two] at h₃
    exact ⟨h₁,h₂,h₃⟩

/- Recover both conclusions of RadiativeBound.all_times using the improved
   estimate, without assuming the proof of that theorem. -/
theorem recover_all_times (p : OmegaNode TreeN.zero) (c : Site) (b : TreeN)
    (m r u : F) (z : V p)
    (hm : E p (A p (LoadedContact.loaded p c r u) z) ≤ m) (n : TreeN) :
    let x := A p (LoadedContact.loaded p c r u) z
    let y := Radiative.orbit p c b x n
    let q := cl104Beta b * cl104Beta b
    (q+q)*(ClosedReturn.activeEnergy p c.toPorts y + Radiative.occupation p c y n)
        ≤ RadiativeBound.envelope b m * E p z ∧
    (q+q)*LoadedContact.charge p c x ≤ (q+q)*LoadedContact.charge p c y +
        RadiativeBound.envelope b m * E p z := by
    let x := A p (LoadedContact.loaded p c r u) z
    let y := Radiative.orbit p c b x n
    let q := cl104Beta b * cl104Beta b
    obtain ⟨hd,ha,ht⟩ := compared_bounds p c b r u z m hm n
    have hc := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (Radiative.capacity_pos b m))
        (omegaHaarCompletion_energy_nonneg p z)
    rw [mul_zero] at hc
    rw [right_distrib (𝟙 : F) 𝟙,one_mul] at ht
    have hb := TreeR.le_trans ha (TreeR.le_trans (RadiativeBound.add_bound hc) ht)
    have h := TreeR.add_le_add_left ((q+q)*LoadedContact.charge p c y) (TreeR.le_trans hd hb)
    rw [← left_distrib,add_left_comm,add_neg_cancel,add_zero] at h
    exact ⟨hb,h⟩

end CNNA.CapacityComparison
