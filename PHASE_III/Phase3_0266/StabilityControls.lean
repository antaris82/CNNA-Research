import Phase3_0266.StabilityCut
import Phase3_0265.CycleControls
import Phase3_0250.CL160NativeSourceRecordBirth

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.SixArm (Site)
open CNNA.LoadedContact (pulse loaded input_pair)
open CNNA.Radiative
open CNNA.ContactTreeN (turn turn_one)

namespace CNNA.RadiativeStability

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "abs" => SComplex.absR
local notation "two" => (𝟙+𝟙 : F)

set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "O" => orbit p c b
local notation "P" => pulse p c
local notation "M" => L (s (s (s o)))
local notation "H" => DonorReload.next p c b
local notation "X" => DonorReload.twoInput p c b
local notation "q" => cl104Beta b

theorem pulse_distance (r u t v : F) (d : TreeN) :
    dist p (P r u t d) (P r u v d) = abs (t+ -v) := by
    have he : E p (D p (P r u t d) (P r u v d)) = (t+ -v)*(t+ -v) := by
        rw [ff_wd_difference_energy,← omegaHaarCompletion_pair_self p (P r u t d),
            ← omegaHaarCompletion_pair_self p (P r u v d),input_pair,input_pair,input_pair]
        let R := PE.var o
        let U := PE.var (s o)
        let T := PE.var (s (s o))
        let V₀ := PE.var (s (s (s o)))
        exact fast_sound (lookup [r,u,t,v]) (show fastCheck
            ((R*R+U*U+T*T)+(R*R+U*U+V₀*V₀)+ -((R*R+U*U+T*V₀)+(R*R+U*U+T*V₀)))
            ((T+ -V₀)*(T+ -V₀)) = true from by decide +kernel)
    unfold dist r85D_energyNorm
    rw [he,r85D_sqrt_square_absR]

theorem residual_value (r t : F) (d n : TreeN) :
    B p (L o) (O (P r 𝟙 t d) (s (s d)+n)) = (turn t).1*r := by
    rw [isolate,one_mul]
    change (turn t).1*r + -((turn t).2*𝟘) = _
    rw [mul_zero,neg_zero,add_zero]

theorem matched_depleted (d n : TreeN) :
    B p (L o) (O (P 𝟙 𝟙 𝟙 d) (s (s d)+n)) = 𝟘 := by
    rw [residual_value,turn_one,mul_one]
    rfl

theorem overdrive_retains (t : F) (ht : 𝟙 < t) (d n : TreeN) :
    B p (L o) (O (P 𝟙 𝟙 t d) (s (s d)+n)) ≠ 𝟘 := by
    rw [residual_value,mul_one]
    intro h
    have hsq := (ChargeTurn.veto_square (turn_law t)).1 h
    have hp := TreeR.lt_trans TreeR.zero_lt_one ht
    have hh := TreeR.mul_lt_mul_of_pos_left hp ht
    rw [mul_one,hsq] at hh
    exact TreeR.lt_irrefl _ (TreeR.lt_trans ht hh)

theorem arbitrarily_close_non_depletion (e : F) (he : 𝟘 < e) (d : TreeN) :
    ∃ t : F, dist p (P 𝟙 𝟙 t d) (P 𝟙 𝟙 𝟙 d) < e ∧
        ∀ n, B p (L o) (O (P 𝟙 𝟙 t d) (s (s d)+n)) ≠ 𝟘 := by
    let z := c109Half*e
    have hz : 𝟘 < z := TreeR.mul_pos c109_half_pos he
    have hzz : z+z = e := by unfold z; rw [← right_distrib,c109_half_double,one_mul]
    have hze : z < e := by
        have hh := TreeR.add_lt_add_right z hz
        rwa [zero_add,hzz] at hh
    let t := 𝟙+z
    have ht : 𝟙 < t := by
        have h := TreeR.add_lt_add_right (𝟙:F) hz
        rwa [zero_add,add_comm] at h
    refine ⟨t,?_,fun n => overdrive_retains p c b t ht d n⟩
    rw [pulse_distance]
    change abs (𝟙+z+ -𝟙) < e
    rw [add_comm (𝟙:F) z,add_assoc,add_neg_cancel,add_zero,
        SComplex.absR_of_nonneg (TreeR.le_of_lt hz)]
    exact hze

theorem wrong_sign (r : F) (d n : TreeN) :
    B p (L o) (O (P r 𝟙 (-𝟙) d) (s (s d)+n)) = 𝟘 ∧
        bank p c.toPorts (sent p c r 𝟙 (-𝟙)) = -r := by
    constructor
    · rw [residual_value,DonorReload.turn_negative_one,zero_mul]
    · have h := (discharge p c r 𝟙 (-𝟙)).2.1
      rw [one_mul,DonorReload.turn_negative_one] at h
      change _ = (-𝟙)*r+𝟘*𝟘 at h
      rwa [neg_mul,one_mul,zero_mul,add_zero] at h

theorem donor_difference :
    D p (X q) (X 𝟘) = S p q M := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right]
    unfold DonorReload.twoInput
    rw [DonorReload.prepared_read,DonorReload.prepared_read,zero_mul,add_zero,
        omegaHaarCompletion_pair_scale_right]
    simp only [add_comm,add_assoc,add_left_comm,neg_add,add_neg_cancel,zero_add]

theorem donor_distance : dist p (X q) (X 𝟘)*dist p (X q) (X 𝟘) = q*q := by
    rw [dist_sq,donor_difference,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self,
        LoadedContact.same,mul_one]

theorem funded_detection_gap :
    𝟘 < debit p c (H (X q)) ∧ debit p c (H (X 𝟘)) < 𝟘 ∧
        fresh p c.toPorts (Radiative.step p c b (H (X 𝟘))) < 𝟘 :=
    ⟨DonorReload.second_debit_positive p c b,DonorReload.zero_donor_debit_negative p c b,
        DonorReload.zero_donor_still_emits p c b⟩

theorem arbitrarily_small_donor (k : TreeN) :
    ∃ b : TreeN, dist p (DonorReload.twoInput p c b (cl104Beta b)) (DonorReload.twoInput p c b 𝟘) *
        dist p (DonorReload.twoInput p c b (cl104Beta b)) (DonorReload.twoInput p c b 𝟘) ≤ ofQ (eps (K := QStar) k) ∧
        𝟘 < debit p c (DonorReload.next p c b (DonorReload.twoInput p c b (cl104Beta b))) ∧
        debit p c (DonorReload.next p c b (DonorReload.twoInput p c b 𝟘)) < 𝟘 := by
    obtain ⟨b,hb⟩ := CNNA.SourceRecordBirth.beta_square_limit k
    have h := (hb b (TreeN.le_refl _)).1
    rw [zero_add] at h
    refine ⟨b,?_,(funded_detection_gap p c b).1,(funded_detection_gap p c b).2.1⟩
    rwa [donor_distance]

end CNNA.RadiativeStability
