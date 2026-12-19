import NativeSourceRecordBirthDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.SourceRecordBirth
namespace CNNA.AutonomousSplice

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "U" => cl104U p g c.k
local notation "q" => cl104Beta b
local notation "a" => cl104A b
local notation "H" => ewBridgeOutletStep p g c.k b
local notation "T" => CNNA.ClosedReturn.round p c b
local notation "BK" => CNNA.ClosedReturn.bank p c
local notation "RC" => CNNA.ClosedReturn.record p c
local notation "Z" => capture p c b 𝟘 𝟘 𝟙

theorem delayed_capture : BK Z = -q ∧ RC Z = a := by
    obtain ⟨hb,hr,_,_⟩ := capture_reads p c b 𝟘 𝟘 𝟙
    unfold midBank at hb hr
    simp only [mul_zero,neg_zero,add_zero,zero_add,mul_one] at hb hr
    exact ⟨hb,hr⟩

theorem cross_defect :
    B p (H U) (T Z) + -(B p U Z) = (a+a)*a*q*(𝟙 + -a) := by
    have hu := cl104_step_u p g c.k c.ko c.ki b
    rw [hu,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left]
    change a*BK (T Z)+q*RC (T Z)+ -(BK Z) = _
    obtain ⟨hr,_,hb⟩ := CNNA.ClosedReturn.round_reads p c b Z
    obtain ⟨hz,hw⟩ := delayed_capture p c b
    unfold CNNA.ClosedReturn.drive at hb
    rw [hb,hr,capture_right_slot,hz,hw,mul_zero,neg_zero,add_zero,neg_neg]
    let i := PE.var o
    let j := PE.var (s o)
    have h := polyCheck_sound (lookup [a,q])
        (show polyCheck (i*(i*(i*(-j)+ -(j*i)))+j*(j*(-j)+i*i)+(j*j+i*i)*j)
            ((i+i)*i*j*(PE.one+ -i)) = true from by decide +kernel)
    change a*(a*(a*(-q)+ -(q*a)))+q*(q*(-q)+a*a)+(q*q+a*a)*q =
        (a+a)*a*q*(𝟙 + -a) at h
    rw [cl104_beta_sq,one_mul] at h
    exact h

theorem defect_nonzero : (a+a)*a*q*(𝟙 + -a) ≠ 𝟘 := by
    have ha := amplitude_ne b
    have hq := cl104_beta_ne_zero b
    have hg : (𝟙 : F) + -a ≠ 𝟘 := by
        intro he
        have hu := congrArg (fun w : F => w+a) he
        rw [add_assoc,neg_add_cancel,add_zero,zero_add] at hu
        have hh := cl104_beta_sq b
        rw [← hu,one_mul] at hh
        have hz := congrArg (fun w : F => w+ -𝟙) hh
        rw [add_assoc,add_neg_cancel,add_zero] at hz
        exact TreeR.mul_ne_zero' hq hq hz
    exact TreeR.mul_ne_zero'
        (TreeR.mul_ne_zero' (TreeR.mul_ne_zero' (doubled_ne a ha) ha) hq) hg

theorem no_pair_preserving_splice (S : V p → V p)
    (hpair : ∀ x y, B p (S x) (S y) = B p x y)
    (hbank : S U = H U)
    (hreturn : S Z = T Z) : False := by
    have h := cross_defect p c b
    rw [← hbank,← hreturn,hpair,add_neg_cancel] at h
    exact defect_nonzero b h.symm

theorem no_common_step (S : V p → V p)
    (hpair : ∀ x y, B p (S x) (S y) = B p x y)
    (hstart : ∀ x y t, S (source p c x y t) = H (source p c x y t))
    (hnext : ∀ x y t, S (capture p c b x y t) = T (capture p c b x y t)) : False := by
    have h := hstart 𝟙 𝟘 𝟘
    unfold source at h
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero,
        omegaHaarCompletion_add_zero] at h
    exact no_pair_preserving_splice p c b S hpair h (hnext 𝟘 𝟘 𝟙)

end CNNA.AutonomousSplice
