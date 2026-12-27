import Phase3_0265.PreludeFunding
import Phase3_0266.EnergyExchange
import Phase3_0264.BankLeakage
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.ClosedReturn CNNA.SixArm
open CNNA.Radiative.DonorReload

namespace CNNA.FundedRead

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
variable (p : N) (c : Site) (b : TreeN)
local notation "H" => Radiative.DonorReload.next p c b
local notation "U" => Radiative.DonorReload.run p c b
local notation "G" => Radiative.step p c b
local notation "C" => Radiative.contact p c
local notation "I" => slot p c.toPorts
local notation "K" => bank p c.toPorts
local notation "Y" => record p c.toPorts
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def signal (x : V p) : F := fresh p c.toPorts (G x)
def traceCoeff : F := a*(𝟙+a)
def tap (x : V p) (j : TreeN) : F :=
    B p (R (s j)) (P p (Radiative.SiblingCapture.recordCut c) x)
def square (u : F) : F := u*u

local notation "f" => signal p c b
local notation "t" => traceCoeff b
local notation "Z" => tap p c

private theorem unit_elim : q*q = 𝟙+ -(a*a) := by
    rw [← cl104_beta_sq b,add_assoc,add_neg_cancel,add_zero]

private theorem inverse_poly (u k v i : F) :
    let w := 𝟙+ -(u*u)
    let e := u*k + -(w*v) + u*i
    u*(𝟙+u)*(e+ -i) + -(u*(u*e+ -i) + -(w*(k+u*v))) = k := by
    let x := PE.var o
    let y := PE.var (s o)
    let z := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let w := PE.one+ -(x*x)
    let e := x*y+ -(w*z)+x*l
    exact fast_sound (lookup [u,k,v,i]) (show fastCheck
        (x*(PE.one+x)*(e+ -l) + -(x*(x*e+ -l) + -(w*(y+x*z)))) y = true from by decide +kernel)

theorem before (x : V p) : q*K (H x) = a*f x + -I x := by
    rw [next_bank]
    exact Radiative.bank_identity p c b x

theorem signal_core (x : V p) :
    f x = a*(q*K (C x)) + -((q*q)*Y x) + a*I x := by
    unfold signal
    rw [Radiative.step,(round_reads p c.toPorts b (C x)).2.1,drive,
        (Radiative.preserve p c x).1,(Radiative.preserve p c x).2.1,
        left_distrib,mul_neg,mul_left_comm q a,mul_assoc q q]

theorem after (x : V p) (h : I (H x) = 𝟘) :
    q*K (C x) = t*(f x+ -I x) + -f (H x) := by
    have hc : C (H x) = H x := by
        rw [Radiative.contact,LoadedContact.control,h,mul_zero,
            ContactTreeN.turn_zero,r174AmbientRotation_one]
    have hy : Y (H x) = q*K (C x) + a*Y x := by
        rw [next_return,Radiative.step,(round_reads p c.toPorts b (C x)).1,
            (Radiative.preserve p c x).1]
    rw [signal_core p c b (H x),hc,h,mul_zero,add_zero,before,hy,
        signal_core p c b x,unit_elim]
    exact (inverse_poly a (q*K (C x)) (Y x) (I x)).symm

theorem debit (x : V p) (h : I (H (H x)) = 𝟘) :
    (q*q)*RadiativeEnergy.graphDebit p c (H x) (C (H x)) =
        square (t*(f (H x)+ -I (H x)) + -f (H (H x))) + -square (a*f x + -I x) := by
    rw [RadiativeEnergy.operational_exchange,← after p c b (H x) h,← before p c b x]
    unfold RadiativeEnergy.bankGain RadiativeEnergy.square square
    rw [left_distrib,mul_neg,mul_mul_mul_comm q q,mul_mul_mul_comm q q]

theorem three_taps (x : V p) (j : TreeN) :
    let z := U x (s (s (s o))+j)
    Z z (s (s j)) = f x ∧ Z z (s j) = f (H x) ∧ Z z j = f (H (H x)) := by
    have h₀ := permanent p c b x o (s (s j))
    have h₁ := permanent p c b x (s o) (s j)
    have h₂ := permanent p c b x (s (s o)) j
    rw [TreeN.add_succ,← TreeN.succ_add,TreeN.add_succ,← TreeN.succ_add] at h₀
    rw [TreeN.add_succ,← TreeN.succ_add] at h₁
    exact ⟨h₀,h₁,h₂⟩

theorem protected_debit (x : V p) (j : TreeN) (h : I (H (H x)) = 𝟘) :
    let z := U x (s (s (s o))+j)
    (q*q)*RadiativeEnergy.graphDebit p c (H x) (C (H x)) =
        square (t*(Z z (s j)+ -I (H x)) + -Z z j) + -square (a*Z z (s (s j)) + -I x) := by
    obtain ⟨h₀,h₁,h₂⟩ := three_taps p c b x j
    dsimp only
    rw [h₀,h₁,h₂]
    exact debit p c b x h

end CNNA.FundedRead
