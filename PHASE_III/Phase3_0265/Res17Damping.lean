import Phase3_0265.Res17Loss

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pilot loaded)
open CNNA.ContactTreeN (turn)
open CNNA.DurationBound (gap)
open CNNA.Radiative

namespace CNNA.RadiativeBound

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "H" => bank p c.toPorts
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "O" => orbit p c b
local notation "P" => contact p c
local notation "G" => step p c b
local notation "R" => fresh p c.toPorts
local notation "J" => occupation p c
local notation "Y" => record p c.toPorts
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "Z" => TailLedger.incoming p c.toPorts b
local notation "q" => cl104Beta b
local notation "a" => cl104A b
local notation "f" => DurationBound.four
local notation "w" => q*q

theorem weight_pos : 𝟘 < w := by
    rw [cl104_beta_sq_rational,← ofQ_zero]
    exact TreeR.ofQ_lt_ofQ (cl104_beta_sq_pos b)

private theorem pair_diff (x y : F) : (x+ -y)*(x+ -y) ≤ (x*x+x*x)+(y*y+y*y) := by
    let i := PE.var o
    let j := PE.var (s o)
    have h : (x+ -y)*(x+ -y)+(x+y)*(x+y) = (x*x+x*x)+(y*y+y*y) :=
        polyCheck_sound (lookup [x,y]) (show polyCheck
            ((i+ -j)*(i+ -j)+(i+j)*(i+j)) ((i*i+i*i)+(j*j+j*j)) = true from by decide +kernel)
    rw [← h]
    exact add_bound (omegaReal_square_nonneg _)

theorem bank_from_output (x : V p) : q * H (G x) = a * R (G x) + -I x := by
    obtain ⟨_,hy,hh⟩ := round_reads p c.toPorts b (P x)
    rw [Radiative.step,hy,hh,(preserve p c x).2.1,left_distrib,mul_neg,
        left_distrib,mul_left_comm q a,← mul_assoc q,← mul_assoc a a,add_assoc]
    have he := congrArg (fun z => z * I x) (cl104_beta_sq b)
    change (w+a*a)*I x = _ at he
    rw [right_distrib,one_mul] at he
    have hu : a*a*I x + -I x = -(w*I x) := by
        calc
            _ = a*a*I x + -((w*I x)+(a*a*I x)) := by rw [he]
            _ = _ := by rw [neg_add,add_left_comm,add_neg_cancel,add_zero]
    rw [hu]

theorem returns (x : V p) :
    w*(H (G x)*H (G x)) ≤ (R (G x)*R (G x)+R (G x)*R (G x))+(I x*I x+I x*I x) := by
    let y := R (G x)
    have ha : a*a ≤ (𝟙 : F) := by rw [← cl104_beta_sq b]; exact left_bound (omegaReal_square_nonneg _)
    have ht := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg y) ha
    rw [mul_one,mul_comm (y*y),mul_mul_mul_comm] at ht
    rw [mul_mul_mul_comm q q,bank_from_output]
    exact TreeR.le_trans (pair_diff _ _) (TreeR.add_le_add_right _ (TreeR.add_le_add ht ht))

def cost (x : V p) := (f*f+f*w)*sensitivity p c x
def price (x : V p) := (f*w+(w+w))+cost p c b x
def lyap (x : V p) := f*w*X x + (w*w)*(H x*H x)

theorem contact_price (x : V p) :
    f*w*X (P x) ≤ lyap p c b x + cost p c b x*(I x*I x) := by
    have hc := plus_nn (omegaReal_square_nonneg f) (times_nn four_nn (omegaReal_square_nonneg q))
    have hh := TreeR.mul_le_mul_of_nonneg_left hc (kick p c x)
    rw [← mul_assoc _ (sensitivity p c x)] at hh
    have hb := TreeR.le_trans (young (q*q) f (H x) (H (P x))) (TreeR.add_le_add_left _ hh)
    have ht := TreeR.add_le_add_right (f*w*(Y x*Y x)) hb
    rw [add_right_comm _ ((f*f+f*w)*sensitivity p c x*(I x*I x)),add_right_comm _ ((w*w)*(H x*H x)),
        ← left_distrib,← left_distrib] at ht
    unfold lyap activeEnergy
    rw [(preserve p c x).1]
    exact ht

private theorem combine (t r j y i l v k : F) (hr : 𝟘 ≤ r)
        (he : t + y = j + i)
        (hb : r*v ≤ y+y+(i+i))
        (hc : f*r*j ≤ l + k*i) :
        (f*r*t+(r*r)*v)+(r+r)*y ≤ l+((f*r+(r+r))+k)*i := by
    have hh := TreeR.add_le_add_right ((r+r)*y) (TreeR.mul_le_mul_of_nonneg_left hr hb)
    have eq : r*(y+y+(i+i))+(r+r)*y = f*r*y+(r+r)*i := by
        unfold DurationBound.four
        simp only [right_distrib,left_distrib,one_mul,add_comm,add_assoc,add_left_comm]
    rw [eq,← mul_assoc] at hh
    have hl := TreeR.add_le_add_left (f*r*t) hh
    rw [← add_assoc,← add_assoc,← left_distrib,he,left_distrib] at hl
    have hg := TreeR.add_le_add_right ((r+r)*i) (TreeR.add_le_add_right (f*r*i) hc)
    rw [add_assoc l,add_assoc l,add_comm (k*i),← right_distrib,← right_distrib,add_right_comm (f*r) k] at hg
    exact TreeR.le_trans hl hg

theorem damping (x : V p) :
    lyap p c b (G x) + (w+w)*(R (G x)*R (G x)) ≤ lyap p c b x + price p c b x*(I x*I x) := by
    have hu := TailLedger.one_step p c.toPorts b (P x)
    rw [(preserve p c x).2.1] at hu
    exact combine _ _ _ _ _ _ _ _ (omegaReal_square_nonneg q) hu (returns p c b x) (contact_price p c b x)

end CNNA.RadiativeBound
