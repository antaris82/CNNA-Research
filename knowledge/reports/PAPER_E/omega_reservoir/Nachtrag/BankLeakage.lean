import LiveLedger
import DurationBound

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable (p : N) (c : Site) (b : TreeN)
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "Q" => (q*q)
local notation "I" => slot p c.toPorts
local notation "H" => bank p c.toPorts
local notation "G" => step p c b
local notation "R" => fresh p c.toPorts

theorem bank_identity (x : V p) : q * H (G x) = a * R (G x) + -I x := by
    obtain ⟨_,hf,hh⟩ := round_reads p c.toPorts b (contact p c x)
    rw [step,hh,hf,(preserve p c x).2.1,left_distrib,left_distrib,mul_neg,
        mul_left_comm q a,← mul_assoc q,← mul_assoc a a,add_assoc]
    have hi : Q * I x + (a*a) * I x = I x := by
        rw [← right_distrib,cl104_beta_sq,one_mul]
    have hz : (a*a) * I x + -I x = -(Q * I x) := by
        exact (show (a*a) * I x + -I x = (a*a)*I x + -(Q*I x + (a*a)*I x) by rw [hi]).trans
            (by rw [neg_add,add_left_comm,add_neg_cancel,add_zero])
    rw [hz]

private theorem split_square (u v : F) :
    (u + -v)*(u + -v) ≤ (u*u+u*u)+(v*v+v*v) := by
    let i := PE.var o
    let j := PE.var (s o)
    have h : (u + -v)*(u + -v)+(u+v)*(u+v) = (u*u+u*u)+(v*v+v*v) :=
        polyCheck_sound (lookup [u,v]) (show polyCheck
            ((i+ -j)*(i+ -j)+(i+j)*(i+j)) ((i*i+i*i)+(j*j+j*j)) = true from by decide +kernel)
    have hh := TreeR.add_le_add_left ((u + -v)*(u + -v)) (omegaReal_square_nonneg (u+v))
    rwa [add_zero,h] at hh

theorem leakage (x : V p) :
    (Q*Q)*(H (G x)*H (G x)) ≤
        ((𝟙+𝟙)*Q)*(R (G x)*R (G x)) + ((𝟙+𝟙)*Q)*(I x*I x) := by
    let f := R (G x)
    have h := TreeR.add_le_add_right ((a*f)*(a*f)) (omegaReal_square_nonneg (q*f))
    rw [zero_add,mul_mul_mul_comm,mul_mul_mul_comm q f,← right_distrib,cl104_beta_sq,one_mul,mul_mul_mul_comm a a] at h
    have hu := TreeR.le_trans (split_square (a*f) (I x))
        (TreeR.add_le_add_right (I x*I x+I x*I x) (TreeR.add_le_add h h))
    unfold f at hu
    rw [← bank_identity p c b x,mul_mul_mul_comm q] at hu
    have hh := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg q) hu
    rw [← mul_assoc,left_distrib,left_distrib,left_distrib] at hh
    rw [right_distrib,one_mul,right_distrib,right_distrib]
    exact hh

end CNNA.Radiative
