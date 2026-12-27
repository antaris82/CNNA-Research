import FundedDecoder
import Phase3_0267.PacketClock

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
set_option maxHeartbeats 280000
set_option maxRecDepth 8192

local notation "f" => signal p c b
local notation "t" => traceCoeff b
local notation "Z" => tap p c
local notation "X" => start p c b
local notation "r" => tailRead p c b
local notation "D" => gapArea p c b
local notation "A" => CNNA.PaperFO6Concurrent.mode p c.g.first c.l o
local notation "M" => CNNA.PaperFO6Concurrent.mode p c.g.first c.l (s (s (s o)))
local notation "T" => ModeClock.total

def pairWindow (n : TreeN) : List r173RotationCoord :=
    [(r n,r (s n)),(r (s (s n)),r (s (s (s n))))]

theorem nonsettling (n : TreeN) :
    let x := U X (s (s (s n)))
    B p A x ≠ B p A (H x) := by
    have hu : ∀ j, B p A (U X (s (s (s j)))) ≠ B p M (U X (s (s (s j)))) := by
        intro j
        induction j with
        | nil =>
            change B p A (U X (s (s (s o)))) ≠ B p M (U X (s (s (s o))))
            obtain ⟨ha,hm,_⟩ := carrier_residual p c b
            rw [run_succ,run_succ,run_succ,run_zero,ha,hm]
            intro he
            have hz := congrArg (fun x : F => -x) he
            rw [neg_zero,neg_neg] at hz
            have hq := cl104_beta_ne_zero b
            exact hq (TreeR.eq_zero_of_mul_eq_zero_of_ne hq
                (TreeR.eq_zero_of_mul_eq_zero_of_ne hq hz.symm))
        | cons h j ih =>
            cases h
            have hs := quiet_swap p c b _ (inlet_tail p c b j)
            change B p A (U X (s (s (s (s j))))) ≠ B p M (U X (s (s (s (s j)))))
            rw [run_succ,hs.1,hs.2]
            exact Ne.symm ih
    dsimp only
    rw [next_reserve]
    exact hu n

private theorem det_poly (x y z u v : F) (hz : z = u*y+ -(v*x)) :
    x*(u*z+ -(v*y)) + -(y*z) = -(u*area x y z) := by
    rw [hz]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let m := k*j+ -(l*i)
    exact fast_sound (lookup [x,y,u,v]) (show fastCheck
        (i*(k*m+ -(l*j))+ -(j*m)) (-(k*(j*j+ -(i*m)))) = true from by decide +kernel)

theorem signed_det (n : TreeN) :
    r n*r (s (s (s n))) + -(r (s n)*r (s (s n))) = -(t*D n) := by
    rw [next_sample p c b (s n)]
    exact det_poly _ _ _ _ _ (next_sample p c b n)

theorem packet_defect (n : TreeN) :
    ModeClock.spread (pairWindow p c b n) = square ((t*D n)+(t*D n)) := by
    simp only [pairWindow,ModeClock.spread,ModeClock.total,ModeClock.det2,add_zero]
    rw [signed_det,← neg_add,neg_mul_neg]
    rfl

theorem packet_defect_ne (n : TreeN) :
    ModeClock.spread (pairWindow p c b n) ≠ 𝟘 := by
    have ha := CNNA.PaperFNativeSampling.native_outlet_amplitude_pos b
    have hu : 𝟘 < (𝟙 : F)+a := by
        have h := TreeR.add_lt_add_right (𝟙 : F) ha
        rw [zero_add,add_comm a] at h
        exact TreeR.lt_trans TreeR.zero_lt_one h
    have ht : t ≠ 𝟘 := by
        have h : 𝟘 < t := TreeR.mul_pos ha hu
        intro he
        rw [he] at h
        exact TreeR.lt_irrefl _ h
    have hd : t*D n ≠ 𝟘 :=
        fun he => area_ne p c b n (TreeR.eq_zero_of_mul_eq_zero_of_ne ht he)
    have htwo : (𝟙 : F)+𝟙 ≠ 𝟘 := by
        have hh := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
        rw [zero_add] at hh
        have h := TreeR.lt_trans TreeR.zero_lt_one hh
        intro he
        rw [he] at h
        exact TreeR.lt_irrefl _ h
    have hn : t*D n+t*D n ≠ 𝟘 := by
        intro he
        apply hd
        apply TreeR.eq_zero_of_mul_eq_zero_of_ne htwo
        rw [right_distrib,one_mul,he]
    rw [packet_defect,square]
    exact fun h => hn (TreeR.eq_zero_of_mul_eq_zero_of_ne hn h)

theorem window_unsaturated (n : TreeN) :
    let l := pairWindow p c b n
    square (T r173RotationNorm l) ≠
        square (T ModeClock.current l) + square (T ModeClock.compareRate l) := by
    dsimp only
    unfold square
    rw [ModeClock.packet_clock]
    intro h
    exact packet_defect_ne p c b n (CRing.add_left_cancel (h.trans (add_zero _).symm))

end CNNA.FundedRead
