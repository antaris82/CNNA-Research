import Phase3_0266.Res17Cayley

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.ClosedReturn (slot)
open CNNA.LoadedContact (pulse)
open CNNA.Radiative (orbit inlet_orbit arrival)
open LocalStar.Rootless.ClockGeometry
open LocalStar.Rootless.ResponseDynamics
open LocalStar.Rootless.ResponseCone
open LocalStar.Rootless.PaperG.Dynamics

namespace CNNA.Res17Time

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i" => TreeN.one
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "M" => omegaHaarCompletion_difference
set_option maxHeartbeats 260000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (b : TreeN)
local notation "h" => ClockInlet.inlet c.g.second
local notation "O" => orbit p c b
local notation "W" => ffLateralIn p c.g.second
local notation "I" => slot p c.toPorts
local notation "P" => pulse p c
local notation "H" => graphEnergy p h
local notation "G" => hArmFrame p h
local notation "R" => p3ea_readH p G
local notation "U" => p3ea_writeH p G
local notation "L" => signedSquare p G

theorem four_reads (x : V p) (n : TreeN) :
    R (O x n) = ⟨I (O x (s n)),I (O x (s (s n))),
        I (O x (s (s (s n)))),I (O x (s (s (s (s n)))))⟩ := by
    change Quat.H4.mk (B p (O x n) (W o)) (B p (O x n) (W (s o)))
        (B p (O x n) (W (s (s o)))) (B p (O x n) (W (s (s (s o))))) = _
    simp only [omegaHaarCompletion_pair_comm p (O x n),inlet_orbit,
        TreeN.succ_add,TreeN.zero_add,arrival]
    rfl

theorem frame_ledger (x : V p) (n : TreeN) :
    let q := R (O x n)
    let w := U q
    let a := H (O x n) + H (O x (s (s n)))
    E p w = a ∧ Zorn.normG (Zorn.p3epEmbed q) = a ∧
        E p x = a + E p (M p (O x n) w) := by
    have hn : Quat.normH (R (O x n)) = H (O x n) + H (O x (s (s n))) := by
        rw [four_reads,(clock_read p c b x n).1,(clock_read p c b x (s (s n))).1]
        unfold Quat.normH Zorn.dot3
        rw [add_assoc,add_assoc]
    have he := (frame_energy p G (R (O x n))).trans hn
    refine ⟨he,(Zorn.p3ep_embed_norm _).trans hn,?_⟩
    let z := O x n
    let y := U (R z)
    have hy : B p y z = B p y y := by
        change B p (U (R z)) z = B p (U (R z)) (U (R z))
        rw [p3ea_hpair,p3ea_hpair,p3ea_read_writeH]
    change E p x = _ + E p (M p z y)
    rw [← he,← Radiative.orbit_energy p c b x n]
    change E p z = E p y + E p (M p z y)
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
        ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p z y,hy,add_neg_cancel,neg_zero,add_zero,
        add_comm (B p y y),LocalStar.sub_add_cancel']

private theorem axis_read (z : V p) :
    L z = omegaRealTwo*((R z).a*(R z).a) + -(E p z) := by
    rw [signedSquare,r176TwistedPair,r165ProjectorReflection,axisProjector,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_self]
    rfl

theorem signed_correction (x : V p) (n : TreeN) :
    let z := O x n
    let y := U (R z)
    L y = (twoReads p h z).1 + -(H z + H (O x (s (s n)))) ∧
        L z = L y + -(E p (M p z y)) := by
    obtain ⟨he,_,hd⟩ := frame_ledger p c b x n
    dsimp only
    rw [axis_read,axis_read,p3ea_read_writeH,he,Radiative.orbit_energy,hd]
    constructor
    · rw [(clock_read p c b x n).2.2.1,four_reads]
    · rw [neg_add,← add_assoc]

theorem spin_delay (r u t : F) :
    let a := R (P r u t o)
    let d := R (P r u t i)
    let q := p3ebHamiltonLift (true,false,false)
    d = Quat.hmulS 𝟙 q a ∧
        Zorn.p3epEmbed d = Zorn.zmulG (Zorn.p3epEmbed q) (Zorn.p3epEmbed a) ∧
        L (U a) = t*t ∧ L (U d) = -(t*t) := by
    have readout (j : TreeN) :
            R (P r u t j) = ⟨t*B p (W o) (W j), t*B p (W i) (W j),
                t*B p (W (s i)) (W j), t*B p (W (s (s i))) (W j)⟩ := by
        have hx := four_reads p c o (P r u t j) o
        simp only [arrival,LoadedContact.feed_read] at hx
        exact hx
    have ha : R (P r u t o) = ⟨t,𝟘,𝟘,𝟘⟩ := by
        rw [readout,cl104_gWW,cl104_gWWne p c.g.second i o (by decide +kernel),
            cl104_gWWne p c.g.second (s i) o (by decide +kernel),
            cl104_gWWne p c.g.second (s (s i)) o (by decide +kernel),mul_one,mul_zero]
    have hd : R (P r u t i) = ⟨𝟘,t,𝟘,𝟘⟩ := by
        rw [readout,cl104_gWW,cl104_gWWne p c.g.second o i (by decide +kernel),
            cl104_gWWne p c.g.second (s i) i (by decide +kernel),
            cl104_gWWne p c.g.second (s (s i)) i (by decide +kernel),mul_one,mul_zero]
    dsimp only
    rw [ha,hd,Zorn.p3ep_embed_mul,axis_read,axis_read,p3ea_read_writeH,p3ea_read_writeH,
        frame_energy,frame_energy]
    simp only [p3ebHamiltonLift,Quat.hmulS,Quat.normH,Zorn.dot3,Zorn.crs,
        zero_mul,mul_zero,mul_one,neg_zero,zero_add,add_zero,omegaRealTwo_mul_eq_add,
        add_assoc,add_neg_cancel,true_and]

end CNNA.Res17Time
