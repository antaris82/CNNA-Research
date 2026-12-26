import Phase3_0264.LiveDischarge
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pilot same slot_orth)

namespace CNNA.IntrinsicContact

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
local notation "two" => (𝟙+𝟙 : F)
local notation "four" => (two*two)
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "L" => mode p c.g.first c.l
local notation "P" => L (s (s o))
local notation "J" => ffLateralOut p c.g.second o
local notation "K" => cl104U p c.g.first c.k
local notation "I" => slot p c.toPorts
local notation "H" => ClosedReturn.bank p c.toPorts
local notation "C" => Radiative.contact p c

def plusProbe := A p P J
def minusProbe := D p P J

def mixedContrast (x : V p) : F :=
    B p (plusProbe p c) x * B p (plusProbe p c) x +
      -(B p (minusProbe p c) x * B p (minusProbe p c) x)

theorem mixed_control (x : V p) : mixedContrast p c x = four * LoadedContact.control p c x := by
    unfold mixedContrast plusProbe minusProbe LoadedContact.control pilot slot
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_difference_left]
    let X := PE.var o
    let Y := PE.var (s o)
    let f := (PE.one+PE.one)*(PE.one+PE.one)
    exact fast_sound (lookup [B p P x,B p J x]) (show fastCheck
        ((X+Y)*(X+Y) + -((X + -Y)*(X + -Y))) (f*(X*Y)) = true from by decide +kernel)

def prepared (q : V p) (r u t : F) := A p (Radiative.arrived p c r u t) q

def Exterior (q : V p) : Prop :=
    B p (L o) q = 𝟘 ∧ B p P q = 𝟘 ∧ B p J q = 𝟘 ∧ B p K q = 𝟘

theorem prepared_reads (q : V p) (hq : Exterior p c q) (r u t : F) :
    let x := prepared p c q r u t
    B p (L o) x = r ∧ pilot p c x = u ∧ I x = t ∧ H x = 𝟘 := by
    obtain ⟨hl,hp,hi,hb,_,_⟩ := Radiative.at_slot p c r u t
    obtain ⟨a,b,d,e⟩ := hq
    unfold prepared
    simp only [pilot,slot,ClosedReturn.bank] at hp hi hb ⊢
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hl,hp,hi,hb,a,b,d,e,add_zero,add_zero,add_zero,add_zero]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem mixed_prepared (q : V p) (hq : Exterior p c q) (r u t : F) :
    mixedContrast p c (prepared p c q r u t) = four*(u*t) := by
    obtain ⟨_,hp,hi,_⟩ := prepared_reads p c q hq r u t
    rw [mixed_control,LoadedContact.control,hp,hi]

def unsigned (x : V p) : F × F × F × F :=
    (B p (L o) x * B p (L o) x, pilot p c x * pilot p c x,
      I x * I x, H x * H x)

theorem unsigned_same (q : V p) (hq : Exterior p c q) (r u t : F) :
    unsigned p c (prepared p c q r u t) = unsigned p c (prepared p c q r u (-t)) := by
    obtain ⟨ha,hb,hc,hd⟩ := prepared_reads p c q hq r u t
    obtain ⟨ha',hb',hc',hd'⟩ := prepared_reads p c q hq r u (-t)
    unfold unsigned
    rw [ha,hb,hc,hd,ha',hb',hc',hd',neg_mul_neg]

theorem zero_control (q : V p) (hq : Exterior p c q) (r u : F) :
    C (prepared p c q r u 𝟘) = prepared p c q r u 𝟘 := by
    obtain ⟨_,_,hi,_⟩ := prepared_reads p c q hq r u 𝟘
    rw [Radiative.contact,LoadedContact.control,hi,mul_zero,CNNA.ContactTreeN.turn_zero,r174AmbientRotation_one]

end CNNA.IntrinsicContact
