import Unit15TLive
import Unit15TSector
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELive CNNA.PaperEClock CNNA.SixArm CNNA.OmegaCellTreeN
open LocalStar.Rootless.PortBridge CNNA.PaperFNativeSampling
namespace CNNA.PaperEUnit.Transport

local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "minus" => omegaHaarCompletion_difference
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "C" => r173RotationCoord
local notation "two" => TreeN.two
local notation "X" => r179ComplexScale
local notation "ca" => ffRecordSelfAmplitude apparatus u
local notation "a" => ca*ca*ca
local notation "b" => -ca
local notation "d" => r84C_sqrtR (𝟙 + -weight)

set_option maxHeartbeats 620000
set_option maxRecDepth 8192
variable {p : N} (c : Site) (r : Setup p)

def unitInput (p : N) (c : Site) (v : C) := entering (head c v) (Z p)

theorem late_output (v : C) : cell p r.c (gate c r (unitInput p c v)).late r.z = second v := by
    rw [unitInput,on_dark _ _ _ _ (read_zero p r.c r.z)]
    dsimp only [spread,slot]
    rw [head_read,(signs p v).2,atom_same]

theorem opposed : pos (second r173RotationOne) ≠ second (pos r173RotationOne) := by
    intro he
    have hh := congrArg Prod.fst he
    change -((-ca)*𝟙) = (-ca)*𝟙 at hh
    rw [mul_one,neg_neg] at hh
    have hn : ca < (𝟘:F) := site_bounds.2.1
    have hp := TreeR.add_lt_add_right (-ca) hn
    rw [add_neg_cancel,zero_add,← hh] at hp
    exact TreeR.lt_irrefl _ (TreeR.lt_trans hn hp)

theorem no_equal_orientation (j : Ports p → Ports p)
    (hs : ∀ v, j (unitInput p c v) = unitInput p c (pos v))
    (hl : ∀ x, cell p r.c (j x).late r.z = pos (cell p r.c x.late r.z)) :
    ¬ ∀ x, j (gate c r x) = gate c r (j x) := by
    intro hc
    have h := congrArg (fun x : Ports p => cell p r.c x.late r.z) (hc (unitInput p c r173RotationOne))
    rw [hl,hs,late_output,late_output] at h
    exact opposed h

end CNNA.PaperEUnit.Transport
