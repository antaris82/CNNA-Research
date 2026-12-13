import Phase3_0185.GenesisDRPIntrinsicLists
import Phase3_0185.GenesisDRPMatchedLoading

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar

theorem ff_drp_run_zero (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) :
    ffDRPRun p g f TreeN.zero x = x := rfl

theorem ff_drp_run_succ (p : N) (g : FFLateralSite) (f : TreeN) (n : TreeN) (x : H p) :
    ffDRPRun p g f (TreeN.succ n) x = ffDRPRun p g f n (ffRecordMixedStep p g f x) := rfl

theorem ff_drp_run_cons (p : N) (g : FFLateralSite) (f : TreeN) (n : TreeN) (x : H p) :
    ffDRPRun p g f (UnitChild.only :: n) x = ffDRPRun p g f n (ffRecordMixedStep p g f x) := rfl

theorem ff_drp_repeat_cons {α : Type} (a : α) (n : TreeN) :
    ffDRPRepeat a (UnitChild.only :: n) = a :: ffDRPRepeat a n := rfl

theorem ff_drp_load_power_zero (x : R) : ffDRPLoadPower x TreeN.zero = 𝟙 := rfl

theorem ff_drp_load_power_succ (x : R) (n : TreeN) :
    ffDRPLoadPower x (TreeN.succ n) = ffDRPLoadPower x n * x := rfl

theorem ff_drp_load_mouth_zero (g : FFLateralSite) (f : TreeN) (b : R) :
    ffDRPLoadMouth g f b TreeN.zero = 𝟘 := rfl

theorem ff_drp_load_mouth_succ (g : FFLateralSite) (f : TreeN) (b : R) (n : TreeN) :
    ffDRPLoadMouth g f b (TreeN.succ n) =
        -((b * ffDRPLoadPower (ffRecordSelfAmplitude g f) n) * ffDRPPortTransfer g f) := rfl

end LocalStar.Rootless
#print axioms LocalStar.Rootless.ff_drp_run_zero
#print axioms LocalStar.Rootless.ff_drp_run_succ
#print axioms LocalStar.Rootless.ff_drp_run_cons
#print axioms LocalStar.Rootless.ff_drp_repeat_cons
#print axioms LocalStar.Rootless.ff_drp_load_power_zero
#print axioms LocalStar.Rootless.ff_drp_load_power_succ
#print axioms LocalStar.Rootless.ff_drp_load_mouth_zero
#print axioms LocalStar.Rootless.ff_drp_load_mouth_succ
