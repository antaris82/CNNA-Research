import LocalStar.WordPrerequisites
import Phase3_0154.ExteriorClear
import Phase3_0154.ExteriorJoin
import Phase3_0154.ExteriorRelay

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "sixQ" => (((𝟙+𝟙)+𝟙)*(𝟙+𝟙) : QStar)
local notation "N" => OmegaNode TreeN.zero
local notation "B" => omegaHaarCompletion_rebase
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

private theorem ff_step_with_denominator (g : CNNAExterior.Letter) (s : P3exQ) (x : CNNAExterior.X)
    (d : QStar) (hd : d ≠ 𝟘) (h : ffScale d s = ffLift x) :
    ffScale (sixQ*d) (p3exStepQ s g) = ffLift (CNNAExterior.step x g) := by
    have hs : s=ffScale (inv d) (ffLift x) := by
        apply ffScale_cancel d hd
        rw [h,ffScale_comp,mul_inv_cancel' hd,ffScale_one]
    rw [hs,mul_comm sixQ d,← ffScale_comp,ff_step_scaled,ffScale_comp,mul_inv_cancel' hd,ffScale_one]

local notation "twoZ" => ((𝟙+𝟙) : TreeZ)
local notation "sixZ" => ((twoZ+𝟙)*twoZ)

theorem ff_fixed_scale_step (g : CNNAExterior.Letter) (s : P3exQ)
    (x y : CNNAExterior.X) (d : QStar) (hd : d ≠ 𝟘)
    (h : ffScale d s = ffLift x)
    (hc : CNNAExterior.step x g = CNNAExterior.scaleZ sixZ y) :
    ffScale d (p3exStepQ s g) = ffLift y := by
    have hs := ff_step_with_denominator g s x d hd h
    rw [← ffScale_comp, hc, ff_lift_scale, ff_cast_six] at hs
    exact ffScale_cancel sixQ ffSix_ne_zero _ _ hs

theorem ff_trace_sound {x z : CNNAExterior.X} {gs : List (CNNAExterior.Letter × CNNAExterior.X)}
    (hc : CNNAExterior.TraceOK x gs z) (s : P3exQ) (d : QStar) (hd : d ≠ 𝟘)
    (h : ffScale d s = ffLift x) :
    ffScale d ((gs.map Prod.fst).foldl p3exStepQ s) = ffLift z := by
    induction hc generalizing s with
    | nil x => exact h
    | cons hstep htail ih =>
        exact ih (p3exStepQ s _) (ff_fixed_scale_step _ s _ _ d hd h hstep)

local notation "nineZ" => (TreeZ.ofN (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))
local notation "nineQ" => ((TreeQ.ofZ nineZ) : QStar)

theorem ff_nine_ne_zero : nineQ ≠ 𝟘 := by
    intro h
    have hz : TreeQ.ofZ nineZ = TreeQ.ofZ (𝟘 : TreeZ) := h
    have he := TreeQ.ofZ_injective hz
    exact (show nineZ ≠ (𝟘 : TreeZ) from by decide +kernel) he

theorem ff_trace_prefix_sound {x z : CNNAExterior.X} {gs : List (CNNAExterior.Letter × CNNAExterior.X)}
    (hc : CNNAExterior.TraceOK x gs z) (s : P3exQ) (d : QStar) (hd : d ≠ 𝟘)
    (h : ffScale d s = ffLift x) (n : TreeN) :
    ffScale d ((WordPre.takeT n (gs.map Prod.fst)).foldl p3exStepQ s) =
      ffLift (CNNAExterior.traceAt x gs n) := by
    induction hc generalizing s n with
    | nil x => cases n <;> exact h
    | cons hstep htail ih =>
        cases n with
        | nil => exact h
        | cons a n =>
            apply ih
            exact ff_fixed_scale_step _ _ _ _ d hd h hstep

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_fixed_scale_step
#print axioms LocalStar.Rootless.ff_nine_ne_zero
#print axioms LocalStar.Rootless.ff_trace_prefix_sound
#print axioms LocalStar.Rootless.ff_trace_sound
