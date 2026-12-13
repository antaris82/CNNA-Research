import Phase3_0154.SharedRecordDetector
import Phase3_0145.ChannelStep

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "lch" => p3daBinaryChild
local notation "e" => p3daBinaryMode
local notation "r" => p3csEmitted
local notation "L" => p3csStep
local notation "sixQ" => (((𝟙+𝟙)+𝟙)*(𝟙+𝟙) : QStar)

def ffSharedCapture (z : TreeZ) (x : H (oZ z)) : H (oZ z) :=
    p3cvT (oZ z) [lch,lch] (p3selTransport (-TreeZ.oneZ) (oZ z) x)

theorem ff_shared_capture_pair (z : TreeZ) (x y : H (oZ z)) :
    B (oZ z) (ffSharedCapture z x) (ffSharedCapture z y) = B (oZ z) x y := by
    unfold ffSharedCapture
    rw [p3cs_T_pair,p3sel_transport_pair]

theorem ff_shared_capture_seed (z : TreeZ) :
    ffSharedCapture z (e (oZ z) [lch]) = r z TreeN.zero := by
    unfold ffSharedCapture p3csEmitted
    have h := p3cs_mode_transport (oZ z) (-TreeZ.oneZ) [lch] [lch,lch] (by rw [neg_neg]; rfl)
    rw [h]
    rfl

theorem ff_shared_capture_exact (z : TreeZ) (x : H (oZ z)) :
    B (oZ z) (r z TreeN.zero) (ffSharedCapture z x) = B (oZ z) (e (oZ z) [lch]) x := by
    rw [← ff_shared_capture_seed,ff_shared_capture_pair]

theorem ff_shared_capture_word (z : TreeZ) (x : H (oZ z)) :
    p3cvEval (oZ z) (p3cvLetters (oZ z) [lch,lch])
      (p3selTransport (-TreeZ.oneZ) (oZ z) x) = ffSharedCapture z x := by
    rw [p3cv_eval_converter]
    rfl

def ffSharedStore (z : TreeZ) : TreeN → H (oZ z) → H (oZ z)
    | [], x => ffSharedCapture z x
    | _::n, x => L z (ffSharedStore z n x)

theorem ff_shared_store_pair (z : TreeZ) (n : TreeN) (x : H (oZ z)) :
    B (oZ z) (r z n) (ffSharedStore z n x) = B (oZ z) (e (oZ z) [lch]) x := by
    induction n with
    | nil => exact ff_shared_capture_exact z x
    | cons _ n ih =>
        change B (oZ z) (r z (TreeN.succ n)) (L z (ffSharedStore z n x)) = _
        rw [← p3cs_actual_shift,p3cs_step_pair]
        exact ih

theorem ff_shared_local_pair (o : OmegaNode TreeN.zero) (b : Bool)
    (gs : List CNNAExterior.Letter) (x : CNNAExterior.X) :
    B o (ffSharedMode o b) (p3exActualWord o gs (p3exEvalQ o (ffLift x))) =
      TreeR.ofQ (ffSharedCoordinate b gs x) := by
    let m := ffSharedMode o b
    let y := p3exActualWord o gs (p3exEvalQ o (ffLift x))
    have hm : P o (ffSharedCut o b) m = m := by
        cases b <;> exact p3ex_binary_subcut_child_fixed o _
    have hp := omegaHaarCompletion_reminimize_selfAdjoint o (ffSharedCut o b) m y
    rw [hm] at hp
    change B o m y = B o m (ffSharedProbe o b gs x) at hp
    rw [hp,ff_shared_scalar_native,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_self,ff_shared_target_unit,mul_one]

def ffSharedAfter (o : OmegaNode TreeN.zero) (b : Bool) : H o :=
    p3exActualWord o ffSharedWord (p3exEvalQ o (ffLift (ffSharedDark b)))

theorem ff_shared_store_dark (z : TreeZ) (n : TreeN) :
    B (oZ z) (r z n) (ffSharedStore z n (ffSharedAfter (oZ z) true)) = 𝟘 := by
    rw [ff_shared_store_pair]
    change B (oZ z) (ffSharedMode (oZ z) false) (ffSharedAfter (oZ z) true) = _
    have hh : ffSharedCoordinate false ffSharedWord (ffSharedDark true) = 𝟘 := ff_shared_dark_other true
    rw [ffSharedAfter,ff_shared_local_pair,hh,TreeR.ofQ_zero]

theorem ff_shared_store_mark (z : TreeZ) (n : TreeN) :
    B (oZ z) (r z n) (ffSharedStore z n (ffSharedAfter (oZ z) false)) =
      TreeR.ofQ ((TreeQ.ofZ (-(TreeZ.ofN (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.two * (TreeN.succ (TreeN.two * (TreeN.succ (TreeN.two * TreeN.two))))))))))) : QStar) * inv ffSharedDen) := by
    rw [ff_shared_store_pair]
    change B (oZ z) (ffSharedMode (oZ z) false) (ffSharedAfter (oZ z) false) = _
    rw [ffSharedAfter,ff_shared_local_pair,ff_shared_dark_selected false]
    rfl

theorem ff_shared_future_orthogonal (z : TreeZ) (n m : TreeN) (h : n ≠ m) :
    B (oZ z) (r z n) (r z m) = 𝟘 :=
    p3cs_emitted_orthogonal z n m h

theorem ff_shared_late_pulse (z : TreeZ) (n : TreeN) (x : H (oZ z))
    (k : TreeR QStar) :
    B (oZ z) (r z (TreeN.succ n))
      (omegaHaarCompletion_add (oZ z) (L z x)
        (S (oZ z) k (r z TreeN.zero))) =
    B (oZ z) (r z n) x := by
    have hz : TreeN.succ n ≠ TreeN.zero := by intro h; cases h
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        ff_shared_future_orthogonal z _ _ hz,mul_zero,add_zero,
        ← p3cs_actual_shift,p3cs_step_pair]

def ffSharedRecordWeight (z : TreeZ) (n : TreeN) (x : H (oZ z)) : TreeR QStar :=
    let a := B (oZ z) (r z n) (ffSharedStore z n x)
    a*a

theorem ff_shared_record_weight_all (z : TreeZ) (n : TreeN) (phase : Bool) :
    ffSharedRecordWeight z n (ffSharedAfter (oZ z) phase) =
        ffSharedWeight (oZ z) false ffSharedWord (ffSharedDark phase) := by
    rw [ffSharedRecordWeight,ff_shared_store_pair,ff_shared_energy_read]
    change B (oZ z) (ffSharedMode (oZ z) false) (ffSharedAfter (oZ z) phase) *
      B (oZ z) (ffSharedMode (oZ z) false) (ffSharedAfter (oZ z) phase) = _
    rw [ffSharedAfter,ff_shared_local_pair]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_shared_capture_word
#print axioms LocalStar.Rootless.ff_shared_capture_exact
#print axioms LocalStar.Rootless.ff_shared_store_pair
#print axioms LocalStar.Rootless.ff_shared_store_dark
#print axioms LocalStar.Rootless.ff_shared_store_mark
#print axioms LocalStar.Rootless.ff_shared_future_orthogonal

#print axioms LocalStar.Rootless.ff_shared_late_pulse
#print axioms LocalStar.Rootless.ff_shared_record_weight_all
