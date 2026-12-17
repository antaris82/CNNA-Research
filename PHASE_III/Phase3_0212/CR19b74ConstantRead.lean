import Phase3_0100.RankBlockSpan
-- CR-claude-19b74 (claim d0aca424859f4600afb0eaff77fa28c4): accepted candidate file candidates/CR-claude-19b74b6385ad4abd9a8eab8a10bd40df/d0aca424859f4600afb0eaff77fa28c4/ConstantRead.lean, body verbatim; integrated as native module Phase3_0212.CR19b74ConstantRead.

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => omegaHaarCompletion_pair

private theorem cl104_frame_pair_constant_list (v : N) (b : TreeN) (w : R248Word b)
        (U : H v) (A : TreeN → QStar) (L : List (Child (r248Arity b))) (k : TreeR QStar)
        (h : ∀ c, E v U (r249Eval v b w c) = k) :
        E v U (r249Block v b w (p3cxFrameAmplitude b A L)) =
            TreeR.ofQ (sumL L (fun c => (𝟙 + -inv (r249P b))*A c.idx))*k := by
    induction L with
    | nil =>
        change E v U (r249Block v b w (fun _ => 𝟘)) = TreeR.ofQ 𝟘 * k
        rw [p3cx_block_zero, omegaHaarCompletion_pair_zero_right, TreeR.ofQ_zero, zero_mul]
    | cons c L ih =>
        let t := (𝟙 + -inv (r249P b))*A c.idx
        have hb : FinSum.sumC (r248Arity b) (fun j => t*r249Amplitude b c j.idx) = 𝟘 := by
            rw [FinSum.sumC_mul_left, r249_amp_balanced, mul_zero]
        change E v U (r249Block v b w (fun j =>
            t*r249Amplitude b c j + p3cxFrameAmplitude b A L j)) =
            TreeR.ofQ (t + sumL L (fun z => (𝟙 + -inv (r249P b))*A z.idx))*k
        rw [p3cx_block_add v b w _ _ hb (p3cx_frame_balanced b A L),
            p3cx_block_scale v b w t _ (r249_amp_balanced b c), omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right]
        change TreeR.ofQ t * E v U (r249Eval v b w c) +
            E v U (r249Block v b w (p3cxFrameAmplitude b A L)) = _
        rw [h c, ih, TreeR.ofQ_add, right_distrib]

theorem cl104_constant_reads_kill_balanced_block (v : N) (b : TreeN) (w : R248Word b)
        (U : H v) (A : TreeN → QStar)
        (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) (k : TreeR QStar)
        (h : ∀ c, E v U (r249Eval v b w c) = k) :
        E v U (r249Block v b w A) = 𝟘 := by
    let L := Child.enum (r248Arity b)
    rw [← p3cx_block_congr v b w (p3cxFrameAmplitude b A L) A
        (p3cx_frame_balanced b A L) hA (p3cx_frame_amplitude b A hA)]
    rw [cl104_frame_pair_constant_list v b w U A L k h]
    unfold L
    rw [sumL_eq_sumList, ← FinSum.sumC_eq_fold, FinSum.sumC_mul_left, hA, mul_zero,
        TreeR.ofQ_zero, zero_mul]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cl104_constant_reads_kill_balanced_block
