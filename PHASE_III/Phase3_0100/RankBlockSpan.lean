import Phase3_0099.RankFamilyBridge

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (o : OmegaNode TreeN.zero) (b : TreeN)
local notation "C" => Child (r248Arity b)
local notation "W" => R248Word b
local notation "B" => r249Block o b
local notation "E" => omegaHaarCompletion_pair o
local notation "H" => R174Vector o
local notation "bal" => fun (A : TreeN → QStar) => FinSum.sumC (r248Arity b) (fun c => A (Child.idx c)) = 𝟘

theorem p3cx_block_congr (w : W) (A D : TreeN → QStar) (hA : bal A) (hD : bal D)
    (h : ∀ c : C, A c.idx = D c.idx) : B w A = B w D := by
  unfold r249Block r228Block
  apply r228_finite_congr
  intro v
  unfold r228BlockPot
  rw [omegaHaarBlockCodePot_values _ w A hA,omegaHaarBlockCodePot_values _ w D hD]
  cases v with
  | nil => rfl
  | cons c v =>
    change (if v = w then A c.idx else 𝟘) = (if v = w then D c.idx else 𝟘)
    rw [h c]

theorem p3cx_block_zero (w : W) : B w (fun _ => 𝟘) = omegaHaarCompletion_zero o := by
  unfold r249Block r228Block
  refine (r228_finite_congr o (r249Base o b) _ FinPot.zero _ (omegaHaarFiniteBalanced_zero _) ?_).trans (r228_finite_zero o (r249Base o b))
  intro v
  unfold r228BlockPot
  rw [omegaHaarBlockCodePot_values _ w _ (FinSum.sumC_zero _)]
  cases v with
  | nil => rfl
  | cons c v =>
    change (if v = w then (𝟘 : QStar) else 𝟘) = 𝟘
    split <;> rfl

theorem p3cx_block_add (w : W) (A D : TreeN → QStar) (hA : bal A) (hD : bal D) :
    B w (fun k => A k + D k) = omegaHaarCompletion_add o (B w A) (B w D) := by
  have hAD : bal (fun k => A k + D k) := by
    change FinSum.sumC (r248Arity b) (fun c => A c.idx + D c.idx) = 𝟘
    rw [FinSum.sumC_add,hA,hD,zero_add]
  unfold r249Block r228Block
  let f := r228BlockPot b w A
  let g := r228BlockPot b w D
  refine (r228_finite_congr o (r249Base o b) _ (f.add g) _ (omegaHaarFiniteBalanced_add f g (omegaHaarWordPot_balanced _) (omegaHaarWordPot_balanced _)) ?_).trans (r228_finite_add o (r249Base o b) f g _ _)
  intro v
  change (r228BlockPot b w (fun k => A k + D k)).fn v = (r228BlockPot b w A).fn v + (r228BlockPot b w D).fn v
  unfold r228BlockPot
  rw [omegaHaarBlockCodePot_values _ w _ hAD,omegaHaarBlockCodePot_values _ w A hA,omegaHaarBlockCodePot_values _ w D hD]
  cases v with
  | nil => exact (zero_add 𝟘).symm
  | cons c v =>
    change (if v = w then A c.idx + D c.idx else 𝟘) = (if v = w then A c.idx else 𝟘) + (if v = w then D c.idx else 𝟘)
    by_cases h : v = w
    · rw [ite_eq_left h,ite_eq_left h,ite_eq_left h]
    · rw [ite_eq_right h,ite_eq_right h,ite_eq_right h,zero_add]

private theorem scaledExtension (a : QStar) (A : TreeN → QStar) :
    omegaFiniteSectorAmplitudeExtend b (fun c => a * A c.idx) =
      fun k => a * omegaFiniteSectorAmplitudeExtend b (fun c => A c.idx) k := by
  funext k
  unfold omegaFiniteSectorAmplitudeExtend
  by_cases hk : TreeN.PathLT k (r248Arity b)
  · simp only [dite_eq_left hk]
  · simp only [dite_eq_right hk,mul_zero]

private theorem scaledMode (r v : OmegaNode TreeN.zero) (a : QStar) (A : TreeN → QStar) :
    omegaShiftedHaarMode (TreeN.succ b) r (fun k => a * A k) v = a * omegaShiftedHaarMode (TreeN.succ b) r A v := by
  letI : Decidable (OmegaInCone TreeN.zero r v) := omegaConeDecidable r v
  unfold omegaShiftedHaarMode
  by_cases h : OmegaInCone TreeN.zero r v
  · simp only [ite_eq_left h,omegaNoteSectorProfile,mul_assoc]
  · simp only [ite_eq_right h,mul_zero]

theorem p3cx_block_scale (w : W) (a : QStar) (A : TreeN → QStar) (hA : bal A) :
    B w (fun k => a * A k) = omegaHaarCompletion_scale o (TreeR.ofQ a) (B w A) := by
  have hS : bal (fun k => a * A k) := by
    change FinSum.sumC (r248Arity b) (fun c => a * A c.idx) = 𝟘
    rw [FinSum.sumC_mul_left,hA,mul_zero]
  apply omegaHaarNamedEnergyCompletion_pinned_injective o
  rw [omegaHaarCompletion_scale_pinned]
  apply omegaPinnedReal_ext
  intro v
  rw [omegaPinnedRealScale_potential]
  unfold r249Block r228Block
  refine (r228_finite_pinned_at o (r249Base o b) _ _ v).trans (Eq.trans ?_ (congrArg (fun t => TreeR.ofQ a * t) (r228_finite_pinned_at o (r249Base o b) _ _ v)).symm)
  unfold r228BlockPot
  rw [r228_blockLift b o w _ hS,r228_blockLift b o w A hA]
  rw [scaledExtension b a A]; dsimp only; rw [scaledMode b,scaledMode b,TreeR.ofQ_mul,TreeR.ofQ_mul,left_distrib,mul_neg]

theorem p3cx_amp_symmetric (c j : C) : r249Amplitude b c j.idx = r249Amplitude b j c.idx := by
  cases Child.decEq c j with
  | isTrue h => rw [h]
  | isFalse h => rw [r249_amp_other b c j (Ne.symm h),r249_amp_other b j c h]

def p3cxFrameAmplitude (A : TreeN → QStar) (L : List C) (k : TreeN) : QStar :=
  sumL L (fun c => ((𝟙 + -inv (r249P b))*A c.idx)*r249Amplitude b c k)

theorem p3cx_frame_amplitude (A : TreeN → QStar) (hA : bal A) (j : C) :
    p3cxFrameAmplitude b A (Child.enum (r248Arity b)) j.idx = A j.idx := by
  unfold p3cxFrameAmplitude
  rw [sumL_eq_sumList,← FinSum.sumC_eq_fold]
  refine Eq.trans ?_ (r249_table_pair b j A hA)
  rw [← FinSum.sumC_mul_left]
  apply FinSum.sumC_congr
  intro c
  rw [mul_assoc,p3cx_amp_symmetric b c j]

theorem p3cx_frame_balanced (A : TreeN → QStar) (L : List C) : bal (p3cxFrameAmplitude b A L) := by
  induction L with
  | nil => exact FinSum.sumC_zero _
  | cons c L ih =>
    change FinSum.sumC (r248Arity b) (fun j => ((𝟙 + -inv (r249P b))*A c.idx)*r249Amplitude b c j.idx + p3cxFrameAmplitude b A L j.idx) = 𝟘
    rw [FinSum.sumC_add,FinSum.sumC_mul_left,r249_amp_balanced,mul_zero,ih,zero_add]

theorem p3cx_frame_orthogonal (w : W) (U : H) (A : TreeN → QStar) (L : List C)
    (h : ∀ c : C, E U (r249Eval o b w c) = 𝟘) : E U (B w (p3cxFrameAmplitude b A L)) = 𝟘 := by
  induction L with
  | nil =>
    change E U (B w (fun _ => 𝟘)) = 𝟘
    rw [p3cx_block_zero,omegaHaarCompletion_pair_zero_right]
  | cons c L ih =>
    let t := (𝟙 + -inv (r249P b))*A c.idx
    have hb : bal (fun k => t*r249Amplitude b c k) := by
      change FinSum.sumC (r248Arity b) (fun j => t*r249Amplitude b c j.idx) = 𝟘
      rw [FinSum.sumC_mul_left,r249_amp_balanced,mul_zero]
    change E U (B w (fun k => t*r249Amplitude b c k + p3cxFrameAmplitude b A L k)) = 𝟘
    rw [p3cx_block_add o b w _ _ hb (p3cx_frame_balanced b A L),p3cx_block_scale o b w t _ (r249_amp_balanced b c),omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
    change TreeR.ofQ t * E U (r249Eval o b w c) + E U (B w (p3cxFrameAmplitude b A L)) = 𝟘
    rw [h c,ih,mul_zero,zero_add]

theorem p3cx_eta_total_in_cone (U : H) (hf : omegaHaarCompletion_reminimize o (r249Base o b) U = U)
    (h : ∀ c : C, ∀ w : W, E U (r249Eta o b (c::w)) = 𝟘) : U = omegaHaarCompletion_zero o := by
  apply r249_zero_of_block_orth o b U hf
  intro w A hA; change E U (B w A) = 𝟘
  rw [← p3cx_block_congr o b w (p3cxFrameAmplitude b A (Child.enum (r248Arity b))) A (p3cx_frame_balanced b A _) hA (p3cx_frame_amplitude b A hA)]
  exact p3cx_frame_orthogonal o b w U A _ (fun c => p3cw_eta_orthogonal_eval o b U h c w)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cx_block_congr
#print axioms LocalStar.Rootless.p3cx_block_zero
#print axioms LocalStar.Rootless.p3cx_block_add
#print axioms LocalStar.Rootless.p3cx_block_scale
#print axioms LocalStar.Rootless.p3cx_amp_symmetric
#print axioms LocalStar.Rootless.p3cxFrameAmplitude
#print axioms LocalStar.Rootless.p3cx_frame_amplitude
#print axioms LocalStar.Rootless.p3cx_frame_balanced
#print axioms LocalStar.Rootless.p3cx_frame_orthogonal
#print axioms LocalStar.Rootless.p3cx_eta_total_in_cone
