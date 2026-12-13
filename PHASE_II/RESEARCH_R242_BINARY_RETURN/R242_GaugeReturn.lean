import RESEARCH_R241_Q_STAGE_BRIDGE.R241_StageBridge

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r242_cert_offset_residual : polyCheck (((PE.var TreeN.zero)+(-((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ TreeN.zero))+(-(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))) ((PE.var TreeN.zero)+(-((PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem r242_alg_offset_residual (u v c x : TreeR QStar) : ((u+(-(v+c)))+(v+(-x))) = (u+(-(x+c))) :=
  polyCheck_sound (ρ := lookup [u,v,c,x]) r242_cert_offset_residual

private theorem r242_cert_offset_pin : polyCheck (((PE.var TreeN.zero)+(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+(-((PE.var (TreeN.succ TreeN.zero))+(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) ((PE.var TreeN.zero)+(-(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r242_alg_offset_pin (u v c : TreeR QStar) : ((u+c)+(-(v+c))) = (u+(-v)) :=
  polyCheck_sound (ρ := lookup [u,v,c]) r242_cert_offset_pin

def r242ConstantStage (a : OmegaHaarAnchorIndex) (c : QStar) : OmegaHaarBalancedStage a.b :=
  omegaHaarRootModeStage a (fun _ => 𝟘) c

theorem r242_constant_stage_potential (a : OmegaHaarAnchorIndex) (c : QStar) :
    omegaHaarStagePotential a.root a.b (r242ConstantStage a c) = fun _ => TreeR.ofQ c := by
  unfold r242ConstantStage
  rw [omegaHaarRootModeStage_potential a (fun _ => 𝟘) c (FinSum.sumC_zero _)]
  have he : omegaFiniteSectorAmplitudeExtend a.b (fun _ => 𝟘) = fun _ => 𝟘 := by
    funext k
    unfold omegaFiniteSectorAmplitudeExtend
    split <;> rfl
  funext v
  rw [he,omegaShiftedHaarMode_zeroAmplitude,zero_add]

def r242ShiftStage (a : OmegaHaarAnchorIndex) (x : OmegaHaarBalancedStage a.b) (c : QStar) : OmegaHaarBalancedStage a.b :=
  omegaHaarBalancedStage_add a x (r242ConstantStage a c)

theorem r242_shift_stage_potential (a : OmegaHaarAnchorIndex) (x : OmegaHaarBalancedStage a.b) (c : QStar) :
    omegaHaarStagePotential a.root a.b (r242ShiftStage a x c) =
      fun v => omegaHaarStagePotential a.root a.b x v+TreeR.ofQ c := by
  unfold r242ShiftStage
  rw [omegaHaarBalancedStage_add_potential,r242_constant_stage_potential]

theorem r242_reminimize_of_offset_null (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : R174Vector p) (c : QStar)
    (h : OmegaSelectedRealMeanSquareNull a.root (TreeN.succ (TreeN.succ a.b))
      (fun v => r241SectorInput p a A v + -(r241SectorInput p a B v+TreeR.ofQ c))) :
    omegaHaarCompletion_reminimize p a A = omegaHaarCompletion_reminimize p a B := by
  let x := omegaHaarCompletion_sectorStage p a B
  let y := r242ShiftStage a x c
  let U := r241SectorInput p a A
  let V := r241SectorInput p a B
  let W := omegaHaarStagePotential a.root a.b x
  have ht : OmegaHaarStageTrace a.root a.b V x := omegaHaarCompletion_sectorStage_trace p a B
  have hb := omegaHaarStageTrace_residual_null a.root a.b V x ht
  have hn := omegaRealMeanSquareNull_add (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) a.root
    (fun v => U v + -(V v+TreeR.ofQ c)) (fun v => V v + -W v) h hb
  have he : (fun v => (U v + -(V v+TreeR.ofQ c))+(V v + -W v)) =
      (fun v => U v + -omegaHaarStagePotential a.root a.b y v) := by
    funext v
    change _ = U v + -omegaHaarStagePotential a.root a.b (r242ShiftStage a x c) v
    rw [r242_shift_stage_potential]
    exact r242_alg_offset_residual _ _ _ _
  rw [he] at hn
  have hy : OmegaHaarStageTrace a.root a.b U y := by
    unfold OmegaHaarStageTrace
    exact omegaRealCylinderTrace_of_nullDifference (natCast_pos (TreeN.zero_lt_succ (TreeN.succ a.b))) a.root
      (omegaHaarStagePotential a.root a.b y) U _ (omegaHaarStageTrace_self a.root a.b y) hn
  have hy' := omegaHaarStageTrace_unique a U _ y (omegaHaarCompletion_sectorStage_trace p a A) hy
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  rw [omegaHaarCompletion_reminimize_pinned,omegaHaarCompletion_reminimize_pinned,hy']
  apply omegaPinnedReal_ext
  intro v
  change omegaHaarStagePotential a.root a.b y v + -omegaHaarStagePotential a.root a.b y p = W v + -W p
  change omegaHaarStagePotential a.root a.b (r242ShiftStage a x c) v +
    -omegaHaarStagePotential a.root a.b (r242ShiftStage a x c) p = _
  rw [r242_shift_stage_potential]
  exact r242_alg_offset_pin _ _ _

theorem r242_reminimize_of_offset_square (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : R174Vector p) (c : QStar)
    (h : ∀ w : Word (Child (TreeN.succ (TreeN.succ a.b))),
      let v := omegaSelectedWordNode TreeN.zero a.root w
      let e := r241SectorInput p a A v + -(r241SectorInput p a B v+TreeR.ofQ c)
      e*e ≤ TreeR.ofQ (omegaNoteDecay (TreeN.succ a.b) (Word.depth w))*
        TreeR.ofQ (omegaNoteDecay (TreeN.succ a.b) (Word.depth w))) :
    omegaHaarCompletion_reminimize p a A = omegaHaarCompletion_reminimize p a B := by
  apply r242_reminimize_of_offset_null p a A B c
  intro k
  refine ⟨k,?_⟩
  intro n hn
  apply omegaRealCylinderPair_square_bound (TreeN.succ (TreeN.succ a.b)) n (natCast_pos (TreeN.zero_lt_succ _))
  intro w hw
  have he := h w
  rw [omegaSectorWords_depth _ _ _ hw] at he
  exact TreeR.le_trans he (omegaHaarWitnessDecay_square a.b n k hn)

theorem r242_mode_of_return_offset (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : R174Vector p) (c : QStar)
    (hU : omegaHaarCompletion_reminimize p a U = U)
    (h : ∀ w : Word (Child (TreeN.succ (TreeN.succ a.b))),
      let v := omegaSelectedWordNode TreeN.zero a.root w
      let e := r241SectorInput p a (omegaHaarCompletion_reminimize p d U) v +
        -(r241SectorInput p a (omegaHaarCompletion_scale p l U) v+TreeR.ofQ c)
      e*e ≤ TreeR.ofQ (omegaNoteDecay (TreeN.succ a.b) (Word.depth w))*
        TreeR.ofQ (omegaNoteDecay (TreeN.succ a.b) (Word.depth w))) :
    OmegaHaarAngleMode p a d l U := by
  refine ⟨hU,?_⟩
  unfold omegaHaarAngle
  rw [hU,r242_reminimize_of_offset_square p a _ _ c h,omegaHaarCompletion_reminimize_scale,hU]

theorem r242_reminimize_of_offset_eventual (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex)
    (A B : R174Vector p) (c : QStar) (N : TreeN)
    (h : ∀ k : TreeN, ∀ w : Word (Child (TreeN.succ (TreeN.succ a.b))),
      TreeN.PathLE (N+k) (Word.depth w) →
      let v := omegaSelectedWordNode TreeN.zero a.root w
      let e := r241SectorInput p a A v + -(r241SectorInput p a B v+TreeR.ofQ c)
      e*e ≤ TreeR.ofQ (eps (K := QStar) k)) :
    omegaHaarCompletion_reminimize p a A = omegaHaarCompletion_reminimize p a B := by
  apply r242_reminimize_of_offset_null p a A B c
  intro k
  refine ⟨N+k,?_⟩
  intro n hn
  apply omegaRealCylinderPair_square_bound (TreeN.succ (TreeN.succ a.b)) n (natCast_pos (TreeN.zero_lt_succ _))
  intro w hw
  apply h k w
  rw [omegaSectorWords_depth _ _ _ hw]
  exact hn

theorem r242_mode_of_return_eventual (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (l : TreeR QStar) (U : R174Vector p) (c : QStar) (N : TreeN)
    (hU : omegaHaarCompletion_reminimize p a U = U)
    (h : ∀ k : TreeN, ∀ w : Word (Child (TreeN.succ (TreeN.succ a.b))),
      TreeN.PathLE (N+k) (Word.depth w) →
      let v := omegaSelectedWordNode TreeN.zero a.root w
      let e := r241SectorInput p a (omegaHaarCompletion_reminimize p d U) v +
        -(r241SectorInput p a (omegaHaarCompletion_scale p l U) v+TreeR.ofQ c)
      e*e ≤ TreeR.ofQ (eps (K := QStar) k)) :
    OmegaHaarAngleMode p a d l U := by
  refine ⟨hU,?_⟩
  unfold omegaHaarAngle
  rw [hU,r242_reminimize_of_offset_eventual p a _ _ c N h,omegaHaarCompletion_reminimize_scale,hU]

end LocalStar.Rootless
