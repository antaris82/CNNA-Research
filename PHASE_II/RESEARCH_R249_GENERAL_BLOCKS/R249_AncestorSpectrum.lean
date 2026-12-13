import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
import RESEARCH_R228_P55_CLASSIFICATION.R228_SectorFiniteDensity
import RESEARCH_R228_P55_CLASSIFICATION.R228_FiniteBlocks
import RESEARCH_R228_P55_CLASSIFICATION.R228_P55Classification
import RESEARCH_R246_ANCESTOR_MATRIX.R246C_AncestorInvariance
import RESEARCH_R248_GENERAL_ARITY.R248_AncestorInput
import RESEARCH_R248_GENERAL_ARITY.R248_ProfileTruncation
import RESEARCH_R248_GENERAL_ARITY.R248C_FormTailLift
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockPairing
import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockDensity
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorMatrix
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorInvariance

set_option maxHeartbeats 10000000

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

private theorem r249_cert_eig : polyCheck (((PE.var TreeN.zero)*((((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))))+((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))) (((PE.var (TreeN.succ TreeN.zero))*((((PE.var TreeN.zero)*(PE.var TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+PE.one))*(PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))) = true := by decide +kernel
private theorem r249_alg_eig (h e L l : QStar) : ((h*(((h*e)*L)*l))+(e*l)) = ((e*(((h*h)*L)+𝟙))*l) :=
  polyCheck_sound (ρ := lookup [h,e,L,l]) r249_cert_eig

private theorem r249_cert_lam1 : polyCheck (((PE.var TreeN.zero)+(-PE.one))*(((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))+PE.one)) (((PE.var (TreeN.succ TreeN.zero))*(((PE.var TreeN.zero)+(-PE.one))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))+((PE.var TreeN.zero)+(-PE.one))) = true := by decide +kernel
private theorem r249_alg_lam1 (R h L : QStar) : ((R+(-𝟙))*((h*L)+𝟙)) = ((h*((R+(-𝟙))*L))+(R+(-𝟙))) :=
  polyCheck_sound (ρ := lookup [R,h,L]) r249_cert_lam1

private theorem r249_cert_lam2 : polyCheck ((PE.one+(-(PE.var (TreeN.succ TreeN.zero))))+((PE.var TreeN.zero)+(-PE.one))) ((PE.var TreeN.zero)+(-(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r249_alg_lam2 (R e : QStar) : ((𝟙+(-e))+(R+(-𝟙))) = (R+(-e)) :=
  polyCheck_sound (ρ := lookup [R,e]) r249_cert_lam2

private theorem r249_cert_lam3 : polyCheck ((PE.var TreeN.zero)*(PE.one+(-((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero))))))) ((PE.var TreeN.zero)+(-(((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*(PE.var (TreeN.succ (TreeN.succ TreeN.zero)))))) = true := by decide +kernel
private theorem r249_alg_lam3 (R h e : QStar) : (R*(𝟙+(-(h*e)))) = (R+(-((R*h)*e))) :=
  polyCheck_sound (ρ := lookup [R,h,e]) r249_cert_lam3

private theorem r249_cert_sq : polyCheck (((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))*((PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.zero)))) (((PE.var TreeN.zero)*(PE.var TreeN.zero))*((PE.var (TreeN.succ TreeN.zero))*(PE.var (TreeN.succ TreeN.zero)))) = true := by decide +kernel
private theorem r249_alg_sq (h e : QStar) : ((h*e)*(h*e)) = ((h*h)*(e*e)) :=
  polyCheck_sound (ρ := lookup [h,e]) r249_cert_sq

def r249NormSq (b : TreeN) : TreeN → QStar
  | [] => 𝟘
  | _::k => (inv (r249P b)*inv (r249P b))*r249NormSq b k + 𝟙

abbrev r249Lambda (b d k : TreeN) : QStar := r249NormSq b k*r248CEnergy b d

theorem r249_eta_norm (o : OmegaNode TreeN.zero) (b : TreeN) (π : R248Word b) :
    omegaHaarCompletion_pair o (r249Eta o b π) (r249Eta o b π) = TreeR.ofQ (r249NormSq b (Word.depth π)) := by
  induction π with
  | nil =>
    change omegaHaarCompletion_pair o (omegaHaarCompletion_zero o) (omegaHaarCompletion_zero o) = TreeR.ofQ 𝟘
    rw [omegaHaarCompletion_pair_zero_left,TreeR.ofQ_zero]
  | cons x π ih =>
    have hz : omegaHaarCompletion_pair o (r249Eta o b π) (r249Eval o b π x) = 𝟘 :=
      r249_eta_pair_off o b π π _ (r249_amp_balanced b x) (r249_not_self_anc b π)
    have hz' : omegaHaarCompletion_pair o (r249Eval o b π x) (r249Eta o b π) = 𝟘 :=
      (omegaHaarCompletion_pair_comm o _ _).trans hz
    rw [r249_eta_cons,omegaHaarCompletion_pair_add_left]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right,ih,hz,hz',r249_eval_unit,mul_zero,zero_add,add_zero]
    change TreeR.ofQ (inv (r249P b))*(TreeR.ofQ (inv (r249P b))*TreeR.ofQ (r249NormSq b (Word.depth π))) + 𝟙 = _
    rw [← mul_assoc,← TreeR.ofQ_mul,← TreeR.ofQ_mul,← TreeR.ofQ_one,← TreeR.ofQ_add] <;> rfl

theorem r249_eta_nonzero (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (π : R248Word b) :
    r249Eta o b (x::π) ≠ omegaHaarCompletion_zero o := by
  intro hz
  have he := r249_eta_pair_eval o b [] x π
  change omegaHaarCompletion_pair o (r249Eta o b (x::π)) (r249Eval o b π x) = TreeR.ofQ 𝟙 at he
  rw [hz,omegaHaarCompletion_pair_zero_left,TreeR.ofQ_one] at he
  exact TreeR.zero_ne_one he

theorem r249_eval_action (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s : R248Word b) (c : Child (r248Arity b)) (w : R248Word b) :
    omegaHaarAngle o (r249Base o b) (r249Deep o b d (appL (appL s [c]) w)) (r249Eval o b w c) =
      omegaHaarCompletion_scale o (TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth s)*r248CEnergy b d))
        (r249Eta o b (appL (appL s [c]) w)) := by
  unfold r249Eval
  rw [r249_ancestor_action o b d h s c w _ (r249_amp_balanced b c)]
  unfold r249Coeff
  rw [r249_amp_selected,one_mul,TreeR.ofQ_mul]

theorem r249_eta_action_gen (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) :
    ∀ (π ρ : R248Word b),
      omegaHaarAngle o (r249Base o b) (r249Deep o b d (appL ρ π)) (r249Eta o b π) =
        omegaHaarCompletion_scale o (TreeR.ofQ ((omegaNoteDecay (TreeN.succ b) (Word.depth ρ)*r249NormSq b (Word.depth π))*r248CEnergy b d))
          (r249Eta o b (appL ρ π)) := by
  intro π
  induction π with
  | nil =>
    intro ρ
    change omegaHaarAngle o _ _ (omegaHaarCompletion_zero o) = omegaHaarCompletion_scale o
      (TreeR.ofQ ((omegaNoteDecay (TreeN.succ b) (Word.depth ρ)*𝟘)*r248CEnergy b d)) _
    rw [r246C_angle_zero,mul_zero,zero_mul,TreeR.ofQ_zero,omegaHaarCompletion_scale_zero]
  | cons x π ih =>
    intro ρ
    have hassoc : appL ρ (x::π) = appL (appL ρ [x]) π := by rw [appL_assoc]; rfl
    rw [hassoc,r249_eta_cons,r227_angle_add,r227_angle_scale,ih (appL ρ [x]),r249_eval_action o b d h ρ x π,
      omegaHaarCompletion_scale_mul,← omegaHaarCompletion_scale_add_scalar]
    apply congrArg (fun r => omegaHaarCompletion_scale o r (r249Eta o b (appL (appL ρ [x]) π)))
    rw [r249_depth_last]
    change TreeR.ofQ (inv (r249P b))*TreeR.ofQ (((inv (r249P b)*omegaNoteDecay (TreeN.succ b) (Word.depth ρ))*r249NormSq b (Word.depth π))*r248CEnergy b d) +
      TreeR.ofQ (omegaNoteDecay (TreeN.succ b) (Word.depth ρ)*r248CEnergy b d) =
      TreeR.ofQ ((omegaNoteDecay (TreeN.succ b) (Word.depth ρ)*((inv (r249P b)*inv (r249P b))*r249NormSq b (Word.depth π)+𝟙))*r248CEnergy b d)
    rw [← TreeR.ofQ_mul,← TreeR.ofQ_add]
    exact congrArg TreeR.ofQ (r249_alg_eig _ _ _ _)

theorem r249_eta_eigen (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) (π : R248Word b) :
    omegaHaarAngle o (r249Base o b) (r249Deep o b d π) (r249Eta o b π) =
      omegaHaarCompletion_scale o (TreeR.ofQ (r249Lambda b d (Word.depth π))) (r249Eta o b π) := by
  have he := r249_eta_action_gen o b d h π []
  change omegaHaarAngle o (r249Base o b) (r249Deep o b d π) (r249Eta o b π) =
      omegaHaarCompletion_scale o (TreeR.ofQ ((𝟙*r249NormSq b (Word.depth π))*r248CEnergy b d)) (r249Eta o b π) at he
  rw [one_mul] at he
  exact he

theorem r249_eta_angleMode (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d) (π : R248Word b) :
    OmegaHaarAngleMode o (r249Base o b) (r249Deep o b d π) (TreeR.ofQ (r249Lambda b d (Word.depth π))) (r249Eta o b π) :=
  ⟨r249_eta_fixed o b π,r249_eta_eigen o b d h π⟩

theorem r249_norm_closed (b k : TreeN) :
    (r249P b*r249P b+ -𝟙)*r249NormSq b k =
      (r249P b*r249P b)*(𝟙 + -(omegaNoteDecay (TreeN.succ b) k*omegaNoteDecay (TreeN.succ b) k)) := by
  let R := r249P b*r249P b
  let a := inv (r249P b)*inv (r249P b)
  have hp : r249P b ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ b)
  have ha : R*a = 𝟙 := by
    change r249P b*r249P b*(inv (r249P b)*inv (r249P b)) = _
    rw [mul_mul_mul_comm, mul_inv_cancel' hp,mul_one]
  induction k with
  | nil =>
    change (R+ -𝟙)*𝟘 = R*(𝟙 + -(𝟙*𝟙))
    rw [mul_zero,mul_one,add_neg_cancel,mul_zero]
  | cons u k ih =>
    cases u
    let e := omegaNoteDecay (TreeN.succ b) k
    change (R+ -𝟙)*(a*r249NormSq b k+𝟙) = R*(𝟙 + -((inv (r249P b)*e)*(inv (r249P b)*e)))
    change (R+ -𝟙)*r249NormSq b k = R*(𝟙 + -(e*e)) at ih
    calc
      _ = a*((R+ -𝟙)*r249NormSq b k)+(R+ -𝟙) := r249_alg_lam1 R a _
      _ = a*(R*(𝟙 + -(e*e)))+(R+ -𝟙) := by rw [ih]
      _ = (𝟙 + -(e*e))+(R+ -𝟙) := by rw [← mul_assoc,mul_comm a R,ha,one_mul]
      _ = R + -(e*e) := r249_alg_lam2 R _
      _ = R*(𝟙 + -(a*(e*e))) := by rw [r249_alg_lam3,ha,one_mul]
      _ = _ := by rw [r249_alg_sq] <;> rfl

theorem r249_block_poly (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s0 : R248Word b) (c0 : Child (r248Arity b)) (w0 wb : R248Word b) (A : TreeN → QStar)
    (hA : FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘) :
    r228AnglePoly o (r249Base o b) (r249Deep o b d (appL (appL s0 [c0]) w0))
      (TreeR.ofQ (r249Lambda b d (Word.depth (appL (appL s0 [c0]) w0)))) (r249Block o b wb A) = omegaHaarCompletion_zero o := by
  have hP : omegaHaarCompletion_reminimize o (r249Base o b) (r249Block o b wb A) = r249Block o b wb A :=
    r228_block_fixed o (r249Base o b) wb A
  rcases r249_trichotomy o b (appL (appL s0 [c0]) w0) wb with ⟨u,hu⟩ | ⟨s,c,hs⟩ | hd
  · apply r228_anglePoly_onOneMode
    refine ⟨hP,?_⟩
    unfold omegaHaarAngle
    rw [hP,hu,r249_block_below_fixed o b d h _ u A hA,← hu,hP,omegaHaarCompletion_scale_one]
  · rw [hs]
    apply r246C_poly_of_action o _ _ _ (TreeR.ofQ (r249Coeff b A c s)*TreeR.ofQ (r248CEnergy b d))
      _ (r249Eta o b (appL (appL s [c]) wb))
    · exact r249_ancestor_action o b d h s c wb A hA
    · exact r249_eta_eigen o b d h _
  · apply r228_anglePoly_onZeroMode
    refine ⟨hP,?_⟩
    unfold omegaHaarAngle
    rw [hP,r249_block_disjoint_zero o b d _ wb A hA hd,omegaHaarCompletion_reminimize_zero,omegaHaarCompletion_scale_zero]

theorem r249_blockSum_poly (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s0 : R248Word b) (c0 : Child (r248Arity b)) (w0 : R248Word b)
    (A : Word (Child (r248Arity b)) → TreeN → QStar)
    (L : List (Word (Child (r248Arity b))))
    (hA : ∀ u, InL u L → FinSum.sumC (r248Arity b) (fun c => A u c.idx) = 𝟘) :
    r228AnglePoly o (r249Base o b) (r249Deep o b d (appL (appL s0 [c0]) w0))
      (TreeR.ofQ (r249Lambda b d (Word.depth (appL (appL s0 [c0]) w0))))
      (r228Finite o (r249Base o b) (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)
        (r228_blockSum_balanced b A L)) = omegaHaarCompletion_zero o := by
  induction L with
  | nil =>
    refine (congrArg (r228AnglePoly o (r249Base o b) _ _) (r228_finite_zero o (r249Base o b))).trans ?_
    exact r228_anglePoly_zero o _ _ _
  | cons u L ih =>
    let a := r249Base o b
    let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
    refine (congrArg (r228AnglePoly o (r249Base o b) _ _) (r228_finite_add o a (r228BlockPot b u (A u)) g
        (omegaHaarWordPot_balanced _) (r228_blockSum_balanced b A L))).trans ?_
    rw [r228_anglePoly_add]
    change omegaHaarCompletion_add o
      (r228AnglePoly o _ _ _ (r228Block o a u (A u)))
      (r228AnglePoly o _ _ _ (r228Finite o a g (r228_blockSum_balanced b A L))) = _
    have hz : r228AnglePoly o (r249Base o b) (r249Deep o b d (appL (appL s0 [c0]) w0))
        (TreeR.ofQ (r249Lambda b d (Word.depth (appL (appL s0 [c0]) w0)))) (r228Block o a u (A u)) = omegaHaarCompletion_zero o :=
      r249_block_poly o b d h s0 c0 w0 u (A u) (hA u (Or.inl rfl))
    rw [hz,omegaHaarCompletion_zero_add]
    exact ih (fun v hv => hA v (Or.inr hv))

theorem r249_finite_poly (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s0 : R248Word b) (c0 : Child (r248Arity b)) (w0 : R248Word b) (f : FinPot (r248Arity b)) (hf : OmegaHaarFiniteBalanced f) :
    r228AnglePoly o (r249Base o b) (r249Deep o b d (appL (appL s0 [c0]) w0))
      (TreeR.ofQ (r249Lambda b d (Word.depth (appL (appL s0 [c0]) w0))))
      (r228Finite o (r249Base o b) f hf) = omegaHaarCompletion_zero o := by
  let a := r249Base o b
  let A := omegaHaarCodeAmplitude b f
  let L := omegaHaarCoefficientList _ f
  let g := omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L
  let c := r228ConstantPot b (f.fn [])
  have hc : OmegaHaarFiniteBalanced c := omegaHaarWordPot_balanced _
  have hg : OmegaHaarFiniteBalanced g := r228_blockSum_balanced b A L
  have he : FinPot.Eqv (c.add g) f := omegaBalancedPot_block_decomposition b f (natCast_pos (TreeN.zero_lt_succ _)) hf
  refine (congrArg (r228AnglePoly o (r249Base o b) _ _)
      (r228_finite_congr o a (c.add g) f (omegaHaarFiniteBalanced_add _ _ hc hg) hf he).symm).trans ?_
  refine (congrArg (r228AnglePoly o (r249Base o b) _ _) (r228_finite_add o a c g hc hg)).trans ?_
  refine (r228_anglePoly_add o _ _ _ _ _).trans ?_
  have hzero : r228Finite o a c hc = omegaHaarCompletion_zero o := r228_constant_zero o a (f.fn [])
  have h1 : r228AnglePoly o (r249Base o b) (r249Deep o b d (appL (appL s0 [c0]) w0))
      (TreeR.ofQ (r249Lambda b d (Word.depth (appL (appL s0 [c0]) w0)))) (r228Finite o a c hc) = omegaHaarCompletion_zero o :=
    (congrArg (r228AnglePoly o (r249Base o b) _ _) hzero).trans (r228_anglePoly_zero o _ _ _)
  have h2 := r249_blockSum_poly o b d h s0 c0 w0 A L (fun u _ => omegaHaarCodeAmplitude_balanced b f hf u)
  rw [h1,omegaHaarCompletion_zero_add]
  exact h2


theorem r249_annihilating_polynomial (o : OmegaNode TreeN.zero) (b d : TreeN) (h : TreeN.PathLE b d)
    (s0 : R248Word b) (c0 : Child (r248Arity b)) (w0 : R248Word b) (U : R174Vector o) :
    r228AnglePoly o (r249Base o b) (r249Deep o b d (appL (appL s0 [c0]) w0))
      (TreeR.ofQ (r249Lambda b d (Word.depth (appL (appL s0 [c0]) w0)))) U = omegaHaarCompletion_zero o :=
  r228_anglePoly_of_finite o (r249Base o b)
    (r249Deep o b d (appL (appL s0 [c0]) w0))
    (TreeR.ofQ (r249Lambda b d (Word.depth (appL (appL s0 [c0]) w0)))) (r249_finite_poly o b d h s0 c0 w0) U
end LocalStar.Rootless
