import Rootless_Global.G586TernaryCorrectionLayers
import Rootless_Global.G446FiniteHaarBlockDecomposition
import Rootless_Global.G470HaarProjectionFormCompatibility
import Rootless_Global.G526HaarDirectedStages
import ConsolidatedR93.P55StageScale
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy FTree Ground PolyId


abbrev p55H_ternaryQ : TreeN := TreeN.succ (TreeN.succ TreeN.one)

def p55H_layerAmplitude (n : TreeN) : TreeN → QStar :=
  omegaTernaryCorrectionAmplitude
    (eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ n))))

def p55H_layerPot (n : TreeN) : FinPot p55H_ternaryQ :=
  omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _))
    (fun _ => p55H_layerAmplitude n)
    (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) n))

def p55H_constantPot : FinPot p55H_ternaryQ :=
  omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _))
    (omegaHaarConstantCode p55H_ternaryQ
      (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero))))

def p55H_trunc : TreeN → FinPot p55H_ternaryQ
  | [] => p55H_constantPot
  | _ :: n => (p55H_trunc n).add (p55H_layerPot n)

theorem p55H_trunc_zero : p55H_trunc TreeN.zero = p55H_constantPot := rfl

theorem p55H_trunc_step (n : TreeN) :
    p55H_trunc (TreeN.succ n) = (p55H_trunc n).add (p55H_layerPot n) := rfl

theorem p55H_layerAmplitude_balanced (n : TreeN) :
    FinSum.sumC p55H_ternaryQ (fun c => p55H_layerAmplitude n c.idx) = 𝟘 := by
  exact omegaTernaryCorrectionAmplitude_balanced _

theorem p55H_layerPot_values (n : TreeN) (w : Word (Child p55H_ternaryQ)) :
    (p55H_layerPot n).fn w =
      sumL (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) n))
        (fun u => omegaHaarBlockValue u (p55H_layerAmplitude n) w) := by
  unfold p55H_layerPot
  exact omegaHaarBlockPotSum_values
    (natCast_pos (TreeN.zero_lt_succ _))
    (fun _ => p55H_layerAmplitude n)
    (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) n))
    (fun _ _ => p55H_layerAmplitude_balanced n) w

theorem p55H_layerPot_balanced (n : TreeN) :
    OmegaHaarFiniteBalanced (p55H_layerPot n) := by
  let hq : (𝟘 : QStar) < natCast p55H_ternaryQ := natCast_pos (TreeN.zero_lt_succ _)
  let A := fun _ : Word (Child p55H_ternaryQ) => p55H_layerAmplitude n
  have h (L : List (Word (Child p55H_ternaryQ))) :
      OmegaHaarFiniteBalanced (omegaHaarBlockPotSum hq A L) := by
    induction L with
    | nil =>
      exact omegaHaarFiniteBalanced_zero _
    | cons u L ih =>
      change OmegaHaarFiniteBalanced
        ((omegaCylinderCodePot hq (omegaHaarBlockCode u (A u))).add
          (omegaHaarBlockPotSum hq A L))
      exact omegaHaarFiniteBalanced_add _ _ (omegaHaarWordPot_balanced _) ih
  exact h _

theorem p55H_constantPot_balanced :
    OmegaHaarFiniteBalanced p55H_constantPot :=
  omegaHaarWordPot_balanced _

theorem p55H_trunc_balanced (n : TreeN) :
    OmegaHaarFiniteBalanced (p55H_trunc n) := by
  induction n with
  | nil => exact p55H_constantPot_balanced
  | cons c n ih =>
    cases c
    exact omegaHaarFiniteBalanced_add _ _ ih (p55H_layerPot_balanced n)

theorem p55H_trunc_balance_fixed (n : TreeN) :
    FinPot.Eqv (omegaHaarBalancePot (p55H_trunc n)) (p55H_trunc n) :=
  omegaHaarBalancePot_fixed _ (p55H_trunc_balanced n)

def P55HFormTailBound : Prop :=
  ∀ i j : TreeN, TreeN.PathLE i j →
    (omegaHaarStageForm TreeN.one).sq
      ((p55H_trunc j).sub (p55H_trunc i)) ≤ eps (K := QStar) i

theorem p55H_trunc_cauchy (ht : P55HFormTailBound)
    (k i j : TreeN) (hi : TreeN.PathLE (k+k) i)
    (hj : TreeN.PathLE (k+k) j) :
    (omegaHaarStageForm TreeN.one).sq
      ((p55H_trunc i).sub (p55H_trunc j)) ≤
      eps (K := QStar) k * eps k := by
  rw [← eps_add (K := QStar) k k]
  cases TreeN.le_or_lt i j with
  | inl hij =>
    rw [(omegaHaarStageForm TreeN.one).sq_sub_comm]
    exact TOField.le_trans (ht i j hij) (eps_le_eps hi)
  | inr hji =>
    exact TOField.le_trans (ht j i (TreeN.le_of_lt hji)) (eps_le_eps hj)

def p55H_MC (ht : P55HFormTailBound) : MC (omegaHaarStageForm TreeN.one) where
  seq := p55H_trunc
  mod := fun k => k+k
  cauchy := p55H_trunc_cauchy ht

def p55H_stage (ht : P55HFormTailBound) : OmegaHaarBalancedStage TreeN.one :=
  ⟨cls (p55H_MC ht), by
    apply (cls_eq_iff _ _).mpr
    intro k
    refine ⟨TreeN.zero, fun n _ => ?_⟩
    change (omegaHaarStageForm TreeN.one).sq
      ((omegaHaarBalancePot (p55H_trunc n)).sub (p55H_trunc n)) ≤
      eps k * eps k
    have he : FinPot.Eqv
        ((omegaHaarBalancePot (p55H_trunc n)).sub (p55H_trunc n))
        ((p55H_trunc n).sub (p55H_trunc n)) := by
      intro w
      change (omegaHaarBalancePot (p55H_trunc n)).fn w +
        -(p55H_trunc n).fn w = _
      rw [p55H_trunc_balance_fixed n w]
      rfl
    rw [(omegaHaarStageForm TreeN.one).sq_congr he,
      (omegaHaarStageForm TreeN.one).sq_sub_self]
    exact Energy.epsq_nonneg' k⟩


/-! ## R95C – Lift-Auswertung der Trunkierungen (T5, T6, Schichtschritt für T4) (Claude) -/

/-- Lift eines Blockcodes = die verschobene Haar-Mode am ausgewählten Knoten `u`. -/
theorem r95C_blockLift (root : OmegaNode TreeN.zero) (u : Word (Child p55H_ternaryQ))
    (A : TreeN → QStar) (hA : FinSum.sumC p55H_ternaryQ (fun c => A c.idx) = 𝟘) :
    omegaHaarFiniteLift TreeN.one root
        (omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode u A)) =
      fun v => omegaShiftedHaarMode (TreeN.succ TreeN.one) (omegaSelectedWordNode TreeN.zero root u)
        (omegaFiniteSectorAmplitudeExtend TreeN.one (fun c => A c.idx)) v := by
  funext v
  let hq : (𝟘 : QStar) < natCast p55H_ternaryQ := natCast_pos (TreeN.zero_lt_succ _)
  let p := omegaCylinderCodePot hq (omegaHaarBlockCode u A)
  have hval := omegaHaarBlockCodePot_values hq u A hA
  have hamp : ∀ u', omegaHaarCodeAmplitude TreeN.one p u' =
      if u' = u then omegaFiniteSectorAmplitudeExtend TreeN.one (fun c => A c.idx) else fun _ => 𝟘 := by
    intro u'
    unfold omegaHaarCodeAmplitude
    by_cases hu : u' = u
    · rw [ite_eq_left hu]
      apply congrArg (omegaFiniteSectorAmplitudeExtend TreeN.one)
      funext c
      rw [hval (c::u')]
      unfold omegaHaarBlockValue
      exact ite_eq_left hu
    · rw [ite_eq_right hu]
      funext k
      unfold omegaFiniteSectorAmplitudeExtend
      split
      · exact (hval _).trans (ite_eq_right hu)
      · rfl
  let N := TreeN.maxN p.dep (Word.depth u)
  change omegaHaarCoefficientPotential TreeN.one root p v + p.fn [] = _
  rw [show p.fn [] = 𝟘 from hval [], add_zero,
    omegaHaarCoefficientPotential_on TreeN.one root v p N (TreeN.le_maxN_left _ _)]
  let f := fun _ : Word (Child p55H_ternaryQ) =>
    omegaShiftedHaarMode (TreeN.succ TreeN.one) (omegaSelectedWordNode TreeN.zero root u)
      (omegaFiniteSectorAmplitudeExtend TreeN.one (fun c => A c.idx)) v
  have he : sumL (Tfull p55H_ternaryQ N).verts (fun u' => omegaShiftedHaarMode (TreeN.succ TreeN.one)
      (omegaSelectedWordNode TreeN.zero root u') (omegaHaarCodeAmplitude TreeN.one p u') v) =
      sumL (Tfull p55H_ternaryQ N).verts (fun u' => pt u u' * f u') := by
    apply sumL_congr
    intro u' _
    rw [hamp u']
    by_cases hu : u' = u
    · subst u'
      rw [ite_eq_left rfl, pt_self, one_mul]
    · rw [ite_eq_right hu, omegaShiftedHaarMode_zeroAmplitude, pt_ne hu, zero_mul]
  rw [he]
  exact sumL_pt_mem (Tfull p55H_ternaryQ N).nodup ((Tfull_mem N u).mpr (TreeN.le_maxN_right _ _)) f

theorem r95C_zeroLift (root : OmegaNode TreeN.zero) :
    omegaHaarFiniteLift TreeN.one root (FinPot.zero : FinPot p55H_ternaryQ) = fun _ => 𝟘 := by
  funext v
  change omegaHaarCoefficientPotential TreeN.one root FinPot.zero v + 𝟘 = 𝟘
  rw [add_zero]
  apply sumL_eq_zero
  intro u _
  have h0 : omegaHaarCodeAmplitude TreeN.one (FinPot.zero : FinPot p55H_ternaryQ) u = fun _ => 𝟘 := by
    funext k
    unfold omegaHaarCodeAmplitude omegaFiniteSectorAmplitudeExtend
    split <;> rfl
  rw [h0]
  exact omegaShiftedHaarMode_zeroAmplitude _ _ _

/-- Lift einer Blocksumme = Summe der Moden. -/
theorem r95C_blockPotSumLift (root : OmegaNode TreeN.zero)
    (A : Word (Child p55H_ternaryQ) → TreeN → QStar) (L : List (Word (Child p55H_ternaryQ)))
    (hA : ∀ u, FinSum.sumC p55H_ternaryQ (fun c => A u c.idx) = 𝟘) (v : OmegaNode TreeN.zero) :
    omegaHaarFiniteLift TreeN.one root (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L) v =
      sumL L (fun u => omegaShiftedHaarMode (TreeN.succ TreeN.one) (omegaSelectedWordNode TreeN.zero root u)
        (omegaFiniteSectorAmplitudeExtend TreeN.one (fun c => A u c.idx)) v) := by
  induction L with
  | nil => exact congrFun (r95C_zeroLift root) v
  | cons u L ih =>
    change omegaHaarFiniteLift TreeN.one root
      ((omegaCylinderCodePot (natCast_pos (TreeN.zero_lt_succ _)) (omegaHaarBlockCode u (A u))).add
        (omegaHaarBlockPotSum (natCast_pos (TreeN.zero_lt_succ _)) A L)) v = _
    rw [omegaHaarFiniteLift_add]
    dsimp only
    rw [r95C_blockLift root u (A u) (hA u), ih]
    rfl

theorem r95C_trunc_nil (N : TreeN) : (p55H_trunc N).fn [] = eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) := by
  induction N with
  | nil => exact omegaHaarConstantCodePot_nil _ _ _
  | cons c N ih =>
    cases c
    change (p55H_trunc N).fn [] + (p55H_layerPot N).fn [] = _
    rw [ih, p55H_layerPot_values, sumL_eq_zero (f := fun u => omegaHaarBlockValue u (p55H_layerAmplitude N) []) (fun _ _ => rfl), add_zero]

/-- **T5.** Außerhalb des Kegels der Stufenwurzel ist jeder endliche Lift gleich seiner Konstanten. -/
theorem r95C_lift_exterior (root v : OmegaNode TreeN.zero) (p : FinPot p55H_ternaryQ)
    (hv : ¬ OmegaInCone TreeN.zero root v) :
    omegaHaarFiniteLift TreeN.one root p v = p.fn [] := by
  change omegaHaarCoefficientPotential TreeN.one root p v + p.fn [] = _
  have hs : omegaHaarCoefficientPotential TreeN.one root p v = 𝟘 := by
    apply sumL_eq_zero
    intro u _
    apply omegaShiftedHaarMode_exterior
    intro hc
    apply hv
    obtain ⟨w,hw⟩ := hc
    refine ⟨appL w (ArityEmbedding.wordOmega u), ?_⟩
    rw [omegaDescend_appL_words]
    exact hw
  rw [hs, zero_add]

theorem r95C_trunc_exterior (root v : OmegaNode TreeN.zero) (N : TreeN)
    (hv : ¬ OmegaInCone TreeN.zero root v) :
    omegaHaarFiniteLift TreeN.one root (p55H_trunc N) v = eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) :=
  (r95C_lift_exterior root v _ hv).trans (r95C_trunc_nil N)

/-- **Schichtschritt (T4-Kern).** -/
theorem r95C_trunc_step_lift (root v : OmegaNode TreeN.zero) (N : TreeN) :
    omegaHaarFiniteLift TreeN.one root (p55H_trunc (TreeN.succ N)) v =
      omegaHaarFiniteLift TreeN.one root (p55H_trunc N) v +
        sumL (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) N))
          (fun u => omegaShiftedHaarMode (TreeN.succ TreeN.one) (omegaSelectedWordNode TreeN.zero root u)
            (omegaFiniteSectorAmplitudeExtend TreeN.one (fun c => p55H_layerAmplitude N c.idx)) v) := by
  rw [p55H_trunc_step, omegaHaarFiniteLift_add]
  dsimp only
  unfold p55H_layerPot
  rw [r95C_blockPotSumLift root (fun _ => p55H_layerAmplitude N) _ (fun _ => p55H_layerAmplitude_balanced N) v]

/-- Schließlich konstante rationale Folgen konvergieren gegen ihren Wert. -/
theorem r95C_converges_eventually (f : TreeN → QStar) (r : QStar) (M : TreeN)
    (h : ∀ n, TreeN.PathLE M n → f n = r) :
    TreeR.ConvergesTo (fun n => TreeR.ofQ (f n)) (TreeR.ofQ r) := by
  intro k
  refine ⟨M, fun n hn => ?_⟩
  change TreeR.ofQ (f n) ≤ _ ∧ _ ≤ TreeR.ofQ (f n) + _
  rw [h n hn, ← TreeR.ofQ_add]
  have hle : TreeR.ofQ r ≤ TreeR.ofQ (r + eps (K := QStar) k) :=
    TreeR.ofQ_le_ofQ (TOField.le_add_of_nonneg_right (eps_nonneg k))
  exact ⟨hle, hle⟩

/-- **T6.** Das Stufenpotential ist der schließlich konstante Wert der endlichen Lifts. -/
theorem r95C_stagePotential_of_eventually (ht : P55HFormTailBound) (root v : OmegaNode TreeN.zero)
    (r : QStar) (M : TreeN)
    (h : ∀ n, TreeN.PathLE M n → omegaHaarFiniteLift TreeN.one root (p55H_trunc n) v = r) :
    omegaHaarStagePotential root TreeN.one (p55H_stage ht) v = TreeR.ofQ r := by
  let hq : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ TreeN.one)) := natCast_pos (TreeN.zero_lt_succ _)
  let hp : (𝟘 : QStar) ≤ natCast (TreeN.succ (TreeN.succ TreeN.one)) + -𝟙 :=
    le_of_lt (omegaHaarBranching_sub_one_pos TreeN.one)
  have hconv := omegaHaarRealLiftMC_pointwise TreeN.one root hq hp
    (omegaHaarFormBalanceMC hq hp (p55H_MC ht))
    (fun n => omegaHaarBalancePot_balanced hq ((p55H_MC ht).seq n))
    TreeZ.zeroZ (TreeN.succ TreeN.zero) (TreeN.succ_ne_zero TreeN.zero) v
  have hseq : (fun n => TreeR.ofQ (omegaHaarFiniteLift TreeN.one root
      ((omegaHaarFormBalanceMC hq hp (p55H_MC ht)).seq n) v)) =
      fun n => TreeR.ofQ (omegaHaarFiniteLift TreeN.one root (p55H_trunc n) v) := by
    funext n
    change TreeR.ofQ (omegaHaarFiniteLift TreeN.one root (omegaHaarBalancePot (p55H_trunc n)) v) = _
    rw [omegaHaarFiniteLift_congr TreeN.one root (p55H_trunc_balance_fixed n)]
  rw [hseq] at hconv
  exact TreeR.limit_unique hconv (r95C_converges_eventually _ r M h)

theorem r95C_binDepth (u : Word (Child (TreeN.succ TreeN.one))) :
    Word.depth (omegaBinaryIntoTernary u) = Word.depth u := by
  induction u with
  | nil => rfl
  | cons c u ih => exact congrArg TreeN.succ ih

/-- **T4, Schichtauswertung.** Liegt `w = t ++ bin u0` mit binärem `u0` der Tiefe `N`, so trägt
die Schicht `N` genau die Mode am Knoten `bin u0` bei. -/
theorem r95C_layer_at (root : OmegaNode TreeN.zero) (N : TreeN)
    (u0 : Word (Child (TreeN.succ TreeN.one))) (hu0 : Word.depth u0 = N)
    (t : Word (Child p55H_ternaryQ)) :
    sumL (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) N))
        (fun u => omegaShiftedHaarMode (TreeN.succ TreeN.one) (omegaSelectedWordNode TreeN.zero root u)
          (omegaFiniteSectorAmplitudeExtend TreeN.one (fun c => p55H_layerAmplitude N c.idx))
          (omegaSelectedWordNode TreeN.zero root (appL t (omegaBinaryIntoTernary u0)))) =
      omegaNoteSectorProfile (TreeN.succ TreeN.one) (Word.depth t)
        (omegaFiniteSectorAmplitudeExtend TreeN.one (fun c => p55H_layerAmplitude N c.idx)
          (omegaSectorFirst (ArityEmbedding.wordOmega t))) := by
  let Ã := omegaFiniteSectorAmplitudeExtend TreeN.one (fun c => p55H_layerAmplitude N c.idx)
  let F := omegaNoteSectorProfile (TreeN.succ TreeN.one) (Word.depth t) (Ã (omegaSectorFirst (ArityEmbedding.wordOmega t)))
  rw [FTree.sumL_mapL]
  have he : sumL (omegaSectorWords (TreeN.succ TreeN.one) N) (fun u' =>
      omegaShiftedHaarMode (TreeN.succ TreeN.one) (omegaSelectedWordNode TreeN.zero root (omegaBinaryIntoTernary u')) Ã
        (omegaSelectedWordNode TreeN.zero root (appL t (omegaBinaryIntoTernary u0)))) =
      sumL (omegaSectorWords (TreeN.succ TreeN.one) N) (fun u' => pt u0 u' * F) := by
    apply sumL_congr
    intro u' hu'
    by_cases h : u' = u0
    · subst u'
      rw [pt_self, one_mul, omegaSelectedWordNode_appL, omegaShiftedHaarMode_selected]
    · rw [pt_ne h, zero_mul]
      apply omegaShiftedHaarMode_exterior
      intro hc
      obtain ⟨a,ha⟩ := (omegaSelectedCone_iff_suffix TreeN.zero root (omegaBinaryIntoTernary u')
        (appL t (omegaBinaryIntoTernary u0))).mp hc
      have hd : Word.depth (omegaBinaryIntoTernary u0) = Word.depth (omegaBinaryIntoTernary u') := by
        rw [r95C_binDepth, r95C_binDepth, hu0, omegaSectorWords_depth _ N u' hu']
      apply h
      apply omegaBinaryIntoTernary_injective
      cases omegaHaarAppL_split t a _ _ ha with
      | inl hx => exact (omegaHaarSuffix_same_depth _ _ hd hx).symm
      | inr hx => exact omegaHaarSuffix_same_depth _ _ hd.symm hx
  rw [he]
  have hm : InL u0 (omegaSectorWords (TreeN.succ TreeN.one) N) := by
    rw [← hu0]
    exact omegaSectorWords_complete _ u0
  exact sumL_pt_mem (omegaSectorWords_nodup _ N) hm (fun _ => F)

/-- **T4, Schicht ohne Beitrag.** -/
theorem r95C_layer_off (root : OmegaNode TreeN.zero) (N : TreeN) (w : Word (Child p55H_ternaryQ))
    (h : ∀ u', InL u' (omegaSectorWords (TreeN.succ TreeN.one) N) →
      ¬ ∃ t : Word (Child p55H_ternaryQ), w = appL t (omegaBinaryIntoTernary u')) :
    sumL (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) N))
        (fun u => omegaShiftedHaarMode (TreeN.succ TreeN.one) (omegaSelectedWordNode TreeN.zero root u)
          (omegaFiniteSectorAmplitudeExtend TreeN.one (fun c => p55H_layerAmplitude N c.idx))
          (omegaSelectedWordNode TreeN.zero root w)) = 𝟘 := by
  rw [FTree.sumL_mapL]
  apply sumL_eq_zero
  intro u' hu'
  apply omegaShiftedHaarMode_exterior
  intro hc
  exact h u' hu' ((omegaSelectedCone_iff_suffix TreeN.zero root _ w).mp hc)

theorem r95C_constLift (root v : OmegaNode TreeN.zero) :
    omegaHaarFiniteLift TreeN.one root p55H_constantPot v = eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) := by
  change omegaHaarCoefficientPotential TreeN.one root p55H_constantPot v + p55H_constantPot.fn [] = _
  rw [show p55H_constantPot.fn [] = eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) from
    omegaHaarConstantCodePot_nil _ _ _]
  have hs : omegaHaarCoefficientPotential TreeN.one root p55H_constantPot v = 𝟘 := by
    apply sumL_eq_zero
    intro u _
    have h0 : omegaHaarCodeAmplitude TreeN.one p55H_constantPot u = fun _ => 𝟘 := by
      funext k
      unfold omegaHaarCodeAmplitude omegaFiniteSectorAmplitudeExtend
      split
      · exact omegaHaarConstantCodePot_cons _ _ _ _ _
      · rfl
    rw [h0]
    exact omegaShiftedHaarMode_zeroAmplitude _ _ _
  rw [hs, zero_add]

def r95C_v (i : TreeN) : PE := PE.var i
def r95C_i0 : TreeN := TreeN.zero
def r95C_i1 : TreeN := TreeN.succ TreeN.zero
def r95C_i2 : TreeN := TreeN.succ (TreeN.succ TreeN.zero)
def r95C_i3 : TreeN := TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))

-- f = eps 2, d = Abklingwert
theorem r95C_cert_base : polyCheck (r95C_v r95C_i0)
    (r95C_v r95C_i0 + (r95C_v r95C_i0 + -r95C_v r95C_i0 + -(r95C_v r95C_i1 * r95C_v r95C_i0) +
      r95C_v r95C_i0 * r95C_v r95C_i1)) = true := by decide +kernel

-- f, E = eps(J+3), d = decay(k+1), D
theorem r95C_cert_step : polyCheck
    (r95C_v r95C_i0 + (r95C_v r95C_i0 + -r95C_v r95C_i1 +
      -((PE.one + (PE.one + (PE.one + PE.zero))) * r95C_v r95C_i2 * r95C_v r95C_i1) +
      r95C_v r95C_i0 * r95C_v r95C_i3))
    ((r95C_v r95C_i0 + (r95C_v r95C_i0 + -(r95C_v r95C_i1 + r95C_v r95C_i1) +
      -(r95C_v r95C_i2 * (r95C_v r95C_i1 + r95C_v r95C_i1)) + r95C_v r95C_i0 * r95C_v r95C_i3)) +
      r95C_v r95C_i1 * (PE.one + -r95C_v r95C_i2)) = true := by decide +kernel

/-- **T4, geschlossene Form auf binären Anfangsstücken.** Für `w = t ++ bin u0`, `J = |u0|`, `k = |t|`:
`Lift(H_J)(w) = 1/4 + (1/4 − 2^{−(J+2)} − 3^{−k}·2^{−(J+2)} + (1/4)·3^{−|w|})`. -/
theorem r95C_lift_binarySuffix (root : OmegaNode TreeN.zero) :
    ∀ (u0 : Word (Child (TreeN.succ TreeN.one))) (t : Word (Child p55H_ternaryQ)),
      omegaHaarFiniteLift TreeN.one root (p55H_trunc (Word.depth u0))
          (omegaSelectedWordNode TreeN.zero root (appL t (omegaBinaryIntoTernary u0))) =
        eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) +
          (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) +
            -eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth u0))) +
            -(omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth t) *
                eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth u0)))) +
            eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) *
              omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (appL t (omegaBinaryIntoTernary u0)))) := by
  intro u0
  induction u0 with
  | nil =>
    intro t
    change omegaHaarFiniteLift TreeN.one root p55H_constantPot _ = _
    rw [r95C_constLift]
    change _ = _ + (_ + _ + -(omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth t) * _) +
      _ * omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (appL t [])))
    rw [appL_nil]
    exact polyCheck_sound (ρ := lookup [eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)),
      omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth t)]) r95C_cert_base
  | cons c u0 ih =>
    intro t
    let ic : Child p55H_ternaryQ := Child.incl UnitChild.only c
    have hw : appL t (omegaBinaryIntoTernary (c::u0)) = appL (appL t [ic]) (omegaBinaryIntoTernary u0) := by
      rw [appL_assoc]
      rfl
    have hdt : Word.depth (appL t [ic]) = TreeN.succ (Word.depth t) := by
      rw [WordAlg.depth_appL, show Word.depth ([ic] : Word (Child p55H_ternaryQ)) = TreeN.one from rfl,
        TreeN.add_comm (Word.depth t) TreeN.one]
      rfl
    have hfirst : omegaSectorFirst (ArityEmbedding.wordOmega (appL t [ic])) = c.idx :=
      (omegaSectorFirst_wordOmega_suffix t [] ic).trans rfl
    have hamp : omegaFiniteSectorAmplitudeExtend TreeN.one
        (fun d => p55H_layerAmplitude (Word.depth u0) d.idx) c.idx =
        eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (Word.depth u0)))) := by
      have he := congrFun (omegaFiniteSectorAmplitudeTable_extend TreeN.one
        (fun d => p55H_layerAmplitude (Word.depth u0) d.idx)) ic
      change omegaFiniteSectorAmplitudeExtend TreeN.one
        (fun d => p55H_layerAmplitude (Word.depth u0) d.idx) c.idx = p55H_layerAmplitude (Word.depth u0) c.idx at he
      rw [he]
      unfold p55H_layerAmplitude omegaTernaryCorrectionAmplitude
      apply ite_eq_right
      intro heq
      have hl := c.lt
      rw [heq] at hl
      exact TreeN.lt_irrefl _ hl
    have hstep := r95C_trunc_step_lift root
      (omegaSelectedWordNode TreeN.zero root (appL t (omegaBinaryIntoTernary (c::u0)))) (Word.depth u0)
    change omegaHaarFiniteLift TreeN.one root (p55H_trunc (TreeN.succ (Word.depth u0))) _ = _
    rw [hstep, hw, ih (appL t [ic]), r95C_layer_at root (Word.depth u0) u0 rfl (appL t [ic]), hfirst, hamp, hdt]
    unfold omegaNoteSectorProfile
    rw [← eps_succ_add (TreeN.succ (TreeN.succ (Word.depth u0))),
      ← omegaNoteDecay_subdivision (TreeN.succ TreeN.one) (Word.depth t)]
    exact (polyCheck_sound (ρ := lookup [eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)),
      eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (Word.depth u0)))),
      omegaNoteDecay (TreeN.succ TreeN.one) (TreeN.succ (Word.depth t)),
      omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (appL (appL t [ic]) (omegaBinaryIntoTernary u0)))])
      r95C_cert_step).symm

-- f, E, d, D:  Austritt
theorem r95C_cert_exit : polyCheck
    ((r95C_v r95C_i0 + (r95C_v r95C_i0 + -(r95C_v r95C_i1 + r95C_v r95C_i1) +
      -(r95C_v r95C_i2 * (r95C_v r95C_i1 + r95C_v r95C_i1)) + r95C_v r95C_i0 * r95C_v r95C_i3)) +
      -(r95C_v r95C_i1 + r95C_v r95C_i1) * (PE.one + -r95C_v r95C_i2))
    (r95C_v r95C_i0 + (r95C_v r95C_i0 + -((r95C_v r95C_i1 + r95C_v r95C_i1) + (r95C_v r95C_i1 + r95C_v r95C_i1)) +
      r95C_v r95C_i0 * r95C_v r95C_i3)) = true := by decide +kernel

/-- Beitrag der Schicht `N` am Knoten `v`. -/
def r95C_layer (root : OmegaNode TreeN.zero) (N : TreeN) (v : OmegaNode TreeN.zero) : QStar :=
  sumL (mapL omegaBinaryIntoTernary (omegaSectorWords (TreeN.succ TreeN.one) N))
    (fun u => omegaShiftedHaarMode (TreeN.succ TreeN.one) (omegaSelectedWordNode TreeN.zero root u)
      (omegaFiniteSectorAmplitudeExtend TreeN.one (fun c => p55H_layerAmplitude N c.idx)) v)

/-- Schichten ab der Worttiefe tragen nichts bei. -/
theorem r95C_layer_deep (root : OmegaNode TreeN.zero) (N : TreeN) (w : Word (Child p55H_ternaryQ))
    (h : TreeN.PathLE (Word.depth w) N) :
    r95C_layer root N (omegaSelectedWordNode TreeN.zero root w) = 𝟘 := by
  unfold r95C_layer
  rw [FTree.sumL_mapL]
  apply sumL_eq_zero
  intro u' hu'
  letI : Decidable (OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root (omegaBinaryIntoTernary u'))
      (omegaSelectedWordNode TreeN.zero root w)) := omegaConeDecidable _ _
  by_cases hc : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero root (omegaBinaryIntoTernary u'))
      (omegaSelectedWordNode TreeN.zero root w)
  · obtain ⟨a,ha⟩ := (omegaSelectedCone_iff_suffix TreeN.zero root _ w).mp hc
    have hdb : Word.depth (omegaBinaryIntoTernary u') = N := by
      rw [r95C_binDepth]; exact omegaSectorWords_depth _ N u' hu'
    have hge : TreeN.PathLE N (Word.depth w) := by
      rw [ha, WordAlg.depth_appL, hdb, TreeN.add_comm]
      exact TreeN.le_add N (Word.depth a)
    have hd : Word.depth w = Word.depth (omegaBinaryIntoTernary u') := by
      rw [hdb]; exact TreeN.le_antisymm h hge
    have hweq := omegaHaarSuffix_same_depth w (omegaBinaryIntoTernary u') hd ⟨a,ha⟩
    rw [hweq]
    exact omegaShiftedHaarMode_root _ _ _
  · exact omegaShiftedHaarMode_exterior _ _ _ _ hc

/-- Stabilisierung der Trunkierungen. -/
theorem r95C_trunc_stable (root v : OmegaNode TreeN.zero) (N0 : TreeN)
    (hz : ∀ J, TreeN.PathLE N0 J → r95C_layer root J v = 𝟘) :
    ∀ N, TreeN.PathLE N0 N →
      omegaHaarFiniteLift TreeN.one root (p55H_trunc N) v = omegaHaarFiniteLift TreeN.one root (p55H_trunc N0) v := by
  intro N
  induction N with
  | nil =>
    intro h
    rw [TreeN.le_antisymm h (TreeN.zero_le N0)]
  | cons c N ih =>
    intro h
    cases c
    rcases TreeN.eq_or_lt_of_le h with e | hlt
    · rw [e]
    · have hN : TreeN.PathLE N0 N := TreeN.le_of_lt_succ hlt
      refine (r95C_trunc_step_lift root v N).trans ?_
      change _ + r95C_layer root N v = _
      rw [hz N hN, add_zero, ih hN]

/-- **T4, rein binäre Wörter.** -/
theorem r95C_lift_pureBinary (root : OmegaNode TreeN.zero) (u0 : Word (Child (TreeN.succ TreeN.one)))
    (N : TreeN) (hN : TreeN.PathLE (Word.depth u0) N) :
    omegaHaarFiniteLift TreeN.one root (p55H_trunc N)
        (omegaSelectedWordNode TreeN.zero root (omegaBinaryIntoTernary u0)) =
      eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) +
        (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) +
          -eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth u0))) +
          -(omegaNoteDecay (TreeN.succ TreeN.one) TreeN.zero *
              eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth u0)))) +
          eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) *
            omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (omegaBinaryIntoTernary u0))) := by
  rw [r95C_trunc_stable root _ (Word.depth u0)
    (fun J hJ => r95C_layer_deep root J _ (by rw [r95C_binDepth]; exact hJ)) N hN]
  exact r95C_lift_binarySuffix root u0 []

/-- Ein Binärwort enthält den Buchstaben 2 nicht. -/
theorem r95C_bin_no_two (two : Child p55H_ternaryQ) (h2 : two.idx = TreeN.succ TreeN.one) :
    ∀ (u' : Word (Child (TreeN.succ TreeN.one))) (b x : Word (Child p55H_ternaryQ)),
      omegaBinaryIntoTernary u' ≠ appL b (two :: x) := by
  intro u'
  induction u' with
  | nil =>
    intro b x he
    cases b with
    | nil => cases he
    | cons d b => cases he
  | cons c u' ih =>
    intro b x he
    cases b with
    | nil =>
      have hc := congrArg Child.idx (List.cons.inj he).1
      change c.idx = two.idx at hc
      have hl := c.lt
      rw [hc, h2] at hl
      exact TreeN.lt_irrefl _ hl
    | cons d b => exact ih b x (List.cons.inj he).2

/-- **T4, Austrittswörter** `w = t ++ [2] ++ bin u0`. -/
theorem r95C_lift_exit (root : OmegaNode TreeN.zero) (two : Child p55H_ternaryQ)
    (h2 : two.idx = TreeN.succ TreeN.one)
    (u0 : Word (Child (TreeN.succ TreeN.one))) (t : Word (Child p55H_ternaryQ))
    (N : TreeN) (hN : TreeN.PathLE (TreeN.succ (Word.depth u0)) N) :
    omegaHaarFiniteLift TreeN.one root (p55H_trunc N)
        (omegaSelectedWordNode TreeN.zero root (appL t (two :: omegaBinaryIntoTernary u0))) =
      eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) +
        (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) +
          -eps (K := QStar) (TreeN.succ (Word.depth u0)) +
          eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) *
            omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (appL t (two :: omegaBinaryIntoTernary u0)))) := by
  let w := appL t (two :: omegaBinaryIntoTernary u0)
  have hw : w = appL (appL t [two]) (omegaBinaryIntoTernary u0) := by
    change appL t (two :: omegaBinaryIntoTernary u0) = _
    rw [appL_assoc]
    rfl
  have hz : ∀ J, TreeN.PathLE (TreeN.succ (Word.depth u0)) J →
      r95C_layer root J (omegaSelectedWordNode TreeN.zero root w) = 𝟘 := by
    intro J hJ
    apply r95C_layer_off
    intro u' hu' ⟨a,ha⟩
    have hdb : Word.depth (omegaBinaryIntoTernary u') = J := by
      rw [r95C_binDepth]; exact omegaSectorWords_depth _ J u' hu'
    change appL t (two :: omegaBinaryIntoTernary u0) = appL a (omegaBinaryIntoTernary u') at ha
    cases omegaHaarAppL_split t a _ _ ha with
    | inl hx =>
      obtain ⟨b,hb⟩ := hx
      have hge : TreeN.PathLE J (TreeN.succ (Word.depth u0)) := by
        have hd := congrArg (fun z : Word (Child p55H_ternaryQ) => Word.depth z) hb
        change TreeN.succ (Word.depth (omegaBinaryIntoTernary u0)) = Word.depth (appL b (omegaBinaryIntoTernary u')) at hd
        rw [WordAlg.depth_appL, hdb, r95C_binDepth, TreeN.add_comm] at hd
        rw [hd]
        exact TreeN.le_add J (Word.depth b)
      have hdeq : Word.depth (two :: omegaBinaryIntoTernary u0) = Word.depth (omegaBinaryIntoTernary u') := by
        rw [hdb]
        change TreeN.succ (Word.depth (omegaBinaryIntoTernary u0)) = J
        rw [r95C_binDepth]
        exact TreeN.le_antisymm hJ hge
      have hs := omegaHaarSuffix_same_depth _ _ hdeq ⟨b,hb⟩
      exact r95C_bin_no_two two h2 u' [] (omegaBinaryIntoTernary u0) hs.symm
    | inr hx =>
      obtain ⟨b,hb⟩ := hx
      exact r95C_bin_no_two two h2 u' b (omegaBinaryIntoTernary u0) hb
  have hstab := r95C_trunc_stable root (omegaSelectedWordNode TreeN.zero root w) (TreeN.succ (Word.depth u0)) hz N hN
  change omegaHaarFiniteLift TreeN.one root (p55H_trunc N) (omegaSelectedWordNode TreeN.zero root w) = _
  rw [hstab]
  refine (r95C_trunc_step_lift root _ (Word.depth u0)).trans ?_
  have hdt : Word.depth (appL t [two]) = TreeN.succ (Word.depth t) := by
    rw [WordAlg.depth_appL, show Word.depth ([two] : Word (Child p55H_ternaryQ)) = TreeN.one from rfl,
      TreeN.add_comm (Word.depth t) TreeN.one]
    rfl
  have hfirst : omegaSectorFirst (ArityEmbedding.wordOmega (appL t [two])) = two.idx :=
    (omegaSectorFirst_wordOmega_suffix t [] two).trans rfl
  have hamp : omegaFiniteSectorAmplitudeExtend TreeN.one
      (fun d => p55H_layerAmplitude (Word.depth u0) d.idx) two.idx =
      -(eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (Word.depth u0)))) +
        eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (Word.depth u0))))) := by
    have he := congrFun (omegaFiniteSectorAmplitudeTable_extend TreeN.one
      (fun d => p55H_layerAmplitude (Word.depth u0) d.idx)) two
    change omegaFiniteSectorAmplitudeExtend TreeN.one
      (fun d => p55H_layerAmplitude (Word.depth u0) d.idx) two.idx = p55H_layerAmplitude (Word.depth u0) two.idx at he
    rw [he]
    unfold p55H_layerAmplitude omegaTernaryCorrectionAmplitude
    exact ite_eq_left h2
  rw [show Word.depth (appL t (two :: omegaBinaryIntoTernary u0)) =
      Word.depth (appL (appL t [two]) (omegaBinaryIntoTernary u0)) from congrArg Word.depth hw]
  rw [hw, r95C_lift_binarySuffix root u0 (appL t [two]), r95C_layer_at root (Word.depth u0) u0 rfl (appL t [two]),
    hfirst, hamp, hdt]
  unfold omegaNoteSectorProfile
  rw [← eps_succ_add (TreeN.succ (TreeN.succ (Word.depth u0))), ← eps_succ_add (TreeN.succ (Word.depth u0)),
    ← eps_succ_add (TreeN.succ (TreeN.succ (Word.depth u0)))]
  exact polyCheck_sound (ρ := lookup [eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)),
      eps (K := QStar) (TreeN.succ (TreeN.succ (TreeN.succ (Word.depth u0)))),
      omegaNoteDecay (TreeN.succ TreeN.one) (TreeN.succ (Word.depth t)),
      omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (appL (appL t [two]) (omegaBinaryIntoTernary u0)))])
    r95C_cert_exit

/-! ### Stufenpotential von `p55H_stage` (T4/T5 mit T6) -/

theorem r95C_stage_pureBinary (ht : P55HFormTailBound) (root : OmegaNode TreeN.zero)
    (u0 : Word (Child (TreeN.succ TreeN.one))) :
    omegaHaarStagePotential root TreeN.one (p55H_stage ht)
        (omegaSelectedWordNode TreeN.zero root (omegaBinaryIntoTernary u0)) =
      TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) +
        (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) +
          -eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth u0))) +
          -(omegaNoteDecay (TreeN.succ TreeN.one) TreeN.zero *
              eps (K := QStar) (TreeN.succ (TreeN.succ (Word.depth u0)))) +
          eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) *
            omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (omegaBinaryIntoTernary u0)))) :=
  r95C_stagePotential_of_eventually ht root _ _ (Word.depth u0) (r95C_lift_pureBinary root u0)

theorem r95C_stage_exit (ht : P55HFormTailBound) (root : OmegaNode TreeN.zero) (two : Child p55H_ternaryQ)
    (h2 : two.idx = TreeN.succ TreeN.one)
    (u0 : Word (Child (TreeN.succ TreeN.one))) (t : Word (Child p55H_ternaryQ)) :
    omegaHaarStagePotential root TreeN.one (p55H_stage ht)
        (omegaSelectedWordNode TreeN.zero root (appL t (two :: omegaBinaryIntoTernary u0))) =
      TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) +
        (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) +
          -eps (K := QStar) (TreeN.succ (Word.depth u0)) +
          eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero)) *
            omegaNoteDecay (TreeN.succ TreeN.one) (Word.depth (appL t (two :: omegaBinaryIntoTernary u0))))) :=
  r95C_stagePotential_of_eventually ht root _ _ (TreeN.succ (Word.depth u0)) (r95C_lift_exit root two h2 u0 t)

theorem r95C_stage_exterior (ht : P55HFormTailBound) (root v : OmegaNode TreeN.zero)
    (hv : ¬ OmegaInCone TreeN.zero root v) :
    omegaHaarStagePotential root TreeN.one (p55H_stage ht) v =
      TreeR.ofQ (eps (K := QStar) (TreeN.succ (TreeN.succ TreeN.zero))) :=
  r95C_stagePotential_of_eventually ht root v _ TreeN.zero (fun n _ => r95C_trunc_exterior root v n hv)

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.p55H_trunc_zero
#print axioms LocalStar.Rootless.p55H_trunc_step
#print axioms LocalStar.Rootless.p55H_layerAmplitude_balanced
#print axioms LocalStar.Rootless.p55H_layerPot_values
#print axioms LocalStar.Rootless.p55H_layerPot_balanced
#print axioms LocalStar.Rootless.p55H_constantPot_balanced
#print axioms LocalStar.Rootless.p55H_trunc_balanced
#print axioms LocalStar.Rootless.p55H_trunc_balance_fixed
#print axioms LocalStar.Rootless.p55H_trunc_cauchy
#print axioms LocalStar.Rootless.p55H_stage
#print axioms LocalStar.Rootless.r95C_blockLift
#print axioms LocalStar.Rootless.r95C_zeroLift
#print axioms LocalStar.Rootless.r95C_blockPotSumLift
#print axioms LocalStar.Rootless.r95C_trunc_nil
#print axioms LocalStar.Rootless.r95C_lift_exterior
#print axioms LocalStar.Rootless.r95C_trunc_exterior
#print axioms LocalStar.Rootless.r95C_trunc_step_lift
#print axioms LocalStar.Rootless.r95C_converges_eventually
#print axioms LocalStar.Rootless.r95C_stagePotential_of_eventually
#print axioms LocalStar.Rootless.r95C_binDepth
#print axioms LocalStar.Rootless.r95C_layer_at
#print axioms LocalStar.Rootless.r95C_layer_off
#print axioms LocalStar.Rootless.r95C_constLift
#print axioms LocalStar.Rootless.r95C_lift_binarySuffix
#print axioms LocalStar.Rootless.r95C_layer_deep
#print axioms LocalStar.Rootless.r95C_trunc_stable
#print axioms LocalStar.Rootless.r95C_lift_pureBinary
#print axioms LocalStar.Rootless.r95C_bin_no_two
#print axioms LocalStar.Rootless.r95C_lift_exit
#print axioms LocalStar.Rootless.r95C_stage_pureBinary
#print axioms LocalStar.Rootless.r95C_stage_exit
#print axioms LocalStar.Rootless.r95C_stage_exterior
