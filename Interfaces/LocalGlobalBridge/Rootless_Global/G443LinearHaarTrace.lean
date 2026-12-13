import Rootless_Global.G442ActualHaarModeTrace

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaCylinderLevelLift_add (q n : TreeN) (f g : OmegaCylinderLevelData q n) :
    omegaCylinderLevelLift q n (fun w => f w + g w) = fun w => omegaCylinderLevelLift q n f w + omegaCylinderLevelLift q n g w := by
  unfold omegaCylinderLevelLift
  rw [omegaCylinderLevelExtend_add q n f g] <;> rfl

theorem omegaCylinderLevelDetail_add (q n : TreeN) (f g : OmegaCylinderLevelData q (TreeN.succ n)) :
    omegaCylinderLevelDetail q n (fun w => f w + g w) = fun w => omegaCylinderLevelDetail q n f w + omegaCylinderLevelDetail q n g w := by
  unfold omegaCylinderLevelDetail
  rw [omegaCylinderLevelMean_add q n f g,omegaCylinderLevelLift_add]
  funext w
  change f w + g w + -(omegaCylinderLevelLift q n (omegaCylinderLevelMean q n f) w + omegaCylinderLevelLift q n (omegaCylinderLevelMean q n g) w) = _
  rw [neg_add]
  exact add_add_add_comm _ _ _ _

theorem omegaHaarWordPot_analyze_add (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) (f g : OmegaCylinderLevelData q n) :
    FinPot.Eqv (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (fun w => f w + g w)))
      ((omegaHaarWordPot (omegaLevelHaarAnalyze q hq n f)).add (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n g))) := by
  induction n with
  | nil =>
    intro w
    exact congrFun (omegaCylinderLevelExtend_add q TreeN.zero f g) w
  | cons c n ih =>
    cases c
    intro w
    change (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n (fun x => f x + g x)))).fn w +
      omegaCylinderLevelExtend q (TreeN.succ n) (omegaCylinderLevelDetail q n (fun x => f x + g x)) w =
      ((omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n f))).fn w +
        omegaCylinderLevelExtend q (TreeN.succ n) (omegaCylinderLevelDetail q n f) w) +
      ((omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n g))).fn w +
        omegaCylinderLevelExtend q (TreeN.succ n) (omegaCylinderLevelDetail q n g) w)
    rw [omegaCylinderLevelMean_add q n f g,omegaCylinderLevelDetail_add q n f g,omegaCylinderLevelExtend_add]
    have h := ih (omegaCylinderLevelMean q n f) (omegaCylinderLevelMean q n g) w
    change (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (fun x => omegaCylinderLevelMean q n f x + omegaCylinderLevelMean q n g x))).fn w =
      (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n f))).fn w +
      (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelMean q n g))).fn w at h
    rw [h]
    exact add_add_add_comm _ _ _ _

theorem omegaPotentialCylinderCodePot_add (q n axis : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (root : OmegaNode axis) (U V : OmegaNode axis → QStar) :
    FinPot.Eqv (omegaCylinderCodePot hq (omegaPotentialCylinderCode q n axis root (fun x => U x + V x)))
      ((omegaCylinderCodePot hq (omegaPotentialCylinderCode q n axis root U)).add
       (omegaCylinderCodePot hq (omegaPotentialCylinderCode q n axis root V))) :=
  omegaHaarWordPot_analyze_add q n hq _ _

theorem omegaPotentialCylinderTrace_add (b axis : TreeN) (root : OmegaNode axis)
    (U V : OmegaNode axis → QStar) (M N P : QStar)
    (hM : omegaEnergyBound axis U M) (hN : omegaEnergyBound axis V N)
    (hP : omegaEnergyBound axis (fun x => U x + V x) P)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    omegaPotentialCylinderTrace b axis root (fun x => U x + V x) P hP (omegaEnergyBound_nonneg _ _ _ hP) hp =
      Comp.add (omegaPotentialCylinderTrace b axis root U M hM (omegaEnergyBound_nonneg _ _ _ hM) hp)
        (omegaPotentialCylinderTrace b axis root V N hN (omegaEnergyBound_nonneg _ _ _ hN) hp) := by
  let q := TreeN.succ (TreeN.succ b)
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  let Q := omegaHaarWeightedForm q hq
  let X := omegaPotentialCylinderTraceMC b axis root U M hM (omegaEnergyBound_nonneg _ _ _ hM) hp
  let Y := omegaPotentialCylinderTraceMC b axis root V N hN (omegaEnergyBound_nonneg _ _ _ hN) hp
  let Z := omegaPotentialCylinderTraceMC b axis root (fun x => U x + V x) P hP (omegaEnergyBound_nonneg _ _ _ hP) hp
  change cls Z = cls (MC.add X Y)
  apply (cls_eq_iff Z (MC.add X Y)).mpr
  intro k
  refine ⟨TreeN.zero,?_⟩
  intro n _
  let a := X.seq n
  let d := Y.seq n
  let s := a.add d
  have h := omegaPotentialCylinderCodePot_add q n axis hq root U V
  have he : FinPot.Eqv ((Z.seq n).sub s) (s.sub s) := by
    intro w
    change (Z.seq n).fn w + -s.fn w = s.fn w + -s.fn w
    exact congrArg (fun t : QStar => t + -s.fn w) (h w)
  change Q.sq ((Z.seq n).sub s) ≤ eps k * eps k
  rw [Q.sq_congr he,Q.sq_sub_self]
  exact mul_self_nonneg _

def omegaHaarConstantCode (q : TreeN) (a : QStar) : OmegaFiniteCylinderCode q :=
  ⟨TreeN.zero,fun _ => a⟩

theorem omegaHaarConstantCode_at (q n : TreeN) (a : QStar) (w : Word (Child q)) (hw : Word.depth w = n) :
    omegaFiniteCylinderAt (omegaHaarConstantCode q a) n w = a := by
  unfold omegaFiniteCylinderAt
  rw [omegaCylinderLiftMany_oldWord]
  have hd0 : Word.depth w = n+TreeN.zero := hw.trans (TreeN.add_zero n).symm
  have hd := omegaCylinderOldWord_exactDepth TreeN.zero n w hd0
  exact omegaCylinderLevelExtend_restrict_at q TreeN.zero (fun _ => a) _ hd

theorem omegaPotentialCylinderTrace_constant (b axis : TreeN) (root : OmegaNode axis) (a M : QStar)
    (hM : omegaEnergyBound axis (fun _ => a) M) (h0 : 𝟘 ≤ M)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    omegaPotentialCylinderTrace b axis root (fun _ => a) M hM h0 hp =
      omegaFiniteCylinderEmbed _ (natCast_pos (TreeN.zero_lt_succ _)) (Quot.mk _ (omegaHaarConstantCode _ a)) := by
  let q := TreeN.succ (TreeN.succ b)
  have hq : (𝟘 : QStar) < natCast q := natCast_pos (TreeN.zero_lt_succ _)
  let Q := omegaHaarWeightedForm q hq
  let C := omegaHaarConstantCode q a
  let X := omegaPotentialCylinderTraceMC b axis root (fun _ => a) M hM h0 hp
  let Y := MC.const Q (omegaCylinderCodePot hq C)
  change cls X = cls Y
  apply (cls_eq_iff X Y).mpr
  intro k
  refine ⟨TreeN.zero,?_⟩
  intro n _
  let D := omegaPotentialCylinderCode q n axis root (fun _ => a)
  have hc : OmegaFiniteCylinderEquiv D C := by
    refine ⟨TreeN.zero,n,?_,?_⟩
    · change n = n+TreeN.zero
      exact (TreeN.add_zero n).symm
    · intro w hw
      change Word.depth w = n at hw
      change omegaCylinderLevelExtend q n (omegaCylinderLevelRestrict q n (fun _ => a)) w = omegaFiniteCylinderAt C n w
      rw [omegaCylinderLevelExtend_restrict_at q n _ w hw,omegaHaarConstantCode_at q n a w hw]
  have h := omegaCylinderCodePot_congr hq D C hc
  have he : FinPot.Eqv ((omegaCylinderCodePot hq D).sub (omegaCylinderCodePot hq C))
    ((omegaCylinderCodePot hq C).sub (omegaCylinderCodePot hq C)) := fun w =>
      congrArg (fun t : QStar => t + -(omegaCylinderCodePot hq C).fn w) (h w)
  change Q.sq ((omegaCylinderCodePot hq D).sub (omegaCylinderCodePot hq C)) ≤ eps k * eps k
  rw [Q.sq_congr he,Q.sq_sub_self]
  exact mul_self_nonneg _

def omegaHaarBoundaryFamilySum {α : Type} {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (w : α → Word (Child q)) (A : α → TreeN → QStar) : List α → OmegaHaarCompletion q hq
  | [] => omegaFiniteCylinderEmbed q hq (Quot.mk _ (omegaHaarConstantCode q 𝟘))
  | a::L => Comp.add (omegaFiniteCylinderEmbed q hq (Quot.mk _ (omegaHaarBlockCode (w a) (A a)))) (omegaHaarBoundaryFamilySum hq w A L)

theorem omegaHaarFamily_trace_sum {α : Type} (b : TreeN) (root : OmegaNode TreeN.zero)
    (w : α → Word (Child (TreeN.succ (TreeN.succ b)))) (A : α → TreeN → QStar)
    (z : TreeZ) (label : TreeN) (hl : label ≠ TreeN.zero) (L : List α)
    (hn : NodupL (mapL w L))
    (hbal : ∀ a, InL a L → FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A a c.idx) = 𝟘)
    (hp : (𝟘 : QStar) < natCast (TreeN.succ (TreeN.succ b)) + -𝟙) :
    ∀ M, ∀ hM : omegaEnergyBound TreeN.zero (fun x => sumL L (fun a => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root (w a)) (A a) x)) M,
    omegaPotentialCylinderTrace b TreeN.zero root (fun x => sumL L (fun a => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root (w a)) (A a) x)) M hM (omegaEnergyBound_nonneg _ _ _ hM) hp =
      omegaHaarBoundaryFamilySum (natCast_pos (TreeN.zero_lt_succ _)) w A L := by
  induction L with
  | nil =>
    intro M hM
    exact omegaPotentialCylinderTrace_constant b TreeN.zero root 𝟘 M hM (omegaEnergyBound_nonneg _ _ _ hM) hp
  | cons a L ih =>
    intro M hM
    let U := omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root (w a)) (A a)
    let V := fun x => sumL L (fun d => omegaShiftedHaarMode (TreeN.succ b) (omegaSelectedWordNode TreeN.zero root (w d)) (A d) x)
    have hb : ∀ d, InL d L → FinSum.sumC (TreeN.succ (TreeN.succ b)) (fun c => A d c.idx) = 𝟘 := fun d hd => hbal d (Or.inr hd)
    let E := omegaBalancedAmplitudeNorm (TreeN.succ b) (A a) * (𝟙 + -inv (omegaNoteArity (TreeN.succ b)))
    let F := sumL L (fun d => omegaBalancedAmplitudeNorm (TreeN.succ b) (A d) * (𝟙 + -inv (omegaNoteArity (TreeN.succ b))))
    have hU : omegaEnergyBound TreeN.zero U E := (omegaShiftedHaarMode_exact_rational_energy b _ (A a) z label hl).1
    have hV : omegaEnergyBound TreeN.zero V F := (omegaHaarFamily_distinct_energy_exact b root w A z label hl L hn.2 hb).1
    change omegaPotentialCylinderTrace b TreeN.zero root (fun x => U x + V x) M hM (omegaEnergyBound_nonneg _ _ _ hM) hp = _
    rw [omegaPotentialCylinderTrace_add b TreeN.zero root U V E F M hU hV hM hp]
    rw [omegaShiftedHaarMode_trace_block b root (w a) (A a) E hU (omegaEnergyBound_nonneg _ _ _ hU) hp]
    rw [ih hn.2 hb F hV] <;> rfl

end Rootless
end LocalStar
