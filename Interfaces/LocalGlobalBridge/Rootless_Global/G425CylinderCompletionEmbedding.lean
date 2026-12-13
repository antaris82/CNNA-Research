import Rootless_Global.G424HaarWordIsometry

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

theorem omegaCylinderLevelRestrict_liftOne (q n : TreeN) (f : Word (Child q) → QStar) :
    omegaCylinderLevelRestrict q (TreeN.succ n) (omegaCylinderLiftOne f) =
      omegaCylinderLevelLift q n (omegaCylinderLevelRestrict q n f) := by
  funext w
  obtain ⟨w,hw⟩ := w
  cases w with
  | nil => cases hw
  | cons c w =>
    change f w = omegaCylinderLevelExtend q n (omegaCylinderLevelRestrict q n f) w
    have hd : Word.depth w = n := congrArg (fun t : TreeN => match t with | [] => [] | _ :: s => s) hw
    exact (omegaCylinderLevelExtend_restrict_at q n f w hd).symm

def omegaCylinderCodePot {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (C : OmegaFiniteCylinderCode q) : FinPot q :=
  omegaHaarWordPot (omegaLevelHaarAnalyze q hq C.depth C.data)

theorem omegaCylinderCodePot_refinement {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (C : OmegaFiniteCylinderCode q) (k : TreeN) :
    FinPot.Eqv (omegaHaarWordPot (omegaLevelHaarAnalyze q hq (k+C.depth)
      (omegaCylinderLevelRestrict q (k+C.depth) (omegaFiniteCylinderAt C k)))) (omegaCylinderCodePot hq C) := by
  induction k with
  | nil =>
    change FinPot.Eqv (omegaHaarWordPot (omegaLevelHaarAnalyze q hq C.depth
      (omegaCylinderLevelRestrict q C.depth (omegaCylinderLevelExtend q C.depth C.data)))) (omegaCylinderCodePot hq C)
    rw [omegaCylinderLevel_restrict_extend] <;> exact FinPot.Eqv.refl _
  | cons c k ih =>
    cases c
    change FinPot.Eqv (omegaHaarWordPot (omegaLevelHaarAnalyze q hq (TreeN.succ (k+C.depth))
      (omegaCylinderLevelRestrict q (TreeN.succ (k+C.depth)) (omegaCylinderLiftOne (omegaFiniteCylinderAt C k))))) _
    rw [omegaCylinderLevelRestrict_liftOne, omegaLevelHaarAnalyze_lift q (k+C.depth) hq]
    exact FinPot.Eqv.trans (omegaHaarWordPot_refine _) ih

theorem omegaHaarWordPot_restrict_congr (q n m : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) (he : n = m) (h : ∀ w, Word.depth w = n → f w = g w) :
    FinPot.Eqv (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelRestrict q n f)))
      (omegaHaarWordPot (omegaLevelHaarAnalyze q hq m (omegaCylinderLevelRestrict q m g))) := by
  subst m
  have hg : omegaCylinderLevelRestrict q n f = omegaCylinderLevelRestrict q n g := by
    funext w
    exact h w.val w.property
  rw [hg] <;> exact FinPot.Eqv.refl _

theorem omegaCylinderCodePot_congr {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (C D : OmegaFiniteCylinderCode q) (h : OmegaFiniteCylinderEquiv C D) :
    FinPot.Eqv (omegaCylinderCodePot hq C) (omegaCylinderCodePot hq D) := by
  obtain ⟨k,l,he,hw⟩ := h
  exact FinPot.Eqv.trans (omegaCylinderCodePot_refinement hq C k).symm
    (FinPot.Eqv.trans (omegaHaarWordPot_restrict_congr q _ _ hq _ _ he hw) (omegaCylinderCodePot_refinement hq D l))

theorem omegaHaarWordPot_restrict_pair (q n m : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) (he : n = m) :
    omegaHaarWeightedPair (omegaHaarWordPot (omegaLevelHaarAnalyze q hq n (omegaCylinderLevelRestrict q n f)))
      (omegaHaarWordPot (omegaLevelHaarAnalyze q hq m (omegaCylinderLevelRestrict q m g))) = omegaCylinderPair q n f g := by
  subst m
  rw [omegaHaarWordPot_analyze_pair]
  unfold omegaCylinderLevelPair
  exact omegaCylinderPair_eq_of_level q n _ _ _ _ (omegaCylinderLevelExtend_restrict_at q n f) (omegaCylinderLevelExtend_restrict_at q n g)

theorem omegaCylinderCodePot_pair {q : TreeN} (hq : (𝟘 : QStar) < natCast q) (C D : OmegaFiniteCylinderCode q) :
    omegaHaarWeightedPair (omegaCylinderCodePot hq C) (omegaCylinderCodePot hq D) = omegaFiniteCylinderPair C D := by
  rw [← omegaHaarWeightedPair_congr (omegaCylinderCodePot_refinement hq C D.depth) (omegaCylinderCodePot_refinement hq D C.depth)]
  exact omegaHaarWordPot_restrict_pair q _ _ hq _ _ (TreeN.add_comm D.depth C.depth)

def OmegaHaarCompletion (q : TreeN) (hq : (𝟘 : QStar) < natCast q) := Comp (omegaHaarWeightedForm q hq)

def omegaFiniteCylinderEmbed (q : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    OmegaFiniteCylinderQuotient q → OmegaHaarCompletion q hq :=
  Quot.lift (fun C => Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq C))
    (fun C D h => (embed_faithful (omegaHaarWeightedForm_definite q hq) _ _).mpr (omegaCylinderCodePot_congr hq C D h))

theorem omegaFiniteCylinderEmbed_pair (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (C D : OmegaFiniteCylinderQuotient q) :
    cpair (omegaFiniteCylinderEmbed q hq C) (omegaFiniteCylinderEmbed q hq D) =
      TreeR.ofQ (omegaFiniteCylinderQuotientPair q hq C D) := by
  induction C using Quot.inductionOn with
  | _ C =>
    induction D using Quot.inductionOn with
    | _ D =>
      change cpair (Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq C))
        (Energy.embed (omegaHaarWeightedForm q hq) (omegaCylinderCodePot hq D)) = TreeR.ofQ (omegaFiniteCylinderPair C D)
      rw [cpair_embed]
      change TreeR.ofQ (omegaHaarWeightedPair (omegaCylinderCodePot hq C) (omegaCylinderCodePot hq D)) = _
      rw [omegaCylinderCodePot_pair]

theorem omegaFiniteCylinderEmbed_zero_reflect (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (C : OmegaFiniteCylinderQuotient q) (h : cnorm2 (omegaFiniteCylinderEmbed q hq C) = 𝟘) :
    C = omegaFiniteCylinderQuotientZero q := by
  change cpair (omegaFiniteCylinderEmbed q hq C) (omegaFiniteCylinderEmbed q hq C) = TreeR.ofQ (𝟘 : QStar) at h
  rw [omegaFiniteCylinderEmbed_pair] at h
  exact omegaFiniteCylinderQuotientPair_definite q hq C (TreeR.ofQ_injective h)

end Rootless
end LocalStar
