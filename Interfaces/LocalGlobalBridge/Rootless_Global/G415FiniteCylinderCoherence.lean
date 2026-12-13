import Rootless_Global.G403HaarRefinement
import Rootless_Global.G405HaarZeroExtension

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaLevelHaarPair_definite_zero (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (C : OmegaLevelHaarCode q n) (h : omegaLevelHaarPair C C = 𝟘) :
    C = omegaLevelHaarAnalyze q hq n (fun _ => 𝟘) := by
  have he := omegaCylinderLevelPair_definite q n hq (omegaLevelHaarSynth C)
    ((omegaLevelHaarPair_synth q hq n C C).trans h)
  rw [← he, omegaLevelHaarAnalyze_synth]

theorem omegaCylinderLiftMany_add {q : TreeN} (k l : TreeN) (f : Word (Child q) → QStar) :
    omegaCylinderLiftMany (k+l) f = omegaCylinderLiftMany k (omegaCylinderLiftMany l f) := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change omegaCylinderLiftOne (omegaCylinderLiftMany (k+l) f) =
      omegaCylinderLiftOne (omegaCylinderLiftMany k (omegaCylinderLiftMany l f))
    rw [ih]

theorem omegaCylinderLiftMany_level_congr (q n k : TreeN) (f g : Word (Child q) → QStar)
    (h : ∀ w, Word.depth w = n → f w = g w) :
    ∀ w, Word.depth w = k+n → omegaCylinderLiftMany k f w = omegaCylinderLiftMany k g w := by
  induction k with
  | nil => exact h
  | cons c k ih =>
    cases c
    intro w hw
    cases w with
    | nil => cases hw
    | cons d w =>
      change omegaCylinderLiftMany k f w = omegaCylinderLiftMany k g w
      apply ih w
      exact congrArg (fun x : TreeN => match x with | [] => [] | _ :: t => t) hw

structure OmegaFiniteCylinderCode (q : TreeN) where
  depth : TreeN
  data : OmegaCylinderLevelData q depth

def omegaFiniteCylinderAt {q : TreeN} (C : OmegaFiniteCylinderCode q) (k : TreeN) : Word (Child q) → QStar :=
  omegaCylinderLiftMany k (omegaCylinderLevelExtend q C.depth C.data)

def OmegaFiniteCylinderEqAt {q : TreeN} (C D : OmegaFiniteCylinderCode q) (k l : TreeN) : Prop :=
  k+C.depth = l+D.depth ∧ ∀ w, Word.depth w = k+C.depth → omegaFiniteCylinderAt C k w = omegaFiniteCylinderAt D l w

def OmegaFiniteCylinderEquiv {q : TreeN} (C D : OmegaFiniteCylinderCode q) : Prop :=
  ∃ k l, OmegaFiniteCylinderEqAt C D k l

theorem omegaFiniteCylinderEqAt_refine {q : TreeN} (C D : OmegaFiniteCylinderCode q) (k l t : TreeN)
    (h : OmegaFiniteCylinderEqAt C D k l) : OmegaFiniteCylinderEqAt C D (t+k) (t+l) := by
  constructor
  · rw [TreeN.add_assoc, TreeN.add_assoc, h.1]
  · intro w hw
    unfold omegaFiniteCylinderAt
    rw [omegaCylinderLiftMany_add, omegaCylinderLiftMany_add]
    apply omegaCylinderLiftMany_level_congr q (k+C.depth) t _ _ h.2 w
    rw [← TreeN.add_assoc]
    exact hw

theorem omegaFiniteCylinderEquiv_refl {q : TreeN} (C : OmegaFiniteCylinderCode q) : OmegaFiniteCylinderEquiv C C :=
  ⟨TreeN.zero, TreeN.zero, rfl, fun _ _ => rfl⟩

theorem omegaFiniteCylinderEquiv_symm {q : TreeN} (C D : OmegaFiniteCylinderCode q)
    (h : OmegaFiniteCylinderEquiv C D) : OmegaFiniteCylinderEquiv D C := by
  obtain ⟨k,l,he,hw⟩ := h
  exact ⟨l,k,he.symm,fun w hd => (hw w (hd.trans he.symm)).symm⟩

theorem omegaFiniteCylinderEquiv_trans {q : TreeN} (C D E : OmegaFiniteCylinderCode q)
    (hCD : OmegaFiniteCylinderEquiv C D) (hDE : OmegaFiniteCylinderEquiv D E) : OmegaFiniteCylinderEquiv C E := by
  obtain ⟨k,l,h⟩ := hCD
  obtain ⟨m,n,g⟩ := hDE
  have h1 := omegaFiniteCylinderEqAt_refine C D k l m h
  have h2 := omegaFiniteCylinderEqAt_refine D E m n l g
  have hmid : m+l = l+m := TreeN.add_comm m l
  have h1a : (m+k)+C.depth = (l+m)+D.depth := h1.1.trans (congrArg (fun t => t+D.depth) hmid)
  refine ⟨m+k,l+n,h1a.trans h2.1,?_⟩
  intro w hw
  have h1b := h1.2 w hw
  rw [hmid] at h1b
  exact h1b.trans (h2.2 w (hw.trans h1a))

theorem omegaLevelHaarLift_eq_refine (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (C : OmegaLevelHaarCode q n) :
    omegaLevelHaarLift q n hq C = omegaLevelHaarRefine C := by
  unfold omegaLevelHaarLift
  rw [omegaLevelHaarAnalyze_lift q n hq (omegaLevelHaarSynth C),
    omegaLevelHaarAnalyze_synth q hq n C]

end Rootless
end LocalStar
