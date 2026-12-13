import Rootless_Global.G386CylinderHaarSynthesis
open CSR CRing TField TOField ListOps
namespace LocalStar
namespace Rootless

def OmegaCylinderLevel (q n : TreeN) := {w : Word (Child q) // Word.depth w = n}

def OmegaCylinderLevelData (q n : TreeN) := OmegaCylinderLevel q n → QStar

def omegaCylinderLevelExtend (q n : TreeN) (f : OmegaCylinderLevelData q n) : Word (Child q) → QStar :=
  fun w => if h : Word.depth w = n then f ⟨w,h⟩ else 𝟘

def omegaCylinderLevelRestrict (q n : TreeN) (f : Word (Child q) → QStar) : OmegaCylinderLevelData q n :=
  fun w => f w.val

theorem omegaCylinderLevel_restrict_extend (q n : TreeN) (f : OmegaCylinderLevelData q n) :
    omegaCylinderLevelRestrict q n (omegaCylinderLevelExtend q n f) = f := by
  funext w
  change (if h : Word.depth w.val = n then f ⟨w.val,h⟩ else 𝟘) = f w
  cases w with
  | mk w hw => rw [dite_eq_left hw]

def omegaCylinderLevelPair (q n : TreeN) (f g : OmegaCylinderLevelData q n) : QStar :=
  omegaCylinderPair q n (omegaCylinderLevelExtend q n f) (omegaCylinderLevelExtend q n g)

theorem omegaCylinderLevelExtend_add (q n : TreeN) (f g : OmegaCylinderLevelData q n) :
    omegaCylinderLevelExtend q n (fun w => f w + g w) =
      fun w => omegaCylinderLevelExtend q n f w + omegaCylinderLevelExtend q n g w := by
  funext w
  unfold omegaCylinderLevelExtend
  by_cases h : Word.depth w = n
  · rw [dite_eq_left h, dite_eq_left h, dite_eq_left h]
  · rw [dite_eq_right h, dite_eq_right h, dite_eq_right h, add_zero]

theorem omegaCylinderLevelPair_add_left (q n : TreeN)
    (f g h : OmegaCylinderLevelData q n) :
    omegaCylinderLevelPair q n (fun w => f w + g w) h =
      omegaCylinderLevelPair q n f h + omegaCylinderLevelPair q n g h := by
  unfold omegaCylinderLevelPair
  rw [omegaCylinderLevelExtend_add, omegaCylinderPair_add_left]

theorem omegaCylinderLevelPair_comm (q n : TreeN) (f g : OmegaCylinderLevelData q n) :
    omegaCylinderLevelPair q n f g = omegaCylinderLevelPair q n g f :=
  omegaCylinderPair_comm q n _ _

theorem omegaCylinderLevelPair_nonneg (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q n) : 𝟘 ≤ omegaCylinderLevelPair q n f f :=
  omegaCylinderPair_nonneg q n hq _

theorem omegaCylinderLevelPair_definite (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q n) (h : omegaCylinderLevelPair q n f f = 𝟘) :
    f = fun _ => 𝟘 := by
  unfold omegaCylinderLevelPair omegaCylinderPair at h
  have hw : omegaSectorCylinderWeight q n ≠ 𝟘 := ne_zero_of_pos (omegaSectorCylinderWeight_pos q hq n)
  have hs : omegaWordLevelSum q n
      (fun w => omegaCylinderLevelExtend q n f w * omegaCylinderLevelExtend q n f w) = 𝟘 := by
    have hh := congrArg (fun x : QStar => inv (omegaSectorCylinderWeight q n) * x) h
    rw [← mul_assoc, LocalStar.inv_mul_self hw, one_mul, mul_zero] at hh
    exact hh
  rw [← omegaSectorWords_sum] at hs
  funext w
  have hin : InL w.val (omegaSectorWords q n) := by
    have hm := omegaSectorWords_complete q w.val
    rw [w.property] at hm
    exact hm
  have he := sumL_eq_zero_nonneg (fun x _ => mul_self_nonneg (omegaCylinderLevelExtend q n f x)) hs w.val hin
  have hf := eq_zero_of_mul_self_eq_zero he
  unfold omegaCylinderLevelExtend at hf
  rw [dite_eq_left w.property] at hf
  exact hf

theorem omegaCylinderLevelExtend_restrict_at (q n : TreeN)
    (f : Word (Child q) → QStar) (w : Word (Child q)) (hw : Word.depth w = n) :
    omegaCylinderLevelExtend q n (omegaCylinderLevelRestrict q n f) w = f w := by
  unfold omegaCylinderLevelExtend omegaCylinderLevelRestrict
  rw [dite_eq_left hw]

theorem omegaCylinderPair_eq_of_level (q n : TreeN)
    (f g u v : Word (Child q) → QStar)
    (hf : ∀ w, Word.depth w = n → f w = u w)
    (hg : ∀ w, Word.depth w = n → g w = v w) :
    omegaCylinderPair q n f g = omegaCylinderPair q n u v := by
  unfold omegaCylinderPair
  congr 1
  rw [← omegaSectorWords_sum, ← omegaSectorWords_sum]
  apply sumL_congr
  intro w hw
  rw [hf w (omegaSectorWords_depth q n w hw), hg w (omegaSectorWords_depth q n w hw)]

def omegaCylinderLevelLift (q n : TreeN) (f : OmegaCylinderLevelData q n) :
    OmegaCylinderLevelData q (TreeN.succ n) :=
  omegaCylinderLevelRestrict q (TreeN.succ n) (omegaCylinderLiftOne (omegaCylinderLevelExtend q n f))

theorem omegaCylinderLevelLift_isometry (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : OmegaCylinderLevelData q n) :
    omegaCylinderLevelPair q (TreeN.succ n) (omegaCylinderLevelLift q n f) (omegaCylinderLevelLift q n g) =
      omegaCylinderLevelPair q n f g := by
  unfold omegaCylinderLevelPair omegaCylinderLevelLift
  rw [omegaCylinderPair_eq_of_level q (TreeN.succ n) _ _ _ _
    (omegaCylinderLevelExtend_restrict_at q (TreeN.succ n) _) 
    (omegaCylinderLevelExtend_restrict_at q (TreeN.succ n) _)]
  exact omegaCylinderPair_refinement_isometry q n hq _ _


def omegaCylinderLevelMean (q n : TreeN) (f : OmegaCylinderLevelData q (TreeN.succ n)) :
    OmegaCylinderLevelData q n :=
  omegaCylinderLevelRestrict q n (omegaCylinderMean q (omegaCylinderLevelExtend q (TreeN.succ n) f))

theorem omegaCylinderLevelMean_lift (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : OmegaCylinderLevelData q n) :
    omegaCylinderLevelMean q n (omegaCylinderLevelLift q n f) = f := by
  funext w
  change omegaCylinderMean q (omegaCylinderLevelExtend q (TreeN.succ n)
    (omegaCylinderLevelRestrict q (TreeN.succ n) (omegaCylinderLiftOne (omegaCylinderLevelExtend q n f)))) w.val = f w
  unfold omegaCylinderMean
  have hf : (fun c : Child q => omegaCylinderLevelExtend q (TreeN.succ n)
      (omegaCylinderLevelRestrict q (TreeN.succ n) (omegaCylinderLiftOne (omegaCylinderLevelExtend q n f))) (c :: w.val)) =
      (fun c : Child q => omegaCylinderLiftOne (omegaCylinderLevelExtend q n f) (c :: w.val)) := by
    funext c
    apply omegaCylinderLevelExtend_restrict_at
    change TreeN.succ (Word.depth w.val) = TreeN.succ n
    rw [w.property]
  rw [hf]
  change omegaCylinderMean q (omegaCylinderLiftOne (omegaCylinderLevelExtend q n f)) w.val = f w
  rw [omegaCylinderMean_liftOne q hq]
  exact congrFun (omegaCylinderLevel_restrict_extend q n f) w

end Rootless
end LocalStar
