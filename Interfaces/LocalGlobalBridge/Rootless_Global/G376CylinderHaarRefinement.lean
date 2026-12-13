import Rootless_Global.G370SectorCylinderCauchy

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaCylinderPair (q n : TreeN) (f g : Word (Child q) → QStar) : QStar :=
  omegaSectorCylinderWeight q n * omegaWordLevelSum q n (fun w => f w * g w)

def omegaCylinderLiftOne {q : TreeN} (f : Word (Child q) → QStar) : Word (Child q) → QStar :=
  fun w => f (omegaCylinderOldWord TreeN.one w)

def omegaCylinderMean (q : TreeN) (f : Word (Child q) → QStar) (w : Word (Child q)) : QStar :=
  inv (natCast q) * FinSum.sumC q (fun c => f (c :: w))

def omegaCylinderDetail (q : TreeN) (f : Word (Child q) → QStar) : Word (Child q) → QStar :=
  fun w => f w + -omegaCylinderLiftOne (omegaCylinderMean q f) w

theorem omegaCylinderPair_comm (q n : TreeN) (f g : Word (Child q) → QStar) :
    omegaCylinderPair q n f g = omegaCylinderPair q n g f := by
  unfold omegaCylinderPair
  rw [omegaWordLevelSum_congr q n _ _ (fun w => mul_comm (f w) (g w))]

theorem omegaCylinderPair_add_left (q n : TreeN) (f g h : Word (Child q) → QStar) :
    omegaCylinderPair q n (fun w => f w + g w) h = omegaCylinderPair q n f h + omegaCylinderPair q n g h := by
  unfold omegaCylinderPair
  rw [omegaWordLevelSum_congr q n _ (fun w => f w * h w + g w * h w) (fun w => right_distrib _ _ _),
    omegaCylinderLevelSum_add, left_distrib]

theorem omegaCylinderPair_add_right (q n : TreeN) (f g h : Word (Child q) → QStar) :
    omegaCylinderPair q n f (fun w => g w + h w) = omegaCylinderPair q n f g + omegaCylinderPair q n f h := by
  rw [omegaCylinderPair_comm q n f _, omegaCylinderPair_add_left,
    omegaCylinderPair_comm q n g f, omegaCylinderPair_comm q n h f]

theorem omegaCylinderPair_nonneg (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) : 𝟘 ≤ omegaCylinderPair q n f f := by
  unfold omegaCylinderPair
  apply mul_nonneg (omegaSectorCylinderWeight_nonneg q hq n)
  have h := omegaCylinderLevelSum_le q n (fun _ => (𝟘 : QStar)) (fun w => f w * f w)
    (fun w => mul_self_nonneg (f w))
  rw [omegaWordLevelSum_const, mul_zero] at h
  exact h

theorem omegaCylinderPair_refinement_isometry (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    omegaCylinderPair q (TreeN.succ n) (omegaCylinderLiftOne f) (omegaCylinderLiftOne g) =
      omegaCylinderPair q n f g := by
  unfold omegaCylinderPair
  rw [omegaWordLevelSum_succ_front]
  have h : omegaWordLevelSum q n (fun w => FinSum.sumC q (fun c =>
      omegaCylinderLiftOne f (c :: w) * omegaCylinderLiftOne g (c :: w))) =
      omegaWordLevelSum q n (fun w => natCast q * (f w * g w)) := by
    apply omegaWordLevelSum_congr
    intro w
    change FinSum.sumC q (fun _ => f w * g w) = _
    exact LocalStar.sumC_const q _
  rw [h, omegaWordLevelSum_mul_left, ← mul_assoc, omegaSectorCylinderWeight_step_right q hq n]

theorem omegaCylinderMean_total (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) (w : Word (Child q)) :
    natCast q * omegaCylinderMean q f w = FinSum.sumC q (fun c => f (c :: w)) := by
  unfold omegaCylinderMean
  rw [← mul_assoc, mul_inv_self (ne_zero_of_pos hq), one_mul]

theorem omegaCylinderDetail_balanced (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) (w : Word (Child q)) :
    FinSum.sumC q (fun c => omegaCylinderDetail q f (c :: w)) = 𝟘 := by
  change FinSum.sumC q (fun c => f (c :: w) + -omegaCylinderMean q f w) = 𝟘
  rw [LocalStar.sumC_sub, LocalStar.sumC_const, omegaCylinderMean_total q hq, add_neg_cancel]

theorem omegaCylinderDetail_orthogonal (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    omegaCylinderPair q (TreeN.succ n) (omegaCylinderLiftOne g) (omegaCylinderDetail q f) = 𝟘 := by
  unfold omegaCylinderPair
  rw [omegaWordLevelSum_succ_front]
  have h : omegaWordLevelSum q n (fun w => FinSum.sumC q (fun c =>
      omegaCylinderLiftOne g (c :: w) * omegaCylinderDetail q f (c :: w))) =
      omegaWordLevelSum q n (fun _ => (𝟘 : QStar)) := by
    apply omegaWordLevelSum_congr
    intro w
    change FinSum.sumC q (fun c => g w * omegaCylinderDetail q f (c :: w)) = 𝟘
    rw [FinSum.sumC_mul_left, omegaCylinderDetail_balanced q hq f w, mul_zero]
  rw [h, omegaWordLevelSum_const, mul_zero, mul_zero]

theorem omegaCylinderHaar_reconstruct (q : TreeN) (f : Word (Child q) → QStar) :
    f = fun w => omegaCylinderLiftOne (omegaCylinderMean q f) w + omegaCylinderDetail q f w := by
  funext w
  unfold omegaCylinderDetail
  rw [add_comm (omegaCylinderLiftOne (omegaCylinderMean q f) w), LocalStar.sub_add_cancel']

theorem omegaCylinderHaar_norm_split (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) :
    omegaCylinderPair q (TreeN.succ n) f f =
      omegaCylinderPair q n (omegaCylinderMean q f) (omegaCylinderMean q f) +
      omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f) (omegaCylinderDetail q f) := by
  let a := omegaCylinderLiftOne (omegaCylinderMean q f)
  let d := omegaCylinderDetail q f
  have h₁ : omegaCylinderPair q (TreeN.succ n) a d = 𝟘 := omegaCylinderDetail_orthogonal q n hq f _
  have h₂ : omegaCylinderPair q (TreeN.succ n) d a = 𝟘 := by
    rw [omegaCylinderPair_comm]
    exact h₁
  calc
    omegaCylinderPair q (TreeN.succ n) f f = omegaCylinderPair q (TreeN.succ n) (fun w => a w + d w) (fun w => a w + d w) :=
      congrArg (fun z => omegaCylinderPair q (TreeN.succ n) z z) (omegaCylinderHaar_reconstruct q f)
    _ = omegaCylinderPair q n (omegaCylinderMean q f) (omegaCylinderMean q f) + omegaCylinderPair q (TreeN.succ n) d d := by
      rw [omegaCylinderPair_add_left, omegaCylinderPair_add_right q (TreeN.succ n) a a d,
        omegaCylinderPair_add_right q (TreeN.succ n) d a d, h₁, h₂, add_zero, zero_add]
      change omegaCylinderPair q (TreeN.succ n) (omegaCylinderLiftOne (omegaCylinderMean q f))
        (omegaCylinderLiftOne (omegaCylinderMean q f)) + _ = _
      rw [omegaCylinderPair_refinement_isometry q n hq]

end Rootless
end LocalStar
