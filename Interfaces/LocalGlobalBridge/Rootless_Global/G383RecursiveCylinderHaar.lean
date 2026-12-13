import Rootless_Global.G376CylinderHaarRefinement

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaCylinderMean_liftOne (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) : omegaCylinderMean q (omegaCylinderLiftOne f) = f := by
  funext w
  change inv (natCast q) * FinSum.sumC q (fun _ => f w) = f w
  rw [LocalStar.sumC_const, ← mul_assoc, LocalStar.inv_mul_self (ne_zero_of_pos hq), one_mul]

theorem omegaCylinderDetail_liftOne_zero (q : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) : omegaCylinderDetail q (omegaCylinderLiftOne f) = fun _ => 𝟘 := by
  unfold omegaCylinderDetail
  rw [omegaCylinderMean_liftOne q hq f]
  funext w
  exact add_neg_cancel _

def omegaCylinderLiftMany {q : TreeN} : TreeN → (Word (Child q) → QStar) → (Word (Child q) → QStar)
  | [], f => f
  | _ :: k, f => omegaCylinderLiftOne (omegaCylinderLiftMany k f)

theorem omegaCylinderPair_liftMany (q n k : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    omegaCylinderPair q (k+n) (omegaCylinderLiftMany k f) (omegaCylinderLiftMany k g) =
      omegaCylinderPair q n f g := by
  induction k with
  | nil => rfl
  | cons c k ih =>
    cases c
    change omegaCylinderPair q (TreeN.succ (k+n)) (omegaCylinderLiftOne (omegaCylinderLiftMany k f))
      (omegaCylinderLiftOne (omegaCylinderLiftMany k g)) = _
    rw [omegaCylinderPair_refinement_isometry q (k+n) hq, ih]

theorem omegaCylinderPair_haar_split (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    omegaCylinderPair q (TreeN.succ n) f g =
      omegaCylinderPair q n (omegaCylinderMean q f) (omegaCylinderMean q g) +
        omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f) (omegaCylinderDetail q g) := by
  let a := omegaCylinderLiftOne (omegaCylinderMean q f)
  let b := omegaCylinderLiftOne (omegaCylinderMean q g)
  let d := omegaCylinderDetail q f
  let e := omegaCylinderDetail q g
  have h₁ : omegaCylinderPair q (TreeN.succ n) a e = 𝟘 := omegaCylinderDetail_orthogonal q n hq g _
  have h₂ : omegaCylinderPair q (TreeN.succ n) d b = 𝟘 := by
    rw [omegaCylinderPair_comm]
    exact omegaCylinderDetail_orthogonal q n hq f _
  calc
    omegaCylinderPair q (TreeN.succ n) f g = omegaCylinderPair q (TreeN.succ n) (fun w => a w + d w) g :=
      congrArg (fun z => omegaCylinderPair q (TreeN.succ n) z g) (omegaCylinderHaar_reconstruct q f)
    _ = omegaCylinderPair q (TreeN.succ n) (fun w => a w + d w) (fun w => b w + e w) :=
      congrArg (omegaCylinderPair q (TreeN.succ n) (fun w => a w + d w)) (omegaCylinderHaar_reconstruct q g)
    _ = _ := by
      rw [omegaCylinderPair_add_left, omegaCylinderPair_add_right q (TreeN.succ n) a b e,
        omegaCylinderPair_add_right q (TreeN.succ n) d b e, h₁, h₂, add_zero, zero_add]
      change omegaCylinderPair q (TreeN.succ n) (omegaCylinderLiftOne (omegaCylinderMean q f))
        (omegaCylinderLiftOne (omegaCylinderMean q g)) + _ = _
      rw [omegaCylinderPair_refinement_isometry q n hq]

def omegaCylinderTowerMean (q : TreeN) : TreeN → (Word (Child q) → QStar) → (Word (Child q) → QStar)
  | [], f => f
  | _ :: n, f => omegaCylinderTowerMean q n (omegaCylinderMean q f)

def omegaCylinderTowerDetailPair (q : TreeN) : TreeN → (Word (Child q) → QStar) → (Word (Child q) → QStar) → QStar
  | [], _, _ => 𝟘
  | _ :: n, f, g => omegaCylinderTowerDetailPair q n (omegaCylinderMean q f) (omegaCylinderMean q g) +
      omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f) (omegaCylinderDetail q g)

theorem omegaCylinderTowerPair_decompose (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    omegaCylinderPair q n f g =
      omegaCylinderPair q TreeN.zero (omegaCylinderTowerMean q n f) (omegaCylinderTowerMean q n g) +
        omegaCylinderTowerDetailPair q n f g := by
  induction n generalizing f g with
  | nil =>
    change omegaCylinderPair q TreeN.zero f g = omegaCylinderPair q TreeN.zero f g + 𝟘
    rw [add_zero]
  | cons c n ih =>
    cases c
    change omegaCylinderPair q (TreeN.succ n) f g =
      omegaCylinderPair q TreeN.zero (omegaCylinderTowerMean q n (omegaCylinderMean q f))
        (omegaCylinderTowerMean q n (omegaCylinderMean q g)) +
      (omegaCylinderTowerDetailPair q n (omegaCylinderMean q f) (omegaCylinderMean q g) +
        omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f) (omegaCylinderDetail q g))
    rw [omegaCylinderPair_haar_split q n hq, ih, add_assoc]

theorem omegaCylinderTowerDetailPair_nonneg (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) : 𝟘 ≤ omegaCylinderTowerDetailPair q n f f := by
  induction n generalizing f with
  | nil => exact le_refl _
  | cons c n ih =>
    cases c
    change (𝟘 : QStar) ≤ omegaCylinderTowerDetailPair q n (omegaCylinderMean q f) (omegaCylinderMean q f) +
      omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q f) (omegaCylinderDetail q f)
    have h := add_le_add (ih (omegaCylinderMean q f)) (omegaCylinderPair_nonneg q (TreeN.succ n) hq (omegaCylinderDetail q f))
    rw [add_zero] at h
    exact h

theorem omegaCylinderTowerMean_refine (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f : Word (Child q) → QStar) :
    omegaCylinderTowerMean q (TreeN.succ n) (omegaCylinderLiftOne f) = omegaCylinderTowerMean q n f := by
  change omegaCylinderTowerMean q n (omegaCylinderMean q (omegaCylinderLiftOne f)) = _
  rw [omegaCylinderMean_liftOne q hq]

theorem omegaCylinderTowerDetailPair_refine (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (f g : Word (Child q) → QStar) :
    omegaCylinderTowerDetailPair q (TreeN.succ n) (omegaCylinderLiftOne f) (omegaCylinderLiftOne g) =
      omegaCylinderTowerDetailPair q n f g := by
  change omegaCylinderTowerDetailPair q n (omegaCylinderMean q (omegaCylinderLiftOne f))
      (omegaCylinderMean q (omegaCylinderLiftOne g)) +
      omegaCylinderPair q (TreeN.succ n) (omegaCylinderDetail q (omegaCylinderLiftOne f))
        (omegaCylinderDetail q (omegaCylinderLiftOne g)) = _
  rw [omegaCylinderMean_liftOne q hq f, omegaCylinderMean_liftOne q hq g,
    omegaCylinderDetail_liftOne_zero q hq f, omegaCylinderDetail_liftOne_zero q hq g]
  have hz : omegaCylinderPair q (TreeN.succ n) (fun _ => 𝟘) (fun _ => 𝟘) = 𝟘 := by
    unfold omegaCylinderPair
    simp only [omegaWordLevelSum_const, mul_zero]
  rw [hz, add_zero]

end Rootless
end LocalStar
