import Rootless_Global.G600HaarCylinderEnergyRecursion

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy

def r165WordSpike {q : TreeN} (a : Word (Child q)) (s : QStar) (w : Word (Child q)) : QStar :=
  if w = a then s else 𝟘

theorem r165WordSpike_at {q : TreeN} (a w : Word (Child q)) (s : QStar) (h : w = a) :
    r165WordSpike a s w = s := by
  unfold r165WordSpike
  rw [ite_eq_left h]

theorem r165WordSpike_off {q : TreeN} (a w : Word (Child q)) (s : QStar) (h : w ≠ a) :
    r165WordSpike a s w = 𝟘 := by
  unfold r165WordSpike
  rw [ite_eq_right h]

theorem r165WordSpike_children {q : TreeN} (c : Child q) (a w : Word (Child q)) (s : QStar) :
    FinSum.sumC q (fun d => r165WordSpike (c :: a) s (d :: w)) = r165WordSpike a s w := by
  by_cases h : w = a
  · subst w
    have he : (fun d => r165WordSpike (c :: a) s (d :: a)) = FinSum.delta c s := by
      funext d
      by_cases hd : d = c
      · subst d
        exact (r165WordSpike_at _ _ _ rfl).trans (FinSum.delta_self c s).symm
      · exact (r165WordSpike_off _ _ _ (fun hz => hd (List.cons.inj hz).1)).trans
          (FinSum.delta_ne s hd).symm
    rw [he,FinSum.sumC_delta,r165WordSpike_at a a s rfl]
  · have he : (fun d : Child q => r165WordSpike (c :: a) s (d :: w)) = fun _ => 𝟘 := by
      funext d
      exact r165WordSpike_off _ _ _ (fun hz => h (List.cons.inj hz).2)
    rw [he,FinSum.sumC_zero,r165WordSpike_off a w s h]

theorem r165WordSpike_sum (q n : TreeN) (a : Word (Child q)) (s : QStar) (ha : Word.depth a = n) :
    omegaWordLevelSum q n (r165WordSpike a s) = s := by
  induction n generalizing a with
  | nil =>
    cases a with
    | nil => exact r165WordSpike_at _ _ _ rfl
    | cons c a => exact False.elim (TreeN.succ_ne_zero _ ha)
  | cons t n ih =>
    cases t
    cases a with
    | nil => cases ha
    | cons c a =>
      change Word.depth (c :: a) = TreeN.succ n at ha
      have hn : Word.depth a = n := TreeN.succ_injective ha
      change omegaWordLevelSum q (TreeN.succ n) (r165WordSpike (c :: a) s) = s
      rw [omegaWordLevelSum_succ_front]
      exact (omegaWordLevelSum_congr q n _ _ (fun w => r165WordSpike_children c a w s)).trans (ih a hn)

def r165CylinderDensity (q n : TreeN) (a : Word (Child q)) : OmegaCylinderLevelData q n :=
  omegaCylinderLevelRestrict q n (r165WordSpike a (omegaWordLevelCount q n))

theorem r165CylinderDensity_mean (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (c : Child q) (a : Word (Child q)) :
    omegaCylinderLevelMean q n (r165CylinderDensity q (TreeN.succ n) (c :: a)) = r165CylinderDensity q n a := by
  unfold r165CylinderDensity
  rw [omegaCylinderLevelMean_restrict]
  funext w
  change inv (natCast q) * FinSum.sumC q (fun d => r165WordSpike (c :: a)
    (omegaWordLevelCount q (TreeN.succ n)) (d :: w.val)) = r165WordSpike a (omegaWordLevelCount q n) w.val
  rw [r165WordSpike_children]
  by_cases h : w.val = a
  · rw [r165WordSpike_at a w.val (omegaWordLevelCount q (TreeN.succ n)) h,
      r165WordSpike_at a w.val (omegaWordLevelCount q n) h]
    change inv (natCast q) * (natCast q * omegaWordLevelCount q n) = _
    rw [← mul_assoc,LocalStar.inv_mul_self (ne_zero_of_pos hq),one_mul]
  · rw [r165WordSpike_off a w.val (omegaWordLevelCount q (TreeN.succ n)) h,
      r165WordSpike_off a w.val (omegaWordLevelCount q n) h,mul_zero]

theorem r165CylinderDensity_pair (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (a b : Word (Child q)) (ha : Word.depth a = n) :
    omegaCylinderLevelPair q n (r165CylinderDensity q n a) (r165CylinderDensity q n b) =
      if a = b then omegaWordLevelCount q n else 𝟘 := by
  unfold r165CylinderDensity
  rw [omegaCylinderLevelPair_restrict]
  unfold omegaCylinderPair
  let s := omegaWordLevelCount q n
  by_cases h : a = b
  · subst b
    have hp : ∀ w, r165WordSpike a s w * r165WordSpike a s w = r165WordSpike a (s*s) w := by
      intro w
      by_cases he : w = a
      · rw [r165WordSpike_at a w s he,r165WordSpike_at a w (s*s) he]
      · rw [r165WordSpike_off a w s he,r165WordSpike_off a w (s*s) he,mul_zero]
    change omegaSectorCylinderWeight q n * omegaWordLevelSum q n (fun w => r165WordSpike a s w * r165WordSpike a s w) = _
    rw [omegaWordLevelSum_congr q n _ _ hp,r165WordSpike_sum q n a (s*s) ha]
    change inv s * (s*s) = if a = a then s else 𝟘
    rw [ite_eq_left (show a = a from rfl),← mul_assoc,LocalStar.inv_mul_self (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq)),one_mul]
  · have hp : ∀ w, r165WordSpike a s w * r165WordSpike b s w = 𝟘 := by
      intro w
      by_cases he : w = a
      · rw [r165WordSpike_off b w s (fun hz => h (he.symm.trans hz)),mul_zero]
      · rw [r165WordSpike_off a w s he,zero_mul]
    change omegaSectorCylinderWeight q n * omegaWordLevelSum q n (fun w => r165WordSpike a s w * r165WordSpike b s w) = _
    rw [omegaWordLevelSum_congr q n _ _ hp,omegaWordLevelSum_const,mul_zero,mul_zero,ite_eq_right h]

def r165DensityMatrix (q : TreeN) (hq : (𝟘 : QStar) < natCast q) (n : TreeN)
    (a b : Word (Child q)) : QStar :=
  r165CylinderEnergy q hq n (r165CylinderDensity q n a) (r165CylinderDensity q n b)

theorem r165DensityMatrix_step (q n : TreeN) (hq : (𝟘 : QStar) < natCast q)
    (c d : Child q) (a b : Word (Child q)) (ha : Word.depth a = n) :
    r165DensityMatrix q hq (TreeN.succ n) (c :: a) (d :: b) =
      r165DensityMatrix q hq n a b + omegaHaarEnergyRate q n *
        ((if c :: a = d :: b then omegaWordLevelCount q (TreeN.succ n) else 𝟘) +
          -(if a = b then omegaWordLevelCount q n else 𝟘)) := by
  let f := r165CylinderDensity q (TreeN.succ n) (c :: a)
  let g := r165CylinderDensity q (TreeN.succ n) (d :: b)
  have hs := omegaCylinderLevelHaar_pair_split q n hq f g
  have hd : omegaCylinderLevelPair q (TreeN.succ n) (omegaCylinderLevelDetail q n f) (omegaCylinderLevelDetail q n g) =
      omegaCylinderLevelPair q (TreeN.succ n) f g +
        -omegaCylinderLevelPair q n (omegaCylinderLevelMean q n f) (omegaCylinderLevelMean q n g) := by
    rw [hs,add_comm (omegaCylinderLevelPair q n (omegaCylinderLevelMean q n f) (omegaCylinderLevelMean q n g)) _,
      add_assoc,add_neg_cancel,add_zero]
  have hm : omegaCylinderLevelMean q n f = r165CylinderDensity q n a := r165CylinderDensity_mean q n hq c a
  have hn : omegaCylinderLevelMean q n g = r165CylinderDensity q n b := r165CylinderDensity_mean q n hq d b
  change r165CylinderEnergy q hq (TreeN.succ n) f g = _
  rw [r165CylinderEnergy_step q n hq f g,hd,hm,hn]
  change r165DensityMatrix q hq n a b + omegaHaarEnergyRate q n *
    (omegaCylinderLevelPair q (TreeN.succ n) (r165CylinderDensity q (TreeN.succ n) (c::a))
      (r165CylinderDensity q (TreeN.succ n) (d::b)) +
      -omegaCylinderLevelPair q n (r165CylinderDensity q n a) (r165CylinderDensity q n b)) = _
  rw [r165CylinderDensity_pair q (TreeN.succ n) hq (c::a) (d::b) (congrArg TreeN.succ ha),
    r165CylinderDensity_pair q n hq a b ha]

end Rootless
end LocalStar
