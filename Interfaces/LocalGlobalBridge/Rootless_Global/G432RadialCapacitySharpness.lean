import Rootless_Global.G430RadialEnergyAccounting
import Rootless_Global.G426TrackedCylinderTrace

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaGeometricVariationProfile (b n : TreeN) : QStar :=
  omegaNoteDecay b (TreeN.succ n)

theorem omegaGeometricVariationProfile_zero (b : TreeN) :
    omegaGeometricVariationProfile b TreeN.zero = inv (omegaNoteArity b) := by
  unfold omegaGeometricVariationProfile
  rw [omegaNoteDecay_succ]
  change inv (omegaNoteArity b) * 𝟙 = _
  rw [mul_one]

theorem omegaGeometricVariationProfile_succ (b n : TreeN) :
    omegaGeometricVariationProfile b (TreeN.succ n) =
      inv (omegaNoteArity b) * omegaGeometricVariationProfile b n := rfl

theorem omegaGeometricVariationProfile_count (b n : TreeN) :
    omegaWordLevelCount (TreeN.succ b) (TreeN.succ n) * omegaGeometricVariationProfile b n = 𝟙 := by
  unfold omegaGeometricVariationProfile
  rw [← omegaSectorCylinderWeight_decay b (TreeN.succ n)]
  unfold omegaSectorCylinderWeight
  exact LocalStar.mul_inv_self (ne_zero_of_pos (omegaCylinderLevelCount_pos _ _ (natCast_pos (TreeN.zero_lt_succ b))))

theorem omegaGeometricVariation_drop (b n : TreeN) :
    omegaGeometricVariationProfile b n + -omegaGeometricVariationProfile b (TreeN.succ n) =
      omegaGeometricVariationProfile b n * (𝟙 + -inv (omegaNoteArity b)) := by
  rw [omegaGeometricVariationProfile_succ b n, mul_sub (omegaGeometricVariationProfile b n) 𝟙 (inv (omegaNoteArity b)), mul_one,
    mul_comm (omegaGeometricVariationProfile b n) (inv (omegaNoteArity b))]

theorem omegaGeometricVariation_layer (b n : TreeN) :
    omegaRadialLayerCost b n (omegaGeometricVariationProfile b) =
      (𝟙 + -inv (omegaNoteArity b)) *
        (omegaGeometricVariationProfile b n + -omegaGeometricVariationProfile b (TreeN.succ n)) := by
  let d := omegaGeometricVariationProfile b n
  let t := 𝟙 + -inv (omegaNoteArity b)
  let C := omegaWordLevelCount (TreeN.succ b) (TreeN.succ n)
  unfold omegaRadialLayerCost
  rw [omegaGeometricVariation_drop b n]
  change C * ((d*t)*(d*t)) = t*(d*t)
  rw [← mul_assoc C (d*t) (d*t), ← mul_assoc C d t]
  change (C*d)*t*(d*t) = t*(d*t)
  rw [show C*d = 𝟙 from omegaGeometricVariationProfile_count b n, one_mul]

theorem omegaGeometricVariation_cut (b n : TreeN) :
    omegaRadialCutCost b (omegaGeometricVariationProfile b) n =
      (𝟙 + -inv (omegaNoteArity b)) *
        (inv (omegaNoteArity b) + -omegaGeometricVariationProfile b n) := by
  induction n with
  | nil =>
    change 𝟘 = (𝟙 + -inv (omegaNoteArity b)) * (inv (omegaNoteArity b) + -omegaGeometricVariationProfile b TreeN.zero)
    rw [omegaGeometricVariationProfile_zero,add_neg_cancel,mul_zero]
  | cons c n ih =>
    cases c
    change omegaRadialLayerCost b n (omegaGeometricVariationProfile b) +
      omegaRadialCutCost b (omegaGeometricVariationProfile b) n = _
    rw [omegaGeometricVariation_layer b n,ih,← left_distrib]
    rw [add_comm (omegaGeometricVariationProfile b n + -omegaGeometricVariationProfile b (TreeN.succ n))
      (inv (omegaNoteArity b) + -omegaGeometricVariationProfile b n),sub_add_sub]
    rfl

theorem omegaRadialCutCost_congr_below (b n : TreeN) (p r : TreeN → QStar)
    (h : ∀ j, TreeN.PathLE j n → p j = r j) :
    omegaRadialCutCost b p n = omegaRadialCutCost b r n := by
  induction n with
  | nil => rfl
  | cons c n ih =>
    cases c
    change omegaRadialLayerCost b n p + omegaRadialCutCost b p n =
      omegaRadialLayerCost b n r + omegaRadialCutCost b r n
    have hcut := ih (fun j hj => h j (TreeN.le_trans hj (TreeN.le_of_lt (TreeN.lt_succ_self n))))
    have hhere := h n (TreeN.le_of_lt (TreeN.lt_succ_self n))
    have hnext := h (TreeN.succ n) (TreeN.le_refl _)
    unfold omegaRadialLayerCost
    rw [hcut,hhere,hnext]

theorem omegaGeometricVariation_truncated_cut (b H : TreeN) :
    omegaRadialCutCost b (omegaRadialTruncatedProfile H (omegaGeometricVariationProfile b)) (TreeN.succ H) =
      omegaGeometricVariationProfile b H + omegaRadialCutCost b (omegaGeometricVariationProfile b) H := by
  let p := omegaGeometricVariationProfile b
  let r := omegaRadialTruncatedProfile H p
  have h : ∀ j, TreeN.PathLE j H → r j = p j := by
    intro j hj
    unfold r omegaRadialTruncatedProfile
    rw [ite_eq_left hj]
  have hnext : r (TreeN.succ H) = 𝟘 := by
    unfold r omegaRadialTruncatedProfile
    exact ite_eq_right (fun hh => TreeN.not_lt_of_le hh (TreeN.lt_succ_self H))
  have hc := omegaRadialCutCost_congr_below b H r p h
  change omegaWordLevelCount (TreeN.succ b) (TreeN.succ H) *
    ((r H + -r (TreeN.succ H))*(r H + -r (TreeN.succ H))) + omegaRadialCutCost b r H =
    p H + omegaRadialCutCost b p H
  rw [h H (TreeN.le_refl H),hnext,neg_zero,add_zero,hc,← mul_assoc]
  rw [show omegaWordLevelCount (TreeN.succ b) (TreeN.succ H) * p H = 𝟙 from omegaGeometricVariationProfile_count b H,one_mul]

theorem omegaGeometricVariation_energy_algebra (r d : QStar) :
    (𝟙 + -r)*(𝟙 + -r) + (d + (𝟙 + -r)*(r + -d)) =
      (𝟙 + -r) + r*d := by
  let t := 𝟙 + -r
  change t*t + (d + t*(r + -d)) = t + r*d
  have ht : t+r = 𝟙 := by
    unfold t
    rw [add_assoc,neg_add_cancel,add_zero]
  have hd : d + -(t*d) = r*d := by
    calc
      d + -(t*d) = (𝟙 + -t)*d := by rw [sub_mul (𝟙 : QStar) t d,one_mul]
      _ = r*d := by
        unfold t
        rw [CRing.neg_sub' r 𝟙,add_left_comm 𝟙 r (-𝟙),add_neg_cancel,add_zero]
  calc
    t*t + (d + t*(r + -d)) = (t*t + t*r) + (d + -(t*d)) := by
      rw [mul_sub t r d,add_left_comm d (t*r) (-(t*d)),← add_assoc (t*t) (t*r) (d + -(t*d))]
    _ = t + r*d := by rw [← left_distrib t t r,ht,mul_one,hd]

theorem omegaGeometricVariation_energy_exact (root : OmegaNode TreeN.zero) (b H : TreeN) :
    OmegaExactPrimitiveEnergy TreeN.zero
      (fun x => omegaRootConeIndicator root x + -omegaRadialVariation root b H (omegaGeometricVariationProfile b) x)
      ((𝟙 + -inv (omegaNoteArity b)) + omegaNoteDecay b (TreeN.succ (TreeN.succ H))) := by
  have h := omegaRadialConeError_energy_exact root b H (omegaGeometricVariationProfile b)
  rw [omegaGeometricVariationProfile_zero,omegaGeometricVariation_truncated_cut,omegaGeometricVariation_cut,
    omegaGeometricVariation_energy_algebra] at h
  exact h

theorem omegaCanonicalConeCapacity_least (root : OmegaNode TreeN.zero) (b : TreeN) :
    let q := omegaNoteArity (TreeN.succ b)
    let S := fun E : QStar => ∃ V : OmegaNode TreeN.zero → QStar,
      OmegaFiniteSelectedVariation root (omegaSelectedChildIndices (TreeN.succ b)) V ∧
      OmegaExactPrimitiveEnergy TreeN.zero (fun x => omegaRootConeIndicator root x + -V x) E
    (∀ E, S E → 𝟙 + -inv q ≤ E) ∧
      ∀ L : QStar, (∀ E, S E → L ≤ E) → L ≤ 𝟙 + -inv q := by
  let q := omegaNoteArity (TreeN.succ b)
  have hq : q ≠ 𝟘 := omegaNoteArity_ne_zero (TreeN.succ b)
  have he : (q + -𝟙)*inv q = 𝟙 + -inv q := by
    rw [sub_mul q 𝟙 (inv q),LocalStar.mul_inv_self hq,one_mul]
  constructor
  · intro E hE
    obtain ⟨V,hV,hVenergy⟩ := hE
    rw [← he]
    exact omegaFiniteVariation_cone_distance_lower root (TreeN.succ b) V hV E hVenergy.1
  · intro L hL
    apply TOField.le_of_forall_le_add_eps
    intro k
    have h := hL _ ⟨omegaRadialVariation root (TreeN.succ b) k (omegaGeometricVariationProfile (TreeN.succ b)),
      omegaRadialVariation_valid root (TreeN.succ b) k _,omegaGeometricVariation_energy_exact root (TreeN.succ b) k⟩
    refine le_trans h (add_le_add_left _ (le_trans (omegaNoteBranching_decay_le_eps b _) ?_))
    exact eps_le_eps (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self k)) (TreeN.le_of_lt (TreeN.lt_succ_self (TreeN.succ k))))

end Rootless
end LocalStar
