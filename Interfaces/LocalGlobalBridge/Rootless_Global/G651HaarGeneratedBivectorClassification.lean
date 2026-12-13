import Rootless_Global.G650HaarLieAngleClassification

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy PolyId Zorn

def r176Generated (L M B : r175Biv) : Prop :=
  ∀ S : r175Biv → Prop, r175Closed S → S L → S M → S B

theorem r176Generated_left (L M : r175Biv) : r176Generated L M L :=
  fun _ _ h _ => h

theorem r176Generated_right (L M : r175Biv) : r176Generated L M M :=
  fun _ _ _ h => h

theorem r176Generated_closed (L M : r175Biv) : r175Closed (r176Generated L M) := by
  constructor
  · intro B C hB hC S hS hL hM
    exact hS.plus B C (hB S hS hL hM) (hC S hS hL hM)
  · intro k B hB S hS hL hM
    exact hS.scale k B (hB S hS hL hM)
  · intro B hB S hS hL hM
    exact hS.minus B (hB S hS hL hM)
  · intro B C hB hC S hS hL hM
    exact hS.bracket B C (hB S hS hL hM) (hC S hS hL hM)

theorem r176Second_conformal_member (r t s w : R175Scalar)
    (hr : 𝟘 < r) (ht : 𝟘 < t) (hs : 𝟘 < s) (hw : 𝟘 < w)
    (hss : s*s=𝟙 + -(r*r)) (hww : w*w=𝟙 + -(t*t)) (he : r*r=t*t) :
    r175U2Member (r175Second (r*t) (r*w) (-(s*t)) (s*w)) := by
  have hh := r175MixedDet r t s w hss hww
  rw [he,add_neg_cancel,neg_mul_neg] at hh
  have hp := r171PositiveSquare_unique _ _ (TreeR.mul_pos hr hw) (TreeR.mul_pos hs ht) (CRing.eq_of_add_neg_eq_zero hh)
  constructor
  · rfl
  · change -(s*t)= -(r*w)
    rw [hp]

theorem r176Generated_conformal (r t s w : R175Scalar)
    (hr : 𝟘 < r) (ht : 𝟘 < t) (hs : 𝟘 < s) (hw : 𝟘 < w)
    (hss : s*s=𝟙 + -(r*r)) (hww : w*w=𝟙 + -(t*t)) (he : r*r=t*t)
    (B : r175Biv) :
    r176Generated r175E12 (r175Second (r*t) (r*w) (-(s*t)) (s*w)) B ↔ r175U2Member B := by
  constructor
  · intro h
    have hL : r175U2Member r175E12 := by
      constructor
      · rfl
      · change (𝟘 : R175Scalar)= -𝟘
        rw [neg_zero]
    exact h r175U2Member r175U2_closed hL
      (r176Second_conformal_member r t s w hr ht hs hw hss hww he)
  · intro h S hS hL hM
    obtain ⟨h1,h2,h3,h4⟩ := r175Second_conformal r t s w hr ht hs hw hss hww he S hS hL hM
    exact r175Four_span S hS h1 h2 h3 h4 B h

theorem r176Generated_nonconformal (r t s w : R175Scalar)
    (hs : 𝟘 < s) (hw : 𝟘 < w)
    (hss : s*s=𝟙 + -(r*r)) (hww : w*w=𝟙 + -(t*t))
    (ha : TreeR.RApart (r*r + -(t*t)) 𝟘) (B : r175Biv) :
    r176Generated r175E12 (r175Second (r*t) (r*w) (-(s*t)) (s*w)) B := by
  intro S hS hL hM
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := r175Second_nonconformal r t s w hs hw hss hww ha S hS hL hM
  exact r175Six_span S hS h1 h2 h3 h4 h5 h6 B

theorem r176QDifference_apart (x y : QStar) (h : x≠y) :
    TreeR.RApart (TreeR.ofQ x + -(TreeR.ofQ y)) 𝟘 := by
  rw [← TreeR.ofQ_neg,← TreeR.ofQ_add,← TreeR.ofQ_zero (K := QStar)]
  have hn : x + -y ≠ 𝟘 := fun he => h (CRing.eq_of_add_neg_eq_zero he)
  cases TOField.le_total (x + -y) 𝟘 with
  | inl hle => exact Or.inl (TreeR.ofQ_lt_ofQ (TOField.lt_of_le_of_ne hle hn))
  | inr hle => exact Or.inr (TreeR.ofQ_lt_ofQ (TOField.lt_of_le_of_ne hle (fun he => hn he.symm)))

theorem r176QCross_classification (r t s w : R175Scalar) (q q' : QStar)
    (hr : 𝟘 < r) (ht : 𝟘 < t) (hs : 𝟘 < s) (hw : 𝟘 < w)
    (hss : s*s=𝟙 + -(r*r)) (hww : w*w=𝟙 + -(t*t))
    (h1 : r*r=TreeR.ofQ q) (h2 : t*t=TreeR.ofQ q') :
    (q=q' → ∀ B, r176Generated r175E12 (r175Second (r*t) (r*w) (-(s*t)) (s*w)) B ↔ r175U2Member B) ∧
    (q≠q' → ∀ B, r176Generated r175E12 (r175Second (r*t) (r*w) (-(s*t)) (s*w)) B) := by
  constructor
  · intro he B
    apply r176Generated_conformal r t s w hr ht hs hw hss hww
    rw [h1,h2,he]
  · intro he B
    apply r176Generated_nonconformal r t s w hs hw hss hww
    rw [h1,h2]
    exact r176QDifference_apart q q' he

end Rootless
end LocalStar
