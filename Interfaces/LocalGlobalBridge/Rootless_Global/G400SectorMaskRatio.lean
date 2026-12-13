import Rootless_Global.G394SectorSingleRayObstruction
import Rootless_Global.G399LocalNullTrace

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaCylinderSectorMaskMass_mul (a b : QStar) (n : TreeN) :
    omegaCylinderSectorMaskMass (a*b) n = omegaCylinderSectorMaskMass a n * omegaCylinderSectorMaskMass b n := by
  induction n with
  | nil => exact (one_mul (𝟙 : QStar)).symm
  | cons c n ih =>
    cases c
    change (a*b)*omegaCylinderSectorMaskMass (a*b) n =
      (a*omegaCylinderSectorMaskMass a n)*(b*omegaCylinderSectorMaskMass b n)
    rw [ih, mul_mul_mul_comm]

theorem omegaCylinderWeight_mass (q n : TreeN) (hq : (𝟘 : QStar) < natCast q) :
    omegaSectorCylinderWeight q n = omegaCylinderSectorMaskMass (inv (natCast q)) n := by
  induction n with
  | nil => exact inv_one
  | cons c n ih =>
    cases c
    change inv (natCast q * omegaWordLevelCount q n) =
      inv (natCast q) * omegaCylinderSectorMaskMass (inv (natCast q)) n
    rw [inv_mul_distrib (ne_zero_of_pos hq) (ne_zero_of_pos (omegaCylinderLevelCount_pos q n hq))]
    change inv (natCast q) * omegaSectorCylinderWeight q n = _
    rw [ih]

theorem omegaCylinderMask_norm_ratio {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (p : Child q → QStar) (hp : ∀ c, p c * p c = p c) (n : TreeN) :
    omegaCylinderPair q n (omegaCylinderSectorMask p) (omegaCylinderSectorMask p) =
      omegaCylinderSectorMaskMass (inv (natCast q) * FinSum.sumC q p) n := by
  rw [omegaCylinderSectorMask_norm p hp n, omegaCylinderWeight_mass q n hq, omegaCylinderSectorMaskMass_mul]

theorem omegaCylinderMaskMass_nonneg (r : QStar) (hr : 𝟘 ≤ r) (n : TreeN) :
    𝟘 ≤ omegaCylinderSectorMaskMass r n := by
  induction n with
  | nil => exact zero_le_one
  | cons c n ih =>
    cases c
    exact mul_nonneg hr ih

theorem omegaCylinderMaskMass_antitone_step (r : QStar) (hr : 𝟘 ≤ r) (h1 : r ≤ 𝟙) (n : TreeN) :
    omegaCylinderSectorMaskMass r (TreeN.succ n) ≤ omegaCylinderSectorMaskMass r n := by
  change r * omegaCylinderSectorMaskMass r n ≤ _
  have h := mul_le_mul_of_nonneg_right (omegaCylinderMaskMass_nonneg r hr n) h1
  rw [one_mul] at h
  exact h

theorem omegaCylinderMaskMass_le_eps (r : QStar) (hr : 𝟘 ≤ r)
    (hh : r ≤ eps (K := QStar) TreeN.one) (n : TreeN) :
    omegaCylinderSectorMaskMass r n ≤ eps (K := QStar) n := by
  induction n with
  | nil =>
    change (𝟙 : QStar) ≤ eps TreeN.zero
    rw [eps_zero]
    exact le_refl _
  | cons c n ih =>
    cases c
    change r * omegaCylinderSectorMaskMass r n ≤ eps (TreeN.succ n)
    have he : eps (K := QStar) (TreeN.succ n) = eps TreeN.one * eps n := eps_add TreeN.one n
    rw [he]
    exact mul_le_mul hr hh (omegaCylinderMaskMass_nonneg r hr n) ih

theorem omegaCylinderSectorMask_halfRestriction {a q : TreeN}
    (ha : (𝟘 : QStar) < natCast a) (hq : (𝟘 : QStar) < natCast q)
    (p : Child q → QStar) (hp : ∀ c, p c * p c = p c) (h0 : ∀ c, 𝟘 ≤ p c)
    (j : Child a → Child q) (hj : ∀ c, p (j c) = 𝟙)
    (hh : inv (natCast q) * FinSum.sumC q p ≤ eps (K := QStar) TreeN.one)
    (δ : QStar) (hδ : 𝟘 < δ) :
    ∃ n : TreeN,
      omegaCylinderPair q n (omegaCylinderSectorMask p) (omegaCylinderSectorMask p) < δ ∧
      omegaCylinderPair a n (fun w => omegaCylinderSectorMask p (mapL j w))
        (fun w => omegaCylinderSectorMask p (mapL j w)) = 𝟙 := by
  obtain ⟨n,hn⟩ := exists_eps_lt hδ
  refine ⟨n,?_,omegaCylinderSectorMask_restricted_norm ha p j hj n⟩
  rw [omegaCylinderMask_norm_ratio hq p hp n]
  exact lt_of_le_of_lt (omegaCylinderMaskMass_le_eps _ (mul_nonneg (le_of_lt (inv_pos hq))
    (LocalStar.sumC_nonneg q p h0)) hh n) hn

theorem omegaCylinderMaskMass_linear_budget (r d : QStar)
    (hr : 𝟘 ≤ r) (hd : 𝟘 ≤ d) (hs : r+d = 𝟙) (n : TreeN) :
    (natCast n * d) * omegaCylinderSectorMaskMass r n + omegaCylinderSectorMaskMass r n ≤ 𝟙 := by
  have hr1 : r ≤ 𝟙 := by
    have h := le_add_of_nonneg_right (x := r) hd
    rw [hs] at h
    exact h
  induction n with
  | nil =>
    change ((𝟘 : QStar) * d) * 𝟙 + 𝟙 ≤ 𝟙
    rw [zero_mul, zero_mul, zero_add]
    exact le_refl _
  | cons c n ih =>
    cases c
    let m := omegaCylinderSectorMaskMass r n
    let t := omegaCylinderSectorMaskMass r (TreeN.succ n)
    have htm : t ≤ m := omegaCylinderMaskMass_antitone_step r hr hr1 n
    have h₁ := mul_le_mul_of_nonneg_left (mul_nonneg (natCast_nonneg (K := QStar) n) hd) htm
    have h₂ := mul_le_mul_of_nonneg_left hd htm
    have h₃ : d*m+t = m := by
      change d*m+r*m=m
      rw [← right_distrib, add_comm d r, hs, one_mul]
    have hstep := add_le_add (add_le_add h₁ h₂) (le_refl t)
    change (natCast n * d)*t + d*t + t ≤ (natCast n*d)*m + d*m + t at hstep
    rw [add_assoc ((natCast n)*d*m), h₃] at hstep
    have he : (natCast (K := QStar) (TreeN.succ n)*d)*t+t = (natCast n*d)*t+d*t+t := by
      change (natCast (K := QStar) (UnitChild.only :: n)*d)*t+t = _
      rw [natCast_cons, right_distrib, one_mul, right_distrib, add_comm (d*t)]
    show (natCast (K := QStar) (TreeN.succ n)*d)*t+t ≤ 𝟙
    rw [he]
    exact le_trans hstep ih

theorem omegaCylinderMaskMass_small (r d : QStar)
    (hr : 𝟘 ≤ r) (hd : 𝟘 < d) (hs : r+d = 𝟙) (δ : QStar) (hδ : 𝟘 < δ) :
    ∃ n : TreeN, omegaCylinderSectorMaskMass r n < δ := by
  obtain ⟨k,hk⟩ := exists_eps_lt hδ
  let e : QStar := eps k
  have he : 𝟘 < e := eps_pos k
  let n := archBound (inv (e*d))
  have hN := le_archBound (inv (e*d))
  have hprod := mul_le_mul_of_nonneg_right (le_of_lt (mul_pos he hd)) hN
  rw [inv_mul_self (ne_zero_of_pos (mul_pos he hd))] at hprod
  let C : QStar := natCast n*d
  have hc : 𝟘 ≤ C := mul_nonneg (natCast_nonneg n) (le_of_lt hd)
  have hp : 𝟙 ≤ e*C := by
    change (𝟙 : QStar) ≤ e*(natCast n*d)
    rw [mul_left_comm e]
    exact hprod
  have hne : C ≠ 𝟘 := by
    intro h
    rw [h,mul_zero] at hp
    exact (TOField.not_lt_of_le hp zero_lt_one)
  have hcpos : 𝟘 < C := TOField.lt_of_le_of_ne hc (fun h => hne h.symm)
  have hb := omegaCylinderMaskMass_linear_budget r d hr (le_of_lt hd) hs n
  have hm : 𝟘 ≤ omegaCylinderSectorMaskMass r n := omegaCylinderMaskMass_nonneg r hr n
  have hbound : omegaCylinderSectorMaskMass r n * C ≤ 𝟙 := by
    rw [mul_comm]
    exact le_trans (le_add_of_nonneg_right hm) hb
  have hh := mul_le_mul_of_nonneg_right (le_of_lt (inv_pos hcpos)) hp
  rw [one_mul, mul_assoc, mul_inv_self hne, mul_one] at hh
  have hz := le_mul_inv_of_mul_le hcpos hbound
  rw [one_mul] at hz
  exact ⟨n,lt_of_le_of_lt (le_trans hz hh) hk⟩

theorem omegaCylinderSectorMask_properRestriction {a q : TreeN}
    (ha : (𝟘 : QStar) < natCast a) (hq : (𝟘 : QStar) < natCast q)
    (p : Child q → QStar) (hp : ∀ c, p c * p c = p c) (h0 : ∀ c, 𝟘 ≤ p c)
    (j : Child a → Child q) (hj : ∀ c, p (j c) = 𝟙)
    (d : QStar) (hd : 𝟘 < d) (hproper : inv (natCast q)*FinSum.sumC q p + d = 𝟙)
    (δ : QStar) (hδ : 𝟘 < δ) :
    ∃ n : TreeN,
      omegaCylinderPair q n (omegaCylinderSectorMask p) (omegaCylinderSectorMask p) < δ ∧
      omegaCylinderPair a n (fun w => omegaCylinderSectorMask p (mapL j w))
        (fun w => omegaCylinderSectorMask p (mapL j w)) = 𝟙 := by
  obtain ⟨n,hn⟩ := omegaCylinderMaskMass_small _ d
    (mul_nonneg (le_of_lt (inv_pos hq)) (LocalStar.sumC_nonneg q p h0)) hd hproper δ hδ
  refine ⟨n,?_,omegaCylinderSectorMask_restricted_norm ha p j hj n⟩
  rw [omegaCylinderMask_norm_ratio hq p hp n]
  exact hn

theorem omegaCylinderMask_idempotent_zero_or_one (x : QStar) (h : x*x=x) : x=𝟘 ∨ x=𝟙 := by
  cases LocalStar.decEqK x 𝟘 with
  | isTrue hx => exact Or.inl hx
  | isFalse hx =>
    apply Or.inr
    apply mul_left_cancel' hx
    rw [h,mul_one]

theorem omegaCylinderMask_missing_gap {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (p : Child q → QStar) (hp : ∀ c, p c * p c = p c) (c₀ : Child q) (hz : p c₀=𝟘) :
    ∃ d : QStar, 𝟘 < d ∧ inv (natCast q)*FinSum.sumC q p+d=𝟙 := by
  have hs := LocalStar.sumC_le q (f := fun c => p c + FinSum.delta c₀ 𝟙 c)
    (g := fun _ => 𝟙) (by
    intro c
    cases Child.decEq c c₀ with
    | isTrue he => rw [he,hz,FinSum.delta_self,zero_add]; exact le_refl _
    | isFalse he =>
      rw [FinSum.delta_ne 𝟙 he, add_zero]
      cases omegaCylinderMask_idempotent_zero_or_one (p c) (hp c) with
      | inl h => rw [h]; exact zero_le_one
      | inr h => rw [h]; exact le_refl _)
  rw [FinSum.sumC_add, FinSum.sumC_delta, LocalStar.sumC_const, mul_one] at hs
  have hm := mul_le_mul_of_nonneg_left (le_of_lt (inv_pos hq)) hs
  rw [left_distrib, mul_one, inv_mul_self (ne_zero_of_pos hq)] at hm
  let r := inv (natCast (K := QStar) q) * FinSum.sumC q p
  let d := 𝟙 + -r
  have hd : inv (natCast (K := QStar) q) ≤ d := by
    apply le_sub_iff_add_le
    rw [add_comm]
    exact hm
  refine ⟨d,lt_of_lt_of_le (inv_pos hq) hd,?_⟩
  change r + (𝟙 + -r) = 𝟙
  rw [add_comm 𝟙 (-r), ← add_assoc,add_neg_cancel,zero_add]

theorem omegaCylinderSectorMask_missingRestriction {a q : TreeN}
    (ha : (𝟘 : QStar) < natCast a) (hq : (𝟘 : QStar) < natCast q)
    (p : Child q → QStar) (hp : ∀ c, p c*p c=p c)
    (j : Child a → Child q) (hj : ∀ c, p (j c)=𝟙) (c₀ : Child q) (hz : p c₀=𝟘)
    (δ : QStar) (hδ : 𝟘 < δ) :
    ∃ n : TreeN,
      omegaCylinderPair q n (omegaCylinderSectorMask p) (omegaCylinderSectorMask p) < δ ∧
      omegaCylinderPair a n (fun w => omegaCylinderSectorMask p (mapL j w))
        (fun w => omegaCylinderSectorMask p (mapL j w)) = 𝟙 := by
  obtain ⟨d,hd,hs⟩ := omegaCylinderMask_missing_gap hq p hp c₀ hz
  have h0 : ∀ c, 𝟘 ≤ p c := by
    intro c
    cases omegaCylinderMask_idempotent_zero_or_one (p c) (hp c) with
    | inl h => rw [h]; exact le_refl _
    | inr h => rw [h]; exact zero_le_one
  exact omegaCylinderSectorMask_properRestriction ha hq p hp h0 j hj d hd hs δ hδ

end Rootless
end LocalStar
