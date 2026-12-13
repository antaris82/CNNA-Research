import Phase3_0061.SpectralMoments

open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless
open Energy

local notation "pw" => omegaRationalLayerPower
local notation "twoQ" => (natCast (K := QStar) (TreeN.succ TreeN.one))
local notation "halfQ" => (inv twoQ)

private theorem p3bl_power_nonneg (a : QStar) (ha : 𝟘 ≤ a) (n : TreeN) : 𝟘 ≤ pw a n := by
  induction n with
  | nil => exact TOField.zero_le_one
  | cons u n ih => exact TOField.mul_nonneg ha ih

private theorem p3bl_power_mono (a d : QStar) (ha : 𝟘 ≤ a) (had : a ≤ d) (n : TreeN) : pw a n ≤ pw d n := by
  induction n with
  | nil => exact TOField.le_refl _
  | cons u n ih => exact TOField.mul_le_mul ha had (p3bl_power_nonneg a ha n) ih

private theorem p3bl_power_le_one (a : QStar) (ha : 𝟘 ≤ a) (hb : a ≤ 𝟙) (n : TreeN) : pw a n ≤ 𝟙 := by
  induction n with
  | nil => exact TOField.le_refl _
  | cons u n ih =>
    change a*pw a n ≤ 𝟙
    have he := TOField.mul_le_mul ha hb (p3bl_power_nonneg a ha n) ih
    rw [one_mul] at he
    exact he

private theorem p3bl_two_positive : (𝟘 : QStar) < twoQ := natCast_pos (TreeN.zero_lt_succ _)

private theorem p3bl_half_add : halfQ+halfQ = 𝟙 := by
  have ht : (𝟙 : QStar)+𝟙 = twoQ := by
    change (𝟙 : QStar)+𝟙 = 𝟙+natCast TreeN.one
    rw [natCast_one]
  calc
    _ = (𝟙 : QStar)*halfQ+𝟙*halfQ := by simp only [one_mul]
    _ = _ := by rw [← right_distrib,ht,mul_inv_cancel' (ne_zero_of_pos p3bl_two_positive)]

private theorem p3bl_spectral_ratio (b k : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    let c := pw (inv (natCast b)) (TreeN.succ k)
    let r := pw (inv (natCast (TreeN.succ b))) (TreeN.succ k)
    𝟘 ≤ c ∧ c ≤ 𝟙 ∧ 𝟘 ≤ r ∧ r ≤ inv (natCast (TreeN.succ b)) ∧ inv (natCast (TreeN.succ b)) ≤ halfQ := by
  dsimp only
  have hb₁ : (𝟙 : QStar) ≤ natCast b := by
    rw [← natCast_one]; exact natCast_le (TreeN.succ_le_of_lt hb)
  have hq₂ : twoQ ≤ natCast (TreeN.succ b) :=
    natCast_le (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.succ_le_of_lt hb))
  have hq₁ : (𝟙 : QStar) ≤ natCast (TreeN.succ b) := by
    rw [← natCast_one]; exact natCast_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ b))
  have hbpos := TOField.le_of_lt (inv_pos (natCast_pos hb : (𝟘 : QStar) < natCast b))
  have hqpos := TOField.le_of_lt (inv_pos (natCast_pos (TreeN.zero_lt_succ b) : (𝟘 : QStar) < natCast (TreeN.succ b)))
  have hb_inv := inv_le_inv (TOField.zero_lt_one : (𝟘 : QStar) < 𝟙) hb₁
  have hq_inv := inv_le_inv (TOField.zero_lt_one : (𝟘 : QStar) < 𝟙) hq₁
  rw [inv_one] at hb_inv hq_inv
  refine ⟨p3bl_power_nonneg _ hbpos _,p3bl_power_le_one _ hbpos hb_inv _,p3bl_power_nonneg _ hqpos _,?_,inv_le_inv p3bl_two_positive hq₂⟩
  rw [omegaLayerPower_succ]
  have hh := TOField.mul_le_mul_of_nonneg_left hqpos (p3bl_power_le_one _ hqpos hq_inv k)
  rw [mul_one] at hh
  exact hh

def p3blZetaValue (b k : TreeN) : QStar :=
  pw (inv (natCast b)) (TreeN.succ k) * inv (𝟙 + -pw (inv (natCast (TreeN.succ b))) (TreeN.succ k))

private theorem p3bl_denom (r : QStar) (hr : r ≤ halfQ) : halfQ ≤ 𝟙 + -r := by
  have h' := TOField.add_le_add_left halfQ (TOField.sub_nonneg_of_le hr)
  rw [add_zero,← add_assoc,p3bl_half_add] at h'
  exact h'

theorem p3bl_zeta_exact_remainder (b k N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    p3blZetaValue b k + -p3bkZetaPartial b k N =
      p3blZetaValue b k * pw (pw (inv (natCast (TreeN.succ b))) (TreeN.succ k)) N := by
  let c := pw (inv (natCast b)) (TreeN.succ k)
  let r := pw (inv (natCast (TreeN.succ b))) (TreeN.succ k)
  let d := (𝟙 : QStar)+ -r
  have h := p3bl_spectral_ratio b k hb
  have hd : (𝟘 : QStar) < d := TOField.lt_of_lt_of_le (inv_pos p3bl_two_positive) (p3bl_denom r (TOField.le_trans h.2.2.2.1 h.2.2.2.2))
  have hn := ne_zero_of_pos hd
  have hz : d*p3blZetaValue b k = c := by
    change d*(c*inv d) = c
    rw [mul_left_comm d c (inv d),mul_inv_cancel' hn,mul_one]
  have hp := p3bk_zeta_partial_closed b k N hb
  change d*p3bkZetaPartial b k N = c*(𝟙 + -pw r N) at hp
  apply TField.mul_left_cancel' hn
  change d*(p3blZetaValue b k + -p3bkZetaPartial b k N) = d*(p3blZetaValue b k*pw r N)
  rw [left_distrib,mul_neg,hz,hp,← mul_assoc,hz,left_distrib,mul_one,mul_neg,neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem p3bl_zeta_remainder_bound (b k N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    𝟘 ≤ p3blZetaValue b k + -p3bkZetaPartial b k N ∧
    p3blZetaValue b k + -p3bkZetaPartial b k N ≤ twoQ*pw (inv (natCast (TreeN.succ b))) N := by
  let c := pw (inv (natCast b)) (TreeN.succ k)
  let r := pw (inv (natCast (TreeN.succ b))) (TreeN.succ k)
  let d := (𝟙 : QStar)+ -r
  have h := p3bl_spectral_ratio b k hb
  have hden : halfQ ≤ d := p3bl_denom r (TOField.le_trans h.2.2.2.1 h.2.2.2.2)
  have hd : (𝟘 : QStar) < d := TOField.lt_of_lt_of_le (inv_pos p3bl_two_positive) hden
  have hi := inv_le_inv (inv_pos p3bl_two_positive) hden
  rw [inv_inv' (ne_zero_of_pos p3bl_two_positive)] at hi
  have hz : (𝟘 : QStar) ≤ p3blZetaValue b k := TOField.mul_nonneg h.1 (TOField.le_of_lt (inv_pos hd))
  have hbnd : p3blZetaValue b k ≤ twoQ := by
    change c*inv d ≤ twoQ
    have he := TOField.mul_le_mul h.1 h.2.1 (TOField.le_of_lt (inv_pos hd)) hi
    rw [one_mul] at he
    exact he
  rw [p3bl_zeta_exact_remainder b k N hb]
  exact ⟨TOField.mul_nonneg hz (p3bl_power_nonneg r h.2.2.1 N),
    TOField.mul_le_mul hz hbnd (p3bl_power_nonneg r h.2.2.1 N) (p3bl_power_mono r _ h.2.2.1 h.2.2.2.1 N)⟩

private theorem p3bl_half_power_eps (n : TreeN) : pw halfQ n = eps (K := QStar) n := by
  induction n with
  | nil => exact (eps_zero (K := QStar)).symm
  | cons u n ih =>
    cases u
    change halfQ*pw halfQ n = eps (K := QStar) (TreeN.succ n)
    rw [ih]
    change eps (K := QStar) TreeN.one*eps n = eps (K := QStar) (TreeN.one+n)
    exact (eps_add TreeN.one n).symm

theorem p3bl_zeta_dyadic_modulus (b k n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    𝟘 ≤ p3blZetaValue b k + -p3bkZetaPartial b k (TreeN.succ n) ∧
    p3blZetaValue b k + -p3bkZetaPartial b k (TreeN.succ n) ≤ eps (K := QStar) n := by
  have h := p3bl_spectral_ratio b k hb
  have hm := p3bl_power_mono (inv (natCast (TreeN.succ b))) halfQ
    (TOField.le_of_lt (inv_pos (natCast_pos (TreeN.zero_lt_succ b)))) h.2.2.2.2 (TreeN.succ n)
  have he := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt p3bl_two_positive) hm
  rw [p3bl_half_power_eps] at he
  have hh : twoQ*eps (K := QStar) (TreeN.succ n) = eps (K := QStar) n := by
    change ((𝟙 : QStar)+natCast TreeN.one)*eps (K := QStar) (TreeN.succ n) = _
    rw [natCast_one,right_distrib]
    simp only [one_mul,eps_succ_add]
  rw [hh] at he
  have hr := p3bl_zeta_remainder_bound b k (TreeN.succ n) hb
  exact ⟨hr.1,TOField.le_trans hr.2 he⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3blZetaValue
#print axioms LocalStar.Rootless.p3bl_zeta_exact_remainder
#print axioms LocalStar.Rootless.p3bl_zeta_remainder_bound
#print axioms LocalStar.Rootless.p3bl_zeta_dyadic_modulus
