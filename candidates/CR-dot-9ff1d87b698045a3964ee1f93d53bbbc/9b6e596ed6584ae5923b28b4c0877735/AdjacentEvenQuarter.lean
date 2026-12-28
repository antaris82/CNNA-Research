import RationalQuarterLift

open CSR CRing TField TreeR
namespace LocalStar.Rootless.AdjacentEvenQuarter
open RationalQuarterCrossing RationalQuarterLift PolyId
local notation "Q" => QStar
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def twice (x : Q) : Q := x+x
def eight (x : Q) : Q := twice (twice (twice x))
def smallGap (u : Q) : Q := eight u*(𝟙 + -u)
def doubleCos (u : Q) : Q := 𝟙 + -smallGap u

theorem cosine_formula (u : Q) : doubleCos u = twice ((twice u + -𝟙)*(twice u + -𝟙)) + -𝟙 := by
    let U := PE.var o
    let T := U+U
    let K := T+T
    let E := K+K
    have hc : polyCheck (PE.one + -(E*(PE.one + -U)))
      (((T + -PE.one)*(T + -PE.one))+((T + -PE.one)*(T + -PE.one)) + -PE.one) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [u]) hc

theorem double_bounds (u : Q) (hu : 𝟘 < u) (hv : u < 𝟙) (ht : eight u ≤ 𝟙) :
    𝟘 ≤ doubleCos u ∧ doubleCos u < 𝟙 ∧ defect (doubleCos u) ≤ twice (eight u) := by
    have two_pos (x : Q) (h : 𝟘 < x) : 𝟘 < twice x := by
      have hh := TOField.add_lt_add_of_lt_of_le h (TOField.le_of_lt h)
      rw [zero_add] at hh
      exact hh
    have he := two_pos _ (two_pos _ (two_pos _ hu))
    have hp := gap_pos u hv
    have hgap : 𝟘 < smallGap u := TOField.mul_pos he hp
    have hg1 : gap u ≤ 𝟙 := by
      have h := TOField.add_le_add_left (𝟙 : Q) (TOField.neg_le_neg (TOField.le_of_lt hu))
      rw [neg_zero,add_zero] at h
      exact h
    have hgaple := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt he) hg1
    rw [mul_one] at hgaple
    have h1 := TOField.le_trans hgaple ht
    have h0 := TOField.add_le_add_left (𝟙 : Q) (TOField.neg_le_neg h1)
    rw [add_neg_cancel] at h0
    have h2 := TOField.add_lt_add_left (𝟙 : Q) (by
      have h := TOField.add_lt_add_right (-smallGap u) hgap
      rw [zero_add,add_neg_cancel] at h
      exact h)
    rw [add_zero] at h2
    refine ⟨h0,h2,?_⟩
    have hv1 := TOField.le_of_lt h2
    have hsum := TOField.add_le_add_left 𝟙 hv1
    have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hgap) hsum
    have hid : defect (doubleCos u) = smallGap u*(𝟙+doubleCos u) := by
      let H := PE.var o
      have hcheck : polyCheck (PE.one + -((PE.one + -H)*(PE.one + -H)))
        (H*(PE.one+(PE.one + -H))) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [smallGap u]) hcheck
    change smallGap u*(𝟙+doubleCos u) ≤ smallGap u*(𝟙+𝟙) at hh
    rw [← hid,left_distrib,mul_one] at hh
    exact TOField.le_trans hh (TOField.add_le_add hgaple hgaple)

theorem even_quarter_bound (u : Q) (hu : 𝟘 < u) (hv : u < 𝟙) (ht : eight u ≤ 𝟙)
    (b : F) (hb : b*b = ofQ (defect (doubleCos u))) (hpos : 𝟘 ≤ b) :
    let a := doubleCos u
    let z := realOrbit a b (s (quarterIndex a))
    z.1*z.1 + (z.2 + -𝟙)*(z.2 + -𝟙) ≤ ofQ (twice (twice (eight u))) := by
    have h := double_bounds u hu hv ht
    apply TreeR.le_trans (quarter_real (doubleCos u) h.1 h.2.1 b hb hpos)
    rw [← ofQ_add]
    exact TreeR.ofQ_le_ofQ (TOField.add_le_add h.2.2 h.2.2)


def gain (p : Q) : Q := inv (p*p)

theorem gain_bounds (p : Q) (hp : 𝟘 < p*p) (hwide : eight 𝟙 ≤ p*p) :
    𝟘 < gain p ∧ gain p < 𝟙 ∧ eight (gain p) ≤ 𝟙 := by
    have hi := TOField.inv_pos hp
    have he : eight (gain p) = (eight 𝟙)*gain p := by
      unfold eight twice
      simp only [right_distrib,one_mul]
    have ht := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt hi) hwide
    change eight 𝟙 * gain p ≤ p*p*inv (p*p) at ht
    rw [← he,mul_inv_cancel' (TOField.ne_of_lt hp).symm] at ht
    have h2 := TOField.add_lt_add_of_lt_of_le hi (TOField.le_of_lt hi)
    rw [zero_add] at h2
    have h4 := TOField.add_lt_add_of_lt_of_le h2 (TOField.le_of_lt h2)
    rw [zero_add] at h4
    have ht' : gain p < eight (gain p) := by
      have h := TOField.add_lt_add_left (gain p) hi
      rw [add_zero] at h
      have h' := TOField.add_le_add (TOField.le_refl (gain p+gain p)) (TOField.le_of_lt h2)
      rw [add_zero] at h'
      have h'' := TOField.add_le_add (TOField.le_refl ((gain p+gain p)+(gain p+gain p))) (TOField.le_of_lt h4)
      rw [add_zero] at h''
      exact TOField.lt_of_lt_of_le h (TOField.le_trans h' h'')
    exact ⟨hi,TOField.lt_of_lt_of_le ht' ht,ht⟩

theorem arity_quarter (p : Q) (hp : 𝟘 < p*p) (hwide : eight 𝟙 ≤ p*p)
    (b : F) (hb : b*b = ofQ (defect (doubleCos (gain p)))) (hpos : 𝟘 ≤ b) :
    let a := doubleCos (gain p)
    let z := realOrbit a b (s (quarterIndex a))
    z.1*z.1 + (z.2+-𝟙)*(z.2+-𝟙) ≤ ofQ (twice (twice (eight (gain p)))) := by
    have h := gain_bounds p hp hwide
    exact even_quarter_bound (gain p) h.1 h.2.1 h.2.2 b hb hpos

end LocalStar.Rootless.AdjacentEvenQuarter
