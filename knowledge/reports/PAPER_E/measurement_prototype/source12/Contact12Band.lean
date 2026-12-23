import Contact12Store
import Herald12Order

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperEHerald CNNA.PaperETemporal.GateLedger
namespace CNNA.PaperETrigger
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "P" => CNNA.PaperEActivation.price
local notation "num" => (TreeR.natR : TreeN → F)
set_option maxHeartbeats 420000
set_option maxRecDepth 8192

def passband (x : F) := (x+x + -early)*(P + -(x+x))
def lower (e : F) := (early + -(e+e))*(late + -(early+(e+e)))

theorem diffpos {a b : F} (h : a < b) : 𝟘 < b + -a := by
  have z := TreeR.add_lt_add_right (-a) h
  rwa [add_neg_cancel] at z

theorem margin_gain {e : F} (he : margin e) :
    ∃ K : F, 𝟘 ≤ K ∧ 𝟙 < K*lower e := by
  obtain ⟨j,hj⟩ := CNNA.PaperEActivation.enough (TreeR.mul_pos (diffpos he.1) (diffpos he.2))
  exact ⟨num j,CNNA.PaperEActivation.nonneg j,hj⟩

private theorem product {a b x y : F} (ha : 𝟘 < a) (hb : 𝟘 < b) (hx : a ≤ x) (hy : b ≤ y) :
    a*b ≤ x*y := by
  have w := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt hb) hx
  rw [mul_comm b,mul_comm b] at w
  exact TreeR.le_trans w (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans (TreeR.le_of_lt ha) hx) hy)

theorem pass {e x : F} (he : margin e) (h : Near x early e) :
    lower e ≤ passband x := by
  apply product (diffpos he.1) (diffpos he.2)
  · have hh := TreeR.add_le_add h.2 h.2
    rw [add_add_add_comm] at hh
    have hu := TreeR.add_le_add_right (-(early+(e+e))) hh
    rw [add_sub_add_right] at hu
    rwa [add_sub_add_left] at hu
  · have hh := TreeR.add_le_add h.1 h.1
    rw [add_add_add_comm,add_assoc] at hh
    have hu := TreeR.add_le_add_left (early+late) (TreeR.neg_le_neg hh)
    rwa [add_sub_add_left,level_sum] at hu

private theorem cross {x v w : F} (h : x ≤ v) (hw : v ≤ w) :
    (x + -v)*(w + -x) ≤ 𝟘 := by
  have f := TreeR.add_le_add_right (-x) (TreeR.le_trans h hw)
  rw [add_neg_cancel] at f
  have l := TreeR.add_le_add_right (-v) h
  rw [add_neg_cancel] at l
  have a := TreeR.mul_le_mul_of_nonneg_left f l
  rwa [mul_zero,mul_comm] at a

theorem stop {e x : F} (he : margin e) (h : Near x 𝟘 e ∨ Near x late e) :
    passband x ≤ 𝟘 := by
  have ep : early ≤ P := by
    have hl := TreeR.add_le_add_left early (TreeR.le_of_lt (TreeR.lt_trans early_pos early_late))
    rwa [add_zero,level_sum] at hl
  rcases h with hz|hl
  · have hh := hz.1
    rw [zero_add] at hh
    exact cross (TreeR.le_trans (TreeR.add_le_add hh hh) (TreeR.le_of_lt he.1)) ep
  have hh := TreeR.add_le_add hl.2 hl.2
  rw [add_add_add_comm] at hh
  have uu := TreeR.add_le_add_right late (TreeR.le_of_lt he.2)
  rw [add_right_comm early,level_sum] at uu
  have vv := TreeR.add_le_add_right (-(e+e)) (TreeR.le_trans uu hh)
  rw [add_assoc,add_neg_cancel,add_zero,add_assoc,add_neg_cancel,add_zero] at vv
  have hh' := TreeR.add_le_add_right (-early) (TreeR.le_trans ep vv)
  rw [add_neg_cancel] at hh'
  have p := TreeR.add_le_add_right (-(x+x)) vv
  rw [add_neg_cancel] at p
  have aa := TreeR.mul_le_mul_of_nonneg_left hh' p
  rwa [mul_zero] at aa

theorem margin_zero : margin 𝟘 := by
  rw [margin,zero_add,add_zero]
  exact ⟨early_pos,early_late⟩

end CNNA.PaperETrigger
