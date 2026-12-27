import Phase3_0271.ScreenCone

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.NullScreen
namespace CNNA.PaperESpace

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "A" => Cliff.addV4
local notation "S" => Cliff.smulV4
local notation "num" => (TreeR.natR : TreeN → F)
local notation "o" => TreeN.zero

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem cast_lt {a b : TreeN} (h : TreeN.PathLT a b) : num a < num b :=
  TreeR.ofQ_lt_ofQ (TOField.natCast_lt h)

theorem cast_pos {a : TreeN} (h : TreeN.PathLT o a) : 𝟘 < num a := by
  have ha := cast_lt h
  rwa [natR_zero] at ha

theorem plus_pos {x y : F} (h : 𝟘 < x) (g : 𝟘 < y) : 𝟘 < x+y := by
  have e := TreeR.add_lt_add_right y h
  rw [zero_add] at e
  exact TreeR.lt_trans g e

theorem plus_right {x y : F} (g : 𝟘 < y) : x < x+y := by
  have e := TreeR.add_lt_add_right x g
  rwa [zero_add,add_comm y] at e

theorem diff_pos {x y : F} (h : x < y) : 𝟘 < y + -x := by
  have e := TreeR.add_lt_add_right (-x) h
  rwa [add_neg_cancel] at e

theorem flip {x y : F} (h : x < y) : -y < -x := by
  have e := TreeR.add_lt_add_right (-x + -y) h
  rwa [← add_assoc,add_neg_cancel,zero_add,add_comm (-x),← add_assoc,add_neg_cancel,zero_add] at e

def line (x t : F) : V := ⟨t,x,𝟘,𝟘⟩
def delta (a b : V) := A b (S (-𝟙 : F) a)
def interval (a b : V) := metric (delta a b) (delta a b)
def frame (L : Lorentz) (z x : V) := A z (L.run x)

theorem covariance (L : Lorentz) (z a b : V) :
    interval (frame L z a) (frame L z b) = interval a b := by
  have cut (w x y : F) : (w+y)+(-𝟙)*(w+x) = y+(-𝟙)*x := by
    rw [neg_mul,one_mul,neg_add,add_add_add_comm,add_neg_cancel,zero_add,neg_mul,one_mul]
  have e : delta (frame L z a) (frame L z b) = L.run (delta a b) := by
    rw [delta,delta,L.add,L.scale]
    exact Cliff.v4_ext (cut _ _ _) (cut _ _ _) (cut _ _ _) (cut _ _ _)
  rw [interval,e,L.preserve]
  rfl

theorem factor (t r : F) : t*t + -(r*r) = (t+r)*(t + -r) := by
  rw [left_distrib,right_distrib,right_distrib,mul_neg,mul_neg,
    mul_comm r t,add_add_add_comm,add_assoc (t*t),← add_assoc (-(t*r)),neg_add_cancel,zero_add]

theorem axial (x y t u : F) :
    interval (line x t) (line y u) =
      ((u + -t)+(y + -x))*((u + -t) + -(y + -x)) := by
  rw [interval,formula,← factor]
  simp only [delta,Cliff.addV4,Cliff.smulV4,line,neg_mul,one_mul,neg_zero,zero_mul,add_zero]

theorem worldline (x t u : F) (h : t < u) (L : Lorentz) (z : V) :
    interval (frame L z (line x t)) (frame L z (line x u)) =
      (u + -t)*(u + -t) ∧
    𝟘 < interval (frame L z (line x t)) (frame L z (line x u)) := by
  rw [covariance,axial,add_neg_cancel,neg_zero,add_zero]
  exact ⟨rfl,TreeR.mul_pos (diff_pos h) (diff_pos h)⟩

theorem spacelike {x y t u : F} (lo : -(y + -x) < u + -t) (hi : u + -t < y + -x) :
    interval (line x t) (line y u) < 𝟘 := by
  rw [axial]
  have h := diff_pos lo
  rw [neg_neg] at h
  have e := flip (TreeR.mul_pos h (diff_pos hi))
  rwa [neg_zero,← mul_neg,neg_add,neg_neg,add_comm (-(y + -x))] at e

theorem timelike {x y t u : F} (h : 𝟘 < y + -x) (hi : y + -x < u + -t) :
    𝟘 < interval (line x t) (line y u) := by
  rw [axial]
  exact TreeR.mul_pos (plus_pos (TreeR.lt_trans h hi) h) (diff_pos hi)

theorem lightlike {x y t u : F} (hi : u + -t = y + -x) :
    interval (line x t) (line y u) = 𝟘 := by
  rw [axial,hi,add_neg_cancel,mul_zero]

theorem margin {x y t u d e : F}
    (ht : -e ≤ u + -t) (hu : u + -t ≤ e) (h : 𝟘 ≤ e)
    (small : e < y + -x) (big : (y + -x)+e < d+d) :
    interval (line x t) (line y u) < 𝟘 ∧
    𝟘 < interval (line x (t + -d)) (line y (u+d)) := by
  refine ⟨spacelike (TreeR.lt_of_lt_of_le (flip small) ht) (TreeR.lt_of_le_of_lt hu small),
    timelike (TreeR.lt_of_le_of_lt h small) ?_⟩
  have he := TreeR.add_lt_add_right (-e) big
  rw [add_assoc,add_neg_cancel,add_zero] at he
  rw [neg_add,neg_neg,add_add_add_comm u,add_comm (u + -t)]
  exact TreeR.lt_of_lt_of_le he (TreeR.add_le_add_left _ ht)

end CNNA.PaperESpace
