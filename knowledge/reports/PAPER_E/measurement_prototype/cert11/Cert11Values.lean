import Cert11Returns

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperELimit CNNA.PaperETemporal CNNA.PaperFNativeBinary CNNA.PaperEExact CNNA.PaperEAngle
namespace CNNA.PaperECert

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

open CNNA.PaperELag CNNA.PaperELag.Long
local notation "F" => TreeR QStar

theorem quadruple {d l h : Signed} {x : F} (b : Bounds d l h x) :
    Bounds d (inc (inc l l) (inc l l)) (inc (inc h h) (inc h h))
      ((𝟙 + 𝟙 + (𝟙 + 𝟙))*x) := by
  rw [right_distrib,right_distrib,one_mul]
  exact sum_bounds (sum_bounds b b) (sum_bounds b b)

theorem decimal {d l h t a b : Signed} {x : F} (hd : 𝟘 < r d) (ht : 𝟘 < r t)
    (q : Bounds d l h x)
    (low : le (prod t l) (prod d a) = false) (high : le (prod d b) (prod t h) = false) :
    r a < r t*x ∧ r t*x < r b := by
  have v := r_lt low
  have w := r_lt high
  simp only [r_mul] at v w
  constructor
  · apply cancel_lt hd
    rw [mul_left_comm]
    exact TreeR.lt_of_lt_of_le v (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ht) q.1)
  · apply cancel_lt hd
    rw [mul_left_comm]
    exact TreeR.lt_of_le_of_lt (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt ht) q.2) w

def decimalScale : Signed := ([false,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,true,false,false,true,false,true,false,false,true,false,true,false,true,true,false,false,false,true,false,true,true,true],[])
def lower100 : Signed := ([false,false,true,true,true,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,false,false,true,true,false,true,true,false,true,true],[])
def upper100 : Signed := ([true,false,true,true,true,true,true,false,true,true,true,true,false,false,true,false,false,true,true,true,true,true,false,true,false,false,false,true,true,false,true,true,false,true,true],[])
def lower752 : Signed := ([false,false,true,false,true,true,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,true,true,false,true,true,true,true,false,true],[])
def upper752 : Signed := ([false,true,false,true,true,true,true,false,true,false,true,true,false,true,false,false,false,false,false,true,false,true,true,true,false,true,true,true,true,false,true],[])

theorem decimalScale_pos : 𝟘 < r decimalScale := r_pos (by decide +kernel)

end CNNA.PaperECert

open CNNA.PaperELag CNNA.PaperECert
namespace CNNA.PaperELag.Long

set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

theorem value100 :
    r lower100 < r decimalScale * ((𝟙 + 𝟙 + (𝟙 + 𝟙)) * (D lag100 + gap)) ∧
    r decimalScale * ((𝟙 + 𝟙 + (𝟙 + 𝟙)) * (D lag100 + gap)) < r upper100 :=
  decimal double_pos decimalScale_pos
    (quadruple (sum_bounds (rescale t100.1) gap_bounds)) (by decide +kernel) (by decide +kernel)

theorem value752 :
    r lower752 < r decimalScale * ((𝟙 + 𝟙 + (𝟙 + 𝟙)) * (D lag752 + D lag752)) ∧
    r decimalScale * ((𝟙 + 𝟙 + (𝟙 + 𝟙)) * (D lag752 + D lag752)) < r upper752 :=
  decimal denom_pos decimalScale_pos
    (quadruple (sum_bounds t752.1 t752.1)) (by decide +kernel) (by decide +kernel)

end CNNA.PaperELag.Long
