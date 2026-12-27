import Phase3_0271.ScreenTransport

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.NullScreen
namespace CNNA.PaperEScreen

local notation "F" => TreeR QStar
local notation "V" => R175Coordinates
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "I" => r173RotationInv
local notation "A" => Cliff.addV4
local notation "S" => Cliff.smulV4
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "num" => (TreeR.natR : TreeN → F)

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def side (x : V) : C := (x.y2,x.y3)

def dilate (a : F) (z : C) : C := (a*z.1,a*z.2)

def plusC (z y : C) : C := (z.1+y.1,z.2+y.2)

def segment (v : TreeN → V) : TreeN → V
  | [] => ⟨𝟘,𝟘,𝟘,𝟘⟩
  | _::n => A (segment v n) (v n)

theorem side_planar (z : C) (x : V) : side (planar z x) = M z (side x) := rfl

theorem side_plus (x y : V) : side (A x y) = plusC (side x) (side y) := rfl

theorem dilate_norm (a : F) (x : C) : D (dilate a x) = (a*a)*D x := by
  dsimp only [r173RotationNorm,dilate]
  rw [left_distrib,mul_mul_mul_comm a x.1,mul_mul_mul_comm a x.2]

theorem dilate_plus (a : F) (x y : C) :
    dilate a (plusC x y) = plusC (dilate a x) (dilate a y) := by
  apply Prod.ext <;> simp only [dilate,plusC,left_distrib]

private theorem factor (z q y : C) :
    plusC (dilate z.2 (M q y)) (dilate q.2 (M (I z) y)) = dilate (M z q).2 y := by
  let c := PE.var o
  let d := PE.var u
  let a := PE.var TreeN.two
  let b := PE.var (s TreeN.two)
  let x := PE.var (s (s TreeN.two))
  let t := PE.var (s (s (s TreeN.two)))
  let e := lookup [z.1,z.2,q.1,q.2,y.1,y.2]
  apply Prod.ext
  · exact polyCheck_sound e (show polyCheck
      (d*(a*x + -(b*t)) + b*(c*x + -(-d*t))) ((d*a+c*b)*x) = true from by decide +kernel)
  · exact polyCheck_sound e (show polyCheck
      (d*(b*x+a*t) + b*(-d*x+c*t)) ((d*a+c*b)*t) = true from by decide +kernel)

private theorem power_step (z q y : C) :
    M (M z z) (M q (M q y)) = M (M z q) (M (M z q) y) := by
  rw [← r173Rotation_mul_assoc q q,← r173Rotation_mul_assoc (M z z),
    ← r173Rotation_mul_assoc (M z q) (M z q),square_comp]

private theorem unwind (z q y : C) (hz : r173RotationUnit z) :
    M (I z) (M (M z q) y) = M q y := by
  rw [r173Rotation_mul_assoc z q y,← r173Rotation_mul_assoc,
    r173Rotation_mul_comm (I z) z,r173Rotation_mul_inv z hz,
    r173Rotation_mul_comm,r173Rotation_mul_one]

variable (z : C) (p : TreeN → C)
  (h0 : p o = r173RotationOne) (hs : ∀ n, p (s n) = M z (p n))
  (hz : r173RotationUnit z)
  (v : TreeN → V) (hv : ∀ n, v (s n) = planar (M z z) (v n))

include h0 hs hv in
theorem side_orbit (n : TreeN) :
    side (v n) = M (p n) (M (p n) (side (v o))) := by
  induction n with
  | nil =>
    change side (v o) = M (p o) (M (p o) (side (v o)))
    rw [h0,r173Rotation_mul_comm r173RotationOne (side _),r173Rotation_mul_one,
      r173Rotation_mul_comm,r173Rotation_mul_one]
  | cons d n ih =>
    cases d
    change side (v (s n)) = M (p (s n)) (M (p (s n)) (side (v o)))
    rw [hv,side_planar,ih,hs,power_step]

include h0 hs hz hv in
theorem side_sum (n : TreeN) :
    dilate z.2 (side (segment v n)) =
      dilate (p n).2 (M (I z) (M (p n) (side (v o)))) := by
  induction n with
  | nil =>
    change dilate z.2 (𝟘,𝟘) = dilate (p o).2 (M (I z) (M (p o) (side (v o))))
    rw [h0]
    apply Prod.ext <;> simp only [dilate,r173RotationOne,mul_zero,zero_mul]
  | cons d n ih =>
    cases d
    change dilate z.2 (side (A (segment v n) (v n))) =
      dilate (p (s n)).2 (M (I z) (M (p (s n)) (side (v o))))
    rw [side_plus,dilate_plus,hs,unwind _ _ _ hz,ih,side_orbit z p h0 hs v hv n]
    rw [show ∀ x y, plusC x y = plusC y x from fun x y => Prod.ext
      (add_comm x.1 y.1) (add_comm x.2 y.2),factor]

include hv in
theorem held_components (n : TreeN) :
    (v n).y1 = (v o).y1 ∧ (v n).y4 = (v o).y4 := by
  induction n with
  | nil => exact ⟨rfl,rfl⟩
  | cons d n ih =>
    cases d
    change (v (s n)).y1 = (v o).y1 ∧ (v (s n)).y4 = (v o).y4
    rw [hv]
    exact ih

include hv in
theorem segment_components (n : TreeN) (hw : (v o).y4 = 𝟘) :
    (segment v n).y1 = num n * (v o).y1 ∧ (segment v n).y4 = 𝟘 := by
  induction n with
  | nil =>
    have hh : num o = 𝟘 := ofQ_zero
    change (𝟘 : F) = num o * (v o).y1 ∧ (𝟘 : F) = 𝟘
    rw [hh,zero_mul]
    exact ⟨rfl,rfl⟩
  | cons d n ih =>
    cases d
    obtain ⟨ht,hg⟩ := held_components z v hv n
    change (segment v n).y1 + (v n).y1 = num (s n) * (v o).y1 ∧
      (segment v n).y4 + (v n).y4 = 𝟘
    rw [ih.1,ht,ih.2,hg,hw,add_zero,← TreeN.add_one,natR_add,natR_one,right_distrib,one_mul]
    exact ⟨rfl,rfl⟩

theorem space_interval (x : V) (hx : x.y4 = 𝟘) :
    metric x x = x.y1*x.y1 + -D (side x) := by
  rw [formula,hx,mul_zero,neg_zero,add_zero,add_assoc,← neg_add]
  rfl

include h0 hs hz hv in
theorem segment_law (n : TreeN) (hu : r173RotationUnit (p n))
    (hw : (v o).y4 = 𝟘) (hn : metric (v o) (v o) = 𝟘) :
    (z.2*z.2)*metric (segment v n) (segment v n) =
      ((num n*z.2)*(num n*z.2) + -((p n).2*(p n).2))*((v o).y1*(v o).y1) := by
  have h := congrArg r173RotationNorm (side_sum z p h0 hs hz v hv n)
  rw [dilate_norm,dilate_norm,r173Rotation_norm_mul,r173Rotation_inv_unit z hz,
    one_mul,r173Rotation_norm_mul,hu,one_mul] at h
  rw [space_interval _ hw] at hn
  rw [← eq_of_add_neg_eq_zero hn] at h
  obtain ⟨ha,hb⟩ := segment_components z v hv n hw
  rw [space_interval _ hb,ha,left_distrib,mul_neg,h,right_distrib,neg_mul,
    mul_mul_mul_comm (num n) (v o).y1,← mul_assoc,mul_comm (z.2*z.2),
    mul_mul_mul_comm (num n) z.2]

end CNNA.PaperEScreen
