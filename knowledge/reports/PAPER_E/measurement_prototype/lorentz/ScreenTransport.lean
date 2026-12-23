import Phase3_0251.CR270e0dabNullScreen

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

set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def across (z : C) (v : V) : V :=
  let t := M z (v.y3,v.y4)
  ⟨v.y1,v.y2,t.1,t.2⟩

theorem across_comp (u v : C) (x : V) :
    across u (across v x) = across (M u v) x := by
  unfold across
  dsimp only
  rw [r173Rotation_mul_assoc]

theorem across_id (x : V) : across r173RotationOne x = x := by
  unfold across
  dsimp only
  rw [r173Rotation_mul_comm,r173Rotation_mul_one]

def transverse (z : C) (hz : r173RotationUnit z) : Lorentz where
  run := across z
  add := by
    intro x y
    apply Cliff.v4_ext <;> simp only [across,r173RotationMul,Cliff.addV4,left_distrib,neg_add] <;>
      rw [add_add_add_comm]
  scale := by
    intro t x
    apply Cliff.v4_ext <;> simp only [across,r173RotationMul,Cliff.smulV4,left_distrib,mul_neg] <;>
      rw [mul_left_comm z.1 t,mul_left_comm z.2 t]
  preserve := by
    intro x y
    rw [formula,formula x y,← neg_add,← neg_add]
    dsimp only [across,r173RotationMul]
    rw [r173Rotation_dot_identity]
    change _ + -(D z * _) = _
    rw [hz,one_mul]
  back := across (I z)
  left := by
    intro x
    rw [across_comp,r173Rotation_mul_comm,r173Rotation_mul_inv z hz,across_id]
  right := by
    intro x
    rw [across_comp,r173Rotation_mul_inv z hz,across_id]

theorem fixed_ray (z : C) (hz : r173RotationUnit z) :
    (transverse z hz).run ray = ray := by
  change across z ray = _
  apply Cliff.v4_ext <;> simp only [across,r173RotationMul,ray,mul_zero,neg_zero,add_zero]

theorem screen_step (z : C) (hz : r173RotationUnit z) (q : C) :
    move (transverse z hz) ray ray (fixed_ray z hz) (point q) = point (M z q) := rfl

def planar (z : C) (v : V) : V :=
  let q := M z (v.y2,v.y3)
  ⟨v.y1,q.1,q.2,v.y4⟩

def cyclic (x : V) : V := ⟨x.y1,x.y3,x.y4,x.y2⟩

def cycleAxes : Lorentz where
  run := cyclic
  add := by intro x y; rfl
  scale := by intro t x; rfl
  preserve := by
    intro x y
    rw [formula,formula x y]
    dsimp only [cyclic]
    rw [add_assoc,add_assoc,← add_assoc (-(x.y3*y.y3)),add_comm (_ + _) (-(x.y2*y.y2))]
  back := fun x => ⟨x.y1,x.y4,x.y2,x.y3⟩
  left := by intro x; rfl
  right := by intro x; rfl

def inPlane (z : C) (hz : r173RotationUnit z) :=
  cycleAxes.comp ((transverse z hz).comp cycleAxes.inv)

theorem inPlane_run (z : C) (hz : r173RotationUnit z) (v : V) :
    (inPlane z hz).run v = planar z v := rfl

def stokes (a b r : F) : V := ⟨a+b,a + -b,r+r,𝟘⟩

theorem stokes_pair (a b r : F) :
    metric (stokes a b r) (stokes a b r) =
      let d := a*b + -(r*r)
      (d+d)+(d+d) := by
  let i := PE.var TreeN.zero
  let j := PE.var TreeN.one
  let k := PE.var TreeN.two
  let d := i*j + -(k*k)
  rw [formula]
  dsimp only [stokes]
  rw [zero_mul,neg_zero,add_zero]
  exact polyCheck_sound (lookup [a,b,r]) (show polyCheck
    (((i+j)*(i+j) + -((i + -j)*(i + -j))) + -((k+k)*(k+k)))
    ((d+d)+(d+d)) = true from by decide +kernel)

theorem stokes_null (a b r : F) (hr : a*b = r*r) :
    metric (stokes a b r) (stokes a b r) = 𝟘 := by
  rw [stokes_pair,hr,add_neg_cancel]
  change ((𝟘:F)+𝟘)+(𝟘+𝟘)=𝟘
  rw [add_zero,add_zero]

theorem stokes_add (a b r u v w : F) :
    A (stokes a b r) (stokes u v w) = stokes (a+u) (b+v) (r+w) := by
  apply Cliff.v4_ext <;> simp only [stokes,Cliff.addV4,add_zero,neg_add] <;>
    rw [add_add_add_comm]

theorem plus_minus (x y : V) (hx : metric x x = 𝟘) (hy : metric y y = 𝟘) :
    metric (A x (S (-𝟙) y)) (A x (S (-𝟙) y)) = -metric (A x y) (A x y) := by
  have bil (u v : V) :
      metric (A u v) (A u v) =
        (metric u u + metric v u) + (metric u v + metric v v) := by
    rw [additive,symmetric u (A u v),symmetric v (A u v),additive,additive]
  rw [bil,bil x y,hx,hy,homogeneous,symmetric x (S _ _),homogeneous,homogeneous,
    symmetric y (S _ _),homogeneous,hy,symmetric x y,neg_mul,one_mul,mul_zero,mul_zero,
    zero_add,add_zero,zero_add,add_zero,neg_add]

theorem stokes_xy (g : F) (q : C) :
    stokes (g*(q.1*q.1)) (g*(q.2*q.2)) (g*(q.1*q.2)) =
      S g (⟨D q,(M q q).1,(M q q).2,𝟘⟩ : V) := by
  apply Cliff.v4_ext <;>
    simp only [stokes,Cliff.smulV4,r173RotationNorm,r173RotationMul,left_distrib,mul_zero,
      mul_neg,mul_comm q.2 q.1]

theorem square_comp (q z : C) : M (M z q) (M z q) = M (M z z) (M q q) := by
  rw [r173Rotation_mul_assoc,r173Rotation_mul_comm q (M z q),r173Rotation_mul_assoc z q q,
    r173Rotation_mul_assoc z z]

theorem stokes_step (g : F) (q z : C) (hz : r173RotationUnit z) :
    stokes (g*((M z q).1*(M z q).1)) (g*((M z q).2*(M z q).2))
      (g*((M z q).1*(M z q).2)) =
    (inPlane (M z z) (r173Rotation_mul_unit _ _ hz hz)).run
      (stokes (g*(q.1*q.1)) (g*(q.2*q.2)) (g*(q.1*q.2))) := by
  rw [stokes_xy g (M z q),stokes_xy g q,Lorentz.scale,inPlane_run,r173Rotation_norm_mul,
    hz,one_mul,square_comp]
  rfl

end CNNA.PaperEScreen
