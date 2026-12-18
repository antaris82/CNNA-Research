import Phase3_0212.CL106Covariance
import Phase3_0212.CL95ActualSiblingList
-- CL-107 (claim 107026bc2db34afa9a0fa4fce3b7dd2f): accepted candidate file candidates/CL-107/107026bc2db34afa9a0fa4fce3b7dd2f/CL107Window.lean, body verbatim; integrated as native module Phase3_0212.CL107Window; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "F" => TreeR QStar
local notation "Z" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "J" => r173RotationInv
local notation "oneZ" => r173RotationOne
local notation "zeroZ" => ((𝟘,𝟘) : Z)
local notation "S" => c106Add
local notation "P" => r240Powers
local notation "T" => c106Cross

def c107Sum (f : TreeN → Z) : TreeN → Z
    | [] => zeroZ
    | UnitChild.only :: n => S (c107Sum f n) (f n)

theorem c107_mul_zero (z : Z) : M zeroZ z = zeroZ := by
    apply Prod.ext
    · change 𝟘*z.1 + -(𝟘*z.2) = 𝟘
      rw [zero_mul,zero_mul,neg_zero,add_zero]
    · change 𝟘*z.1 + 𝟘*z.2 = 𝟘
      rw [zero_mul,zero_mul,add_zero]

theorem c107_add_zero (z : Z) : S z zeroZ = z := by
    apply Prod.ext
    · exact add_zero z.1
    · exact add_zero z.2

theorem c107_zero_add (z : Z) : S zeroZ z = z := by
    apply Prod.ext
    · exact zero_add z.1
    · exact zero_add z.2

theorem c107_add_assoc (x y z : Z) : S (S x y) z = S x (S y z) := by
    apply Prod.ext
    · exact add_assoc x.1 y.1 z.1
    · exact add_assoc x.2 y.2 z.2

theorem c107_sum_mul (f : TreeN → Z) (n : TreeN) (z : Z) :
    c107Sum (fun j => M (f j) z) n = M (c107Sum f n) z := by
    induction n with
    | nil => exact (c107_mul_zero z).symm
    | cons u n ih =>
      cases u
      change S (c107Sum (fun j => M (f j) z) n) (M (f n) z) =
        M (S (c107Sum f n) (f n)) z
      rw [ih,c106_mul_add_right]

theorem c107_sum_congr (f g : TreeN → Z) (h : ∀ j, f j = g j) (n : TreeN) :
    c107Sum f n = c107Sum g n := by
    induction n with
    | nil => rfl
    | cons u n ih =>
      cases u
      change S (c107Sum f n) (f n) = S (c107Sum g n) (g n)
      rw [ih,h]

theorem c107_relative_power (u v : Z) (n : TreeN) :
    T (P u n) (P v n) = P (T u v) n := by
    induction n with
    | nil =>
      change T oneZ oneZ = oneZ
      exact r173Rotation_mul_inv _ r173Rotation_one_unit
    | cons w n ih =>
      cases w
      change T (M u (P u n)) (M v (P v n)) = M (T u v) (P (T u v) n)
      rw [c106_cross_separate,ih]

def c107Geo (q : Z) (n : TreeN) : Z := c107Sum (P q) n

theorem c107_geometric_balanced (q : Z) (n : TreeN) :
    S (c107Geo q n) (P q n) = S oneZ (M (c107Geo q n) q) := by
    induction n with
    | nil =>
      change S zeroZ oneZ = S oneZ (M zeroZ q)
      rw [c107_zero_add,c107_mul_zero,c107_add_zero]
    | cons u n ih =>
      cases u
      change S (S (c107Geo q n) (P q n)) (M q (P q n)) =
        S oneZ (M (S (c107Geo q n) (P q n)) q)
      rw [c106_mul_add_right,← c107_add_assoc,← ih,r173Rotation_mul_comm q]

def c107MeanCross (u v z w : Z) (n : TreeN) (d : F) : Z :=
    M ((d,𝟘) : Z) (c107Sum (fun j => T (M (P u j) z) (M (P v j) w)) n)

def c107Factor (q : Z) (n : TreeN) (d : F) : Z :=
    M ((d,𝟘) : Z) (c107Geo q n)

theorem c107_window_factor (u v z w : Z) (n : TreeN) (d : F) :
    c107MeanCross u v z w n d = M (c107Factor (T u v) n d) (T z w) := by
    unfold c107MeanCross c107Factor
    have h : ∀ j, T (M (P u j) z) (M (P v j) w) = M (P (T u v) j) (T z w) := by
      intro j
      rw [c106_cross_separate,c107_relative_power]
    rw [c107_sum_congr _ _ h,c107_sum_mul,r173Rotation_mul_assoc]
    rfl

theorem c107_window_diagonal (u z : Z) (hu : r173RotationUnit u) (n : TreeN) :
    D (M (P u n) z) = D z := by
    rw [r173Rotation_norm_mul,show D (P u n) = 𝟙 from c106_power_unit u hu n,one_mul]

theorem c107_window_determinant (u v z w : Z) (n : TreeN) (d : F) :
    D z*D w + -(D (c107MeanCross u v z w n d)) =
      (D z*D w)*(𝟙 + -(D (c107Factor (T u v) n d))) := by
    rw [c107_window_factor,r173Rotation_norm_mul,c106_cross_norm,left_distrib,mul_one,mul_neg,
        mul_comm (D z*D w) (D (c107Factor (T u v) n d))]

theorem c107_characteristic_square (a b k e : F) :
    ((e+e) + -(a+b))*((e+e) + -(a+b)) +
      -((a+ -b)*(a+ -b)+(k+k+k+k)) =
    (𝟙+𝟙+𝟙+𝟙)*(e*e+ -((a+b)*e)+(a*b+ -k)) := by
    let x := PE.var TreeN.zero
    let y := PE.var TreeN.one
    let z := PE.var TreeN.two
    let t := PE.var (TreeN.succ TreeN.two)
    have h : polyCheck
      (((t+t) + -(x+y))*((t+t) + -(x+y)) + -((x+ -y)*(x+ -y)+(z+z+z+z)))
      ((PE.one+PE.one+PE.one+PE.one)*(t*t+ -((x+y)*t)+(x*y+ -z))) = true := by
        decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,k,e]) h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.c107_geometric_balanced
#print axioms LocalStar.Rootless.c107_relative_power
#print axioms LocalStar.Rootless.c107_window_factor
#print axioms LocalStar.Rootless.c107_window_diagonal
#print axioms LocalStar.Rootless.c107_window_determinant
#print axioms LocalStar.Rootless.c107_characteristic_square
