import Phase3_0264.LoadedContact

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ContactTreeN (turn denominator recip recip_spec)

namespace CNNA.SmallTurns

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul

def point (k j : TreeN) : QStar := natCast j * eps k

def divisor (k j : TreeN) : QStar := 𝟙 + point k j * point k (s j)

def path (k j : TreeN) : F := ofQ (point k j)

def step (k j : TreeN) : F := ofQ (eps (K := QStar) k * inv (divisor k j))

theorem path_zero (k : TreeN) : path k o = 𝟘 := by
    change ofQ ((𝟘 : QStar)*eps k) = _
    rw [zero_mul,ofQ_zero]

theorem path_end (k : TreeN) : path k (twoPow k) = 𝟙 := by
    unfold path point
    rw [natCast_twoPow_mul_eps,ofQ_one]

theorem point_succ (k j : TreeN) : point k (s j) = point k j + eps k := by
    change (𝟙 + natCast (K := QStar) j)*eps k = natCast j * eps k + eps k
    rw [right_distrib,one_mul,add_comm]

theorem divisor_lower (k j : TreeN) : 𝟙 ≤ divisor k j := by
    have hu (i : TreeN) : 𝟘 ≤ point k i :=
        TOField.mul_nonneg (natCast_nonneg i) (eps_nonneg k)
    exact TOField.le_add_of_nonneg_right (TOField.mul_nonneg (hu j) (hu (s j)))

theorem divisor_pos (k j : TreeN) : 𝟘 < divisor k j :=
    TOField.lt_of_lt_of_le TOField.zero_lt_one (divisor_lower k j)

theorem cost (k j : TreeN) : step k j * step k j ≤ ofQ (eps (K := QStar) k * eps k) := by
    have hd := TOField.inv_le_inv TOField.zero_lt_one (divisor_lower k j)
    rw [TOField.inv_one] at hd
    have hu := TOField.mul_le_mul_of_nonneg_left (eps_nonneg k) hd
    rw [mul_one] at hu
    have hn := TOField.mul_nonneg (eps_nonneg k) (TOField.le_of_lt (TOField.inv_pos (divisor_pos k j)))
    unfold step
    rw [← ofQ_mul]
    exact TreeR.ofQ_le_ofQ (TOField.mul_le_mul hn hu hn hu)

private def ray (x : F) : C := (𝟙,x)

private def real (x : F) : C := (x,𝟘)

private theorem inverse_ray (x : F) :
        M (ray (-x)) (M (ray x) (real (recip x))) = r173RotationOne := by
    have h : M (ray (-x)) (ray x) = real (denominator x) := by
        unfold r173RotationMul ray real denominator
        rw [one_mul,neg_mul,neg_neg,mul_one,one_mul,neg_add_cancel]
    rw [← r173Rotation_mul_assoc,h]
    unfold r173RotationMul real r173RotationOne
    rw [recip_spec,zero_mul,neg_zero,add_zero,zero_mul,mul_zero,zero_add]

private theorem cancel_ray (x : F) (z w : C) (h : M z (ray (-x)) = M w (ray (-x))) :
        z = w := by
    have hh := congrArg (fun u => M u (M (ray x) (real (recip x)))) h
    change M (M z (ray (-x))) _ = M (M w (ray (-x))) _ at hh
    rwa [r173Rotation_mul_assoc,r173Rotation_mul_assoc w,inverse_ray,
        r173Rotation_mul_one,r173Rotation_mul_one] at hh

private theorem turn_ray (x : F) : M (turn x) (ray (-x)) = ray x := by
    have h : turn x = M (ray x) (M (ray x) (real (recip x))) := by
        rw [← r173Rotation_mul_assoc]
        unfold turn r173RotationMul ray real
        rw [one_mul,mul_one,one_mul,mul_zero,neg_zero,add_zero,mul_zero,add_zero]
    rw [h,r173Rotation_mul_assoc,r173Rotation_mul_comm _ (ray (-x)),inverse_ray,
        r173Rotation_mul_one]

private theorem ray_mul (z x y : F) (h : z+x = (𝟙 + -(z*x))*y) :
        M (ray z) (ray x) = M (real (𝟙 + -(z*x))) (ray y) := by
    unfold r173RotationMul ray real
    rw [one_mul,mul_one,one_mul,mul_one,zero_mul,neg_zero,add_zero,zero_mul,zero_add,h]

private theorem turn_add (z x y : F) (h : z+x = (𝟙 + -(z*x))*y) :
        M (turn z) (turn x) = turn y := by
    have hn : -z + -x = (𝟙 + -((-z)*(-x)))*(-y) := by
        rw [← neg_add,h,neg_mul_neg,mul_neg]
    apply cancel_ray x
    apply cancel_ray z
    rw [r173Rotation_mul_assoc (turn z) (turn x),turn_ray,
        r173Rotation_mul_assoc (turn z) (ray x),r173Rotation_mul_comm (ray x) (ray (-z)),
        ← r173Rotation_mul_assoc (turn z),turn_ray,ray_mul z x y h,
        r173Rotation_mul_assoc (turn y),r173Rotation_mul_comm (ray (-x)) (ray (-z)),
        ray_mul (-z) (-x) (-y) hn,neg_mul_neg,← r173Rotation_mul_assoc (turn y),
        r173Rotation_mul_comm (turn y),r173Rotation_mul_assoc,turn_ray]

theorem advance (k j : TreeN) :
        M (turn (step k j)) (turn (path k j)) = turn (path k (s j)) := by
    have hu : step k j * (𝟙 + path k j * path k (s j)) = ofQ (eps (K := QStar) k) := by
        have hd : 𝟙 + path k j * path k (s j) = ofQ (divisor k j) := by
            unfold path divisor
            rw [ofQ_add,ofQ_one,ofQ_mul]
        rw [hd,step,← ofQ_mul,mul_assoc,inv_mul_cancel' (LocalStar.ne_zero_of_pos (divisor_pos k j)),
            mul_one]
    have hv : path k (s j) = path k j + ofQ (eps (K := QStar) k) := by
        unfold path
        rw [point_succ,ofQ_add]
    apply turn_add
    have h : path k (s j) = (step k j + path k j) + step k j * path k j * path k (s j) := by
        rw [← hu] at hv
        rw [left_distrib,mul_one,← mul_assoc,← add_assoc,add_comm (path k j)] at hv
        exact hv
    rw [right_distrib,one_mul,neg_mul]
    exact (show (step k j + path k j) =
        path k (s j) + -(step k j * path k j * path k (s j)) by
        have hh := congrArg (fun z : F => z + -(step k j * path k j * path k (s j))) h
        rw [add_assoc,add_neg_cancel,add_zero] at hh
        exact hh.symm)

end CNNA.SmallTurns
