import Rootless_Global.G615HaarPolarFrameTransport
import TreeAnalysis.ApartnessStrength

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "Node" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "ad" => omegaHaarCompletion_add
local notation "sc" => omegaHaarCompletion_scale
local notation "fr" => r169Frame

def p3tbHeldMark (g : Node) (r s : H g) (c : TreeR QStar) : H g := fr g r s c 𝟙

def p3tbBypass (g : Node) (r s : H g) (c : TreeR QStar) : H g := fr g r s (-𝟙) c

theorem p3tb_marks_orthogonal (g : Node) (r s : H g) (c : TreeR QStar)
    (hr : ip g r r = 𝟙) (hs : ip g s s = 𝟙) (hrs : ip g s r = 𝟘) :
    ip g (p3tbHeldMark g r s c) (p3tbBypass g r s c) = 𝟘 := by
  unfold p3tbHeldMark p3tbBypass
  rw [r169Frame_pair g r s _ _ hr hs hrs, one_mul, one_mul, one_mul,
    mul_neg, mul_one, neg_add_cancel]

theorem p3tb_held_mark_norm (g : Node) (r s : H g) (c : TreeR QStar)
    (hr : ip g r r = 𝟙) (hs : ip g s s = 𝟙) (hrs : ip g s r = 𝟘) :
    ip g (p3tbHeldMark g r s c) (p3tbHeldMark g r s c) = c*c+𝟙 := by
  unfold p3tbHeldMark
  rw [r169Frame_pair g r s _ _ hr hs hrs, one_mul, one_mul, one_mul]

theorem p3tb_bypass_norm (g : Node) (r s : H g) (c : TreeR QStar)
    (hr : ip g r r = 𝟙) (hs : ip g s s = 𝟙) (hrs : ip g s r = 𝟘) :
    ip g (p3tbBypass g r s c) (p3tbBypass g r s c) = c*c+𝟙 := by
  unfold p3tbBypass
  rw [r169Frame_pair g r s _ _ hr hs hrs, one_mul, one_mul, neg_mul_neg, one_mul, add_comm]

theorem p3tb_frame_scale (g : Node) (r s : H g) (a b k : TreeR QStar) :
    sc g k (fr g r s a b) = fr g r s (k*a) (k*b) := by
  unfold r169Frame
  rw [omegaHaarCompletion_scale_add, omegaHaarCompletion_scale_mul,
    omegaHaarCompletion_scale_mul]

theorem p3tb_linear_frame (g : Node) (L : H g → H g) (r s : H g) (a b : TreeR QStar)
    (la : ∀ x y, L (ad g x y) = ad g (L x) (L y))
    (ls : ∀ k x, L (sc g k x) = sc g k (L x)) :
    L (fr g r s a b) = fr g (L r) (L s) a b := by
  unfold r169Frame
  rw [la, ls, ls]

theorem p3tb_double_step_held (g : Node) (L : H g → H g) (h r s : H g) (c d : TreeR QStar)
    (la : ∀ x y, L (ad g x y) = ad g (L x) (L y))
    (ls : ∀ k x, L (sc g k x) = sc g k (L x))
    (lh : L h = fr g h r c d) (lr : L r = s) :
    L (L h) = fr g h (p3tbHeldMark g r s c) (c*c) d := by
  rw [lh]
  rw [p3tb_linear_frame g L h r c d la ls, lh, lr]
  unfold p3tbHeldMark
  change ad g (sc g c (fr g h r c d)) (sc g d s) =
    ad g (sc g (c*c) h) (sc g d (fr g r s c 𝟙))
  rw [p3tb_frame_scale, p3tb_frame_scale]
  unfold r169Frame
  rw [omegaHaarCompletion_add_assoc, mul_one, mul_comm c d]

theorem p3tb_double_step_bypass (g : Node) (L : H g → H g) (h i j r s : H g) (c d : TreeR QStar)
    (la : ∀ x y, L (ad g x y) = ad g (L x) (L y))
    (ls : ∀ k x, L (sc g k x) = sc g k (L x))
    (lh : L h = fr g h r c d) (li : L i = fr g h r (-d) c) (lj : L j = i) (lr : L r = s)
    (hu : d*d+c*c = 𝟙) :
    L (L (fr g i j 𝟙 (-c))) = p3tbBypass g r s c := by
  rw [p3tb_linear_frame g L i j 𝟙 (-c) la ls, li, lj,
    p3tb_linear_frame g L (fr g h r (-d) c) i 𝟙 (-c) la ls,
    p3tb_linear_frame g L h r (-d) c la ls, lh, lr, li]
  unfold p3tbBypass
  change ad g (sc g 𝟙 (fr g (fr g h r c d) s (-d) c)) (sc g (-c) (fr g h r (-d) c)) = _
  rw [omegaHaarCompletion_scale_one, p3tb_frame_scale]
  change ad g (ad g (sc g (-d) (fr g h r c d)) (sc g c s))
    (fr g h r ((-c)*(-d)) ((-c)*c)) = _
  rw [p3tb_frame_scale]
  unfold r169Frame
  rw [omegaHaarCompletion_add_comm g
    (ad g (sc g ((-d)*c) h) (sc g ((-d)*d) r)) (sc g c s),
    omegaHaarCompletion_add_assoc,
    omegaHaarCompletion_add_assoc,
    ← omegaHaarCompletion_add_assoc g (sc g ((-d)*d) r),
    omegaHaarCompletion_add_comm g (sc g ((-d)*d) r) (sc g ((-c)*(-d)) h),
    omegaHaarCompletion_add_assoc g (sc g ((-c)*(-d)) h),
    ← omegaHaarCompletion_add_assoc g (sc g ((-d)*c) h),
    ← omegaHaarCompletion_scale_add_scalar g h,
    ← omegaHaarCompletion_scale_add_scalar g r,
    neg_mul_neg, neg_mul, mul_comm d c, neg_add_cancel, omegaHaarCompletion_scale_zero,
    omegaHaarCompletion_zero_add, neg_mul, neg_mul, ← neg_add, hu,
    omegaHaarCompletion_add_comm]


theorem p3tb_bypass_first_held (g : Node) (L : H g → H g) (h i j r : H g) (c d : TreeR QStar)
    (la : ∀ x y, L (ad g x y) = ad g (L x) (L y))
    (ls : ∀ k x, L (sc g k x) = sc g k (L x))
    (li : L i = fr g h r (-d) c) (lj : L j = i)
    (hh : ip g h h = 𝟙) (hr : ip g h r = 𝟘) (hi : ip g h i = 𝟘) :
    ip g h (L (fr g i j 𝟙 (-c))) = -d := by
  rw [p3tb_linear_frame g L i j 𝟙 (-c) la ls, li, lj,
    r169Frame_pair_right, r169Frame_pair_right, hh, hr, hi, mul_one, mul_zero,
    mul_zero, add_zero, one_mul, add_zero]

theorem p3tb_bypass_endpoint_dark (g : Node) (h r s : H g) (c : TreeR QStar)
    (hr : ip g h r = 𝟘) (hs : ip g h s = 𝟘) :
    ip g h (p3tbBypass g r s c) = 𝟘 := by
  unfold p3tbBypass
  rw [r169Frame_pair_right, hr, hs, mul_zero, zero_add, mul_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3tb_marks_orthogonal
#print axioms LocalStar.Rootless.p3tb_held_mark_norm
#print axioms LocalStar.Rootless.p3tb_bypass_norm
#print axioms LocalStar.Rootless.p3tb_frame_scale
#print axioms LocalStar.Rootless.p3tb_linear_frame
#print axioms LocalStar.Rootless.p3tb_double_step_held
#print axioms LocalStar.Rootless.p3tb_double_step_bypass

#print axioms LocalStar.Rootless.p3tb_bypass_first_held
#print axioms LocalStar.Rootless.p3tb_bypass_endpoint_dark
