import NativeMixBasis

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeMixScaledOrbit
open ConjugateCompiler NativeMixOrbit NativeMixTurn NativeMixBasis

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "M" => ffOutletRankReflection
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "t" => omegaRealTwo

def scaled (p : N) (b f : H p) (beta r : F) (z' : r173RotationCoord) : H p :=
    plane p b f beta z'.1 (r*z'.2)

def phase (beta r : F) : r173RotationCoord := (aa beta,r*kk beta)

theorem double_scaled (p : N) (b f : H p) (beta r : F) (w : r173RotationCoord)
    (hb : B p b b = 𝟙) (hf : B p f f = 𝟙) (hbf : B p b f = beta)
    (hr : r*r = mass beta) :
    turn p b f (turn p b f (scaled p b f beta r w)) =
       scaled p b f beta r (r173RotationMul (phase beta r) w) := by
    unfold scaled phase r173RotationMul
    rw [double_plane p b f beta _ _ hb hf hbf]
    congr 1
    · rw [mul_left_comm (kk beta) r,← mul_assoc]
    · rw [← hr,left_distrib]
      change (r*r)*kk beta*w.1 + aa beta*(r*w.2) =
        r*((r*kk beta)*w.1)+r*(aa beta*w.2)
      rw [mul_assoc r r,mul_assoc r (r*kk beta),mul_left_comm (aa beta) r]

theorem power_scaled (p : N) (g h : Mark) (beta r : F) (w : r173RotationCoord)
    (he : B p (normal p g) (normal p h) = beta) (hr : r*r = mass beta) (n : TreeN) :
    program p (repeats g h n) (scaled p (normal p g) (normal p h) beta r w) =
      scaled p (normal p g) (normal p h) beta r
        (r173RotationMul (r240Powers (phase beta r) n) w) := by
    induction n with
    | nil =>
      change scaled p _ _ beta r w = scaled p _ _ beta r (r173RotationMul r173RotationOne w)
      rw [r173Rotation_mul_comm,r173Rotation_mul_one]
    | cons i n ih =>
      cases i
      change program p (appL (twice g h) (repeats g h n)) _ = _
      rw [program_append,twice_actual,ih,double_scaled p _ _ beta r _ (normal_unit p g) (normal_unit p h) he hr]
      change scaled p _ _ beta r (r173RotationMul (phase beta r) (r173RotationMul (r240Powers (phase beta r) n) w)) =
        scaled p _ _ beta r (r173RotationMul (r240Powers (phase beta r) (s n)) w)
      rw [r240_power_succ,r173Rotation_mul_assoc]

theorem power_lift (beta : QStar) (r : F) (hr : r*r = mass (ofQ beta)) (n : TreeN) :
    r240Powers (phase (ofQ beta) r) n =
      RationalQuarterLift.lift (r*kk (ofQ beta)) (RationalQuarterCrossing.orbit (cosine beta) n (𝟙,𝟘)) := by
    rw [RationalQuarterLift.lift_orbit _ _ (sine_square beta r hr)]
    have he : phase (ofQ beta) r = (ofQ (cosine beta),r*kk (ofQ beta)) := by
      unfold phase
      rw [cosine_lift]
    rw [he]
    rfl

theorem flip_scaled (p : N) (g h : Mark) (beta r : F) (w : r173RotationCoord)
    (he : B p (normal p g) (normal p h) = beta) :
    ideal p h (scaled p (normal p g) (normal p h) beta r w) =
      scaled p (normal p g) (normal p h) beta r (r173RotationInv w) := by
    rw [ideal_rank]
    change M p t (normal p h) (scaled p (normal p g) (normal p h) beta r w) = _
    unfold scaled r173RotationInv
    rw [f_flip p _ _ _ _ _ (normal_unit p h) he,mul_neg]

def reversed (g h : Mark) (n : TreeN) : List Mark := h :: appL (repeats g h n) [h]

theorem rev_scaled (p : N) (g h : Mark) (beta r : F) (w : r173RotationCoord)
    (he : B p (normal p g) (normal p h) = beta) (hr : r*r = mass beta) (n : TreeN) :
    program p (reversed g h n) (scaled p (normal p g) (normal p h) beta r w) =
      scaled p (normal p g) (normal p h) beta r
        (r173RotationMul (r173RotationInv (r240Powers (phase beta r) n)) w) := by
    unfold reversed
    change ideal p h (program p (appL (repeats g h n) [h]) _) = _
    rw [program_append]
    change ideal p h (program p (repeats g h n)
      (ideal p h (scaled p (normal p g) (normal p h) beta r w))) = _
    rw [flip_scaled p g h beta r w he,power_scaled p g h beta r _ he hr n,flip_scaled p g h beta r _ he]
    have hh (q w : r173RotationCoord) :
        r173RotationInv (r173RotationMul q (r173RotationInv w)) = r173RotationMul (r173RotationInv q) w := by
      apply Prod.ext
      · change q.1*w.1 + -(q.2*(-w.2)) = q.1*w.1 + -((-q.2)*w.2)
        rw [mul_neg,neg_mul]
      · change -(q.2*w.1+q.1*(-w.2)) = (-q.2)*w.1+q.1*w.2
        rw [neg_add,neg_mul,mul_neg,neg_neg]
    rw [hh]

end LocalStar.Rootless.NativeMixScaledOrbit
