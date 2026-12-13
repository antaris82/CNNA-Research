import Phase3_0104.BinaryAtoms
import LocalStar.PolyIdentity
import Rootless_Global.G598HaarHalfAnglePlane

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "W" => R248Word TreeN.zero

def p3rgProfile (a : OmegaHaarAnchorIndex) (w : W) : H := P a (p3daBinaryMode g w)

theorem p3rg_profile_pair (a : OmegaHaarAnchorIndex) (u v : W) :
    B (p3rgProfile g a u) (p3rgProfile g a v) =
      B (p3daBinaryMode g u) (p3rgProfile g a v) := by
  unfold p3rgProfile
  rw [omegaHaarCompletion_reminimize_selfAdjoint, omegaHaarCompletion_reminimize_idem]

theorem p3rg_shell_sandwich (a : OmegaHaarAnchorIndex) (w : W) (x : H) :
    P a (cnnaBinaryShell g w (P a x)) =
      S (B x (p3rgProfile g a w)) (p3rgProfile g a w) := by
  unfold p3rgProfile
  rw [cnna_binary_shell_rank_one, omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_selfAdjoint]

def p3rgProfileLine (a : OmegaHaarAnchorIndex) (w : W) (k : TreeR QStar) (x : H) : H :=
  S k (P a (cnnaBinaryShell g w (P a x)))

theorem p3rg_profile_line_pair (a : OmegaHaarAnchorIndex) (w : W) (k : TreeR QStar) (x y : H) :
    B (p3rgProfileLine g a w k x) y = B x (p3rgProfileLine g a w k y) := by
  unfold p3rgProfileLine
  rw [p3rg_shell_sandwich g a w x, p3rg_shell_sandwich g a w y,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm g (p3rgProfile g a w) y, mul_comm (B x (p3rgProfile g a w))]

theorem p3rg_profile_line_idem (a : OmegaHaarAnchorIndex) (w : W) (k : TreeR QStar)
    (hk : k * B (p3rgProfile g a w) (p3rgProfile g a w) = 𝟙) (x : H) :
    p3rgProfileLine g a w k (p3rgProfileLine g a w k x) = p3rgProfileLine g a w k x := by
  unfold p3rgProfileLine
  rw [p3rg_shell_sandwich g a w x, p3rg_shell_sandwich g a w,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_left,
    mul_comm (B x (p3rgProfile g a w)), ← mul_assoc, hk, one_mul]

theorem p3rg_unselected_read (E F : R165Endo g) (hf : R165SelfAdjoint g F) (x y : H)
    (hy : F y = omegaHaarCompletion_zero g) (hyx : B y x = 𝟘) :
    B y (omegaHaarCompletion_neg g
      (r165ProjectorReflection g F (r165ProjectorReflection g E x))) =
      omegaRealTwo * B y (E x) := by
  have hr (z : H) : B y (r165ProjectorReflection g F z) = -B y z := by
    unfold r165ProjectorReflection
    rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
      ← hf y z, hy, omegaHaarCompletion_pair_zero_left, mul_zero, zero_add]
  rw [omegaHaarCompletion_pair_neg_right, hr, neg_neg]
  unfold r165ProjectorReflection
  rw [omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_scale_right,
    hyx, neg_zero, add_zero]

end

private def r : PE := PE.var TreeN.zero
private def n : PE := PE.var TreeN.one
private def t : PE := PE.var TreeN.two
private def b : PE := PE.one + -r

private theorem neutralCert :
    polyCheck (r + b*n + -(r*b*(n+PE.one))) (r*r + b*b*n) = true := by
  decide +kernel

private theorem reverseCert :
    polyCheck (r + b*n + -(r*b*(n + -PE.one))) (r + r*b + b*b*n) = true := by
  decide +kernel

private theorem circularCert :
    polyCheck
      (r*(PE.one + -t) + b*(n + -(t*n*n)) +
        -(r*b*(n+PE.one + -(t*(n+PE.one)*(n+PE.one)))))
      (r*r + b*b*n + -(t*(b*n + -r)*(b*n + -r))) = true := by
  decide +kernel

theorem p3rg_cross_forward (r n : QStar) :
    let b := 𝟙 + -r
    r + b*n + -(r*b*(n+𝟙)) = r*r + b*b*n :=
  polyCheck_sound (lookup [r,n]) neutralCert

theorem p3rg_cross_backward (r n : QStar) :
    let b := 𝟙 + -r
    r + b*n + -(r*b*(n + -𝟙)) = r + r*b + b*b*n :=
  polyCheck_sound (lookup [r,n]) reverseCert

theorem p3rg_cross_periodized (r n t : QStar) :
    let b := 𝟙 + -r
    r*(𝟙 + -t) + b*(n + -(t*n*n)) + -(r*b*(n+𝟙 + -(t*(n+𝟙)*(n+𝟙)))) =
      r*r + b*b*n + -(t*(b*n + -r)*(b*n + -r)) :=
  polyCheck_sound (lookup [r,n,t]) circularCert

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3rg_profile_pair
#print axioms LocalStar.Rootless.p3rg_shell_sandwich
#print axioms LocalStar.Rootless.p3rg_profile_line_pair
#print axioms LocalStar.Rootless.p3rg_profile_line_idem
#print axioms LocalStar.Rootless.p3rg_unselected_read
#print axioms LocalStar.Rootless.p3rg_cross_forward
#print axioms LocalStar.Rootless.p3rg_cross_backward
#print axioms LocalStar.Rootless.p3rg_cross_periodized
#print axioms LocalStar.Rootless.p3rgProfile
#print axioms LocalStar.Rootless.p3rgProfileLine
