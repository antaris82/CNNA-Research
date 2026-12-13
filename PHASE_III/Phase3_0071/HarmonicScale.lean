import Phase3_0070.ShiftIncidence
import LocalStar.WiredBase
import Phase3_0071.ShiftMultiplicity
import LocalStar.PolyIdentity

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "V" => P3hPairSpace o b x ρ
local notation "c" => p3iPairCoefficient o b x ρ
local notation "F" => p3bsSingleShift o b x ρ
local notation "G" => p3bsSingleBack o b x ρ
local notation "E" => p3hPairE o b x ρ
local notation "sc" => p3hPairScale o b x ρ
local notation "ad" => p3hPairAdd o b x ρ
local notation "Z" => p3hPairZero o b x ρ

theorem p3bu_harmonic_coefficient (r : TreeR QStar) (A : V) (h : G A = sc r A) :
    ∀ n : TreeN, c A n = LocalStar.Wired.pw r n * c A TreeN.zero := by
  intro n
  induction n with
  | nil => change c A TreeN.zero = 𝟙 * c A TreeN.zero; rw [one_mul]
  | cons z n ih =>
    cases z
    change c A (TreeN.succ n) = r * LocalStar.Wired.pw r n * c A TreeN.zero
    rw [← p3bt_single_back_succ,h,p3i_coeff_scale,ih,mul_assoc]

theorem p3bu_harmonic_line (r : TreeR QStar) (A H : V) (hA : G A = sc r A) (hH : G H = sc r H)
    (h0 : c H TreeN.zero = 𝟙) : A = sc (c A TreeN.zero) H := by
  apply p3h_pair_coefficient_ext o b x ρ
  intro i
  change c A i = c (sc (c A TreeN.zero) H) i
  rw [p3i_coeff_scale,p3bu_harmonic_coefficient o b x ρ r A hA i,
    p3bu_harmonic_coefficient o b x ρ r H hH i,h0,mul_one,mul_comm]

theorem p3bu_skew_diagonal (L : V → V) (hL : ∀ A Y, E (L A) Y = -E A (L Y)) (A : V) : E (L A) A = 𝟘 := by
  apply r166Real_eq_neg_zero
  calc
    E (L A) A = -E A (L A) := hL A A
    _ = -E (L A) A := congrArg (fun t : TreeR QStar => -t) (p3m_pair_symm o b x ρ A (L A))

theorem p3bu_skew_scalar_line (L : V → V) (hL : ∀ A Y, E (L A) Y = -E A (L Y))
    (H : V) (s t : TreeR QStar) : E (L (sc s H)) (sc t H) = 𝟘 := by
  rw [p3h_pair_E_scale_right,hL (sc s H) H,p3m_pair_scale_left,
    p3m_pair_symm o b x ρ H (L H),p3bu_skew_diagonal o b x ρ L hL H,mul_zero,neg_zero,mul_zero]

theorem p3bu_harmonic_skew_zero (r : TreeR QStar) (L : V → V)
    (hL : ∀ A Y, E (L A) Y = -E A (L Y)) (H A Y : V)
    (hH : G H = sc r H) (h0 : c H TreeN.zero = 𝟙)
    (hA : G A = sc r A) (hY : G Y = sc r Y) : E (L A) Y = 𝟘 := by
  calc
    E (L A) Y = E (L (sc (c A TreeN.zero) H)) Y :=
      congrArg (fun X => E (L X) Y) (p3bu_harmonic_line o b x ρ r A H hA hH h0)
    _ = E (L (sc (c A TreeN.zero) H)) (sc (c Y TreeN.zero) H) :=
      congrArg (E (L (sc (c A TreeN.zero) H))) (p3bu_harmonic_line o b x ρ r Y H hY hH h0)
    _ = 𝟘 := p3bu_skew_scalar_line o b x ρ L hL H _ _

def p3buScaleCompanion (r : TreeR QStar) (H : V) : V := ad (F H) (sc (-r) H)

local notation "K" => p3buScaleCompanion o b x ρ

theorem p3bu_harmonic_shift_pair (r : TreeR QStar) (H Y : V) (hY : G Y = sc r Y) :
    E (F H) Y = r * E H Y := by
  rw [p3bt_single_shift_adjoint,hY,p3h_pair_E_scale_right]

theorem p3bu_companion_orthogonal (r : TreeR QStar) (H Y : V) (hY : G Y = sc r Y) :
    E (K r H) Y = 𝟘 := by
  unfold p3buScaleCompanion
  rw [p3z_pair_add_left,p3m_pair_scale_left,p3bu_harmonic_shift_pair o b x ρ r H Y hY,neg_mul,add_neg_cancel]

theorem p3bu_companion_energy (r : TreeR QStar) (H : V) (h : G H = sc r H) :
    E (K r H) (K r H) = (𝟙 + -(r*r)) * E H H := by
  calc
    E (K r H) (K r H) = E (F H) (K r H) + (-r) * E H (K r H) := by
      change E (ad (F H) (sc (-r) H)) (K r H) = _
      rw [p3z_pair_add_left,p3m_pair_scale_left]
    _ = E (F H) (K r H) := by
      rw [p3m_pair_symm o b x ρ H (K r H),p3bu_companion_orthogonal o b x ρ r H H h,mul_zero,add_zero]
    _ = E H H + (-r)*(r*E H H) := by
      unfold p3buScaleCompanion
      rw [p3h_pair_E_add_right,p3h_pair_E_scale_right,p3bs_single_shift_pair,p3bu_harmonic_shift_pair o b x ρ r H H h]
    _ = (𝟙 + -(r*r)) * E H H := by
      rw [right_distrib,one_mul,← mul_assoc (-r) r (E H H),neg_mul]

private theorem blaschke_gram_cert : polyCheck
    ((PE.var TreeN.one + (-PE.var TreeN.zero)*PE.var TreeN.two) +
      (-PE.var TreeN.zero)*(PE.var (TreeN.succ TreeN.two) + (-PE.var TreeN.zero)*PE.var TreeN.one))
    ((PE.var TreeN.one + (-PE.var TreeN.zero)*PE.var (TreeN.succ TreeN.two)) +
      (-PE.var TreeN.zero)*(PE.var TreeN.two + (-PE.var TreeN.zero)*PE.var TreeN.one)) = true := by decide +kernel

theorem p3bu_blaschke_gram (r : TreeR QStar) (A Y : V) :
    E (K r A) (K r Y) = E (p3btScaleIncidence o b x ρ r A) (p3btScaleIncidence o b x ρ r Y) := by
  rw [p3bt_scale_incidence_gram]
  unfold p3buScaleCompanion
  rw [p3z_pair_add_left,p3m_pair_scale_left,p3h_pair_E_add_right,p3h_pair_E_add_right,
    p3h_pair_E_scale_right,p3h_pair_E_scale_right,p3bs_single_shift_pair]
  exact polyCheck_sound (lookup [r,E A Y,E (F A) Y,E A (F Y)]) blaschke_gram_cert

def p3buBlaschke (r : TreeR QStar) (R : V → V) (A : V) : V := K r (R A)

theorem p3bu_blaschke_isometric (r : TreeR QStar) (R : V → V)
    (hR : ∀ A, p3btScaleIncidence o b x ρ r (R A) = A) (A Y : V) :
    E (p3buBlaschke o b x ρ r R A) (p3buBlaschke o b x ρ r R Y) = E A Y := by
  unfold p3buBlaschke
  rw [p3bu_blaschke_gram,hR A,hR Y]

theorem p3bu_blaschke_harmonic_orthogonal (r : TreeR QStar) (R : V → V) (A Y : V)
    (hY : G Y = sc r Y) : E (p3buBlaschke o b x ρ r R A) Y = 𝟘 :=
  p3bu_companion_orthogonal o b x ρ r (R A) Y hY

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bu_harmonic_coefficient
#print axioms LocalStar.Rootless.p3bu_harmonic_line
#print axioms LocalStar.Rootless.p3bu_skew_diagonal
#print axioms LocalStar.Rootless.p3bu_skew_scalar_line
#print axioms LocalStar.Rootless.p3bu_harmonic_skew_zero
#print axioms LocalStar.Rootless.p3buScaleCompanion
#print axioms LocalStar.Rootless.p3bu_harmonic_shift_pair
#print axioms LocalStar.Rootless.p3bu_companion_orthogonal
#print axioms LocalStar.Rootless.p3bu_companion_energy
#print axioms LocalStar.Rootless.p3bu_blaschke_gram
#print axioms LocalStar.Rootless.p3buBlaschke
#print axioms LocalStar.Rootless.p3bu_blaschke_isometric
#print axioms LocalStar.Rootless.p3bu_blaschke_harmonic_orthogonal
