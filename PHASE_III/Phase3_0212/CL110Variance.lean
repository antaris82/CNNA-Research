import Phase3_0212.CL110Dipole
-- CL-110 (claim ab445d920dc1466bb9d17ca7894db0e4): accepted candidate file candidates/CL-110/ab445d920dc1466bb9d17ca7894db0e4/CL110Variance.lean, body verbatim; integrated as native module Phase3_0212.CL110Variance; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "V" => OmegaNode TreeN.zero
local notation "E" => OmegaOrientedEdge TreeN.zero

def gf110Quadratic (a : V) (xs : List V) (q : V → QStar) : QStar :=
    omegaGreenBalancedPairing a xs xs q q

def gf110Mixture (w : QStar) (q r : V → QStar) (x : V) : QStar :=
    w * q x + (𝟙 + -w) * r x

def gf110Difference (q r : V → QStar) (x : V) : QStar :=
    q x + -r x

theorem gf110_flux_mix (a : V) (xs : List V) (q r : V → QStar) (w : QStar) (e : E) :
    gf110Flux a xs (gf110Mixture w q r) e =
        w * gf110Flux a xs q e + (𝟙 + -w) * gf110Flux a xs r e := by
    unfold gf110Flux gf110Mixture
    rw [← sumL_mul_left, ← sumL_mul_left, ← sumL_add]
    apply sumL_congr
    intro x _
    rw [right_distrib, mul_assoc, mul_assoc]

theorem gf110_flux_diff (a : V) (xs : List V) (q r : V → QStar) (e : E) :
    gf110Flux a xs (gf110Difference q r) e =
        gf110Flux a xs q e + -gf110Flux a xs r e := by
    unfold gf110Flux gf110Difference
    rw [← sumL_neg, ← sumL_add]
    apply sumL_congr
    intro x _
    rw [right_distrib, neg_mul]

private theorem gf110_variance_scalar (a b w : QStar) :
    w * (a*a) + (𝟙 + -w) * (b*b) + -((w*a + (𝟙 + -w)*b)*(w*a + (𝟙 + -w)*b)) =
    (w*(𝟙 + -w))*((a + -b)*(a + -b)) := by
    let x := PE.var TreeN.zero
    let y := PE.var (TreeN.succ TreeN.zero)
    let k := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
    let l := PE.one + -k
    have hc : polyCheck (k*(x*x) + l*(y*y) + -((k*x+l*y)*(k*x+l*y)))
        ((k*l)*((x + -y)*(x + -y))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,w]) hc

theorem gf110_mixture_variance (a : V) (xs : List V) (q r : V → QStar) (w : QStar) :
    w * gf110Quadratic a xs q + (𝟙 + -w) * gf110Quadratic a xs r +
        -gf110Quadratic a xs (gf110Mixture w q r) =
    (w*(𝟙 + -w)) * gf110Quadratic a xs (gf110Difference q r) := by
    unfold gf110Quadratic
    simp only [gf110_pairing_actual_hull, ← sumL_mul_left, ← sumL_neg, ← sumL_add]
    apply sumL_congr
    intro e _
    rw [gf110_flux_mix, gf110_flux_diff]
    exact gf110_variance_scalar _ _ _

theorem gf110_contrast_anchor (a b : V) (xs : List V) (q r : V → QStar)
    (htotal : sumL xs q = sumL xs r) :
    gf110Quadratic a xs (gf110Difference q r) =
        gf110Quadratic b xs (gf110Difference q r) := by
    have hb : sumL xs (gf110Difference q r) = 𝟘 := by
        unfold gf110Difference
        rw [sumL_add, sumL_neg, htotal, add_neg_cancel]
    exact omegaGreenBalancedPairing_anchor_independent a b xs xs _ _ hb hb

theorem gf110_quadratic_nonneg (a : V) (xs : List V) (q : V → QStar) :
    𝟘 ≤ gf110Quadratic a xs q := by
    unfold gf110Quadratic
    rw [gf110_pairing_actual_hull]
    exact sumL_nonneg (fun e _ => mul_self_nonneg (gf110Flux a xs q e))

private theorem gf110_read_scalar (a b c m : QStar) :
    m*(a + -b) + -(m*(b + -c)) = m*((a+c) + -(b+b)) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var (TreeN.succ TreeN.zero)
    let pc := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
    let pm := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
    have hc : polyCheck (pm*(pa + -pb) + -(pm*(pb + -pc)))
        (pm*((pa+pc) + -(pb+pb))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,m]) hc

theorem gf110_dipole_potential_difference (a x y : V) (m : QStar) :
    gf110Dipole a x y m x + -gf110Dipole a x y m y =
        m * natCast (omegaComputedDistance x y) := by
    rw [← omegaGreenDipoleQuadratic_eq_distance a x y]
    unfold gf110Dipole omegaGreenDipoleQuadratic
    rw [omegaGreenUnitColumn_symmetric_unconditional a y x]
    exact gf110_read_scalar _ _ _ _

theorem gf110_register_potential_difference (a : V) (g : FFLateralSite) (m : QStar) :
    let x := gf110Register g false
    let y := gf110Register g true
    gf110Dipole a x y m x + -gf110Dipole a x y m y = m * (𝟙 + 𝟙) := by
    dsimp only
    rw [gf110_dipole_potential_difference, gf110_register_distance]
    rfl

end LocalStar.Rootless
