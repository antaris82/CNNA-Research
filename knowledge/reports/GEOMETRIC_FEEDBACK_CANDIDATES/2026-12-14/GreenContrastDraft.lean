import Rootless_Global.G231BalancedGreenBilinear
import Phase3_0193.GenesisFoilPulledFeedback

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless

set_option maxHeartbeats 10000000

theorem ff_gf_variance_poly (a b c m w : QStar) :
    m*m*(w*a+(𝟙+ -w)*c)+ -((m*w)*(m*w)*a+((m*w)*(m*(𝟙+ -w))+(m*(𝟙+ -w))*(m*w))*b+(m*(𝟙+ -w))*(m*(𝟙+ -w))*c) = m*m*w*(𝟙+ -w)*((a+c)+ -(b+b)) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var (TreeN.succ (TreeN.zero))
    let pc := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let pm := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    let pw := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero)))))
    have hc : polyCheck (pm*pm*(pw*pa+(PE.one+ -pw)*pc)+ -((pm*pw)*(pm*pw)*pa+((pm*pw)*(pm*(PE.one+ -pw))+(pm*(PE.one+ -pw))*(pm*pw))*pb+(pm*(PE.one+ -pw))*(pm*(PE.one+ -pw))*pc)) (pm*pm*pw*(PE.one+ -pw)*((pa+pc)+ -(pb+pb))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,m,w]) hc

theorem ff_gf_dipole_read_poly (a b c m : QStar) :
    m*(a+ -b)+ -(m*(b+ -c)) = m*((a+c)+ -(b+b)) := by
    let pa := PE.var TreeN.zero
    let pb := PE.var (TreeN.succ (TreeN.zero))
    let pc := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let pm := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    have hc : polyCheck (pm*(pa+ -pb)+ -(pm*(pb+ -pc))) (pm*((pa+pc)+ -(pb+pb))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,m]) hc

theorem ff_gf_source_quadratic_poly (a b c l r : QStar) :
    l*(l*a+r*b)+r*(l*b+r*c) = l*l*a+(l*r+r*l)*b+r*r*c := by
    let pa := PE.var TreeN.zero
    let pb := PE.var (TreeN.succ (TreeN.zero))
    let pc := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let pl := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    let pr := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero)))))
    have hc : polyCheck (pl*(pl*pa+pr*pb)+pr*(pl*pb+pr*pc)) (pl*pl*pa+(pl*pr+pr*pl)*pb+pr*pr*pc) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,c,l,r]) hc

theorem ff_gf_weighted_edge_poly (a b r : QStar) :
    a+(r+ -𝟙)*b+ -a = (r+ -𝟙)*b := by
    let pa := PE.var TreeN.zero
    let pb := PE.var (TreeN.succ (TreeN.zero))
    let pr := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    have hc : polyCheck (pa+(pr+ -PE.one)*pb+ -pa) ((pr+ -PE.one)*pb) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,r]) hc

def ffGFSourceQuadratic (a x y : OmegaNode TreeN.zero) (l r : QStar) : QStar :=
    l*l*omegaGreenUnitColumn a x x +
      (l*r+r*l)*omegaGreenUnitColumn a x y +
        r*r*omegaGreenUnitColumn a y y

theorem ff_gf_source_quadratic_actual (a x y : OmegaNode TreeN.zero)
    (q : OmegaNode TreeN.zero → QStar) :
    omegaGreenBalancedPairing a [x,y] [x,y] q q =
      ffGFSourceQuadratic a x y (q x) (q y) := by
    unfold omegaGreenBalancedPairing ffGFSourceQuadratic
    simp only [sumL_cons,sumL_nil,add_zero,omegaGreenUnitColumn_symmetric_unconditional a y x]
    exact ff_gf_source_quadratic_poly _ _ _ _ _

theorem ff_gf_variance_actual (a x y : OmegaNode TreeN.zero) (m w : QStar) :
    m*m*(w*omegaGreenUnitColumn a x x+(𝟙+ -w)*omegaGreenUnitColumn a y y) +
      -ffGFSourceQuadratic a x y (m*w) (m*(𝟙+ -w)) =
        m*m*w*(𝟙+ -w)*natCast (omegaComputedDistance x y) := by
    rw [← omegaGreenDipoleQuadratic_eq_distance a x y]
    unfold ffGFSourceQuadratic omegaGreenDipoleQuadratic
    exact ff_gf_variance_poly _ _ _ _ _

theorem ff_gf_dipole_read_actual (a x y : OmegaNode TreeN.zero) (m : QStar) :
    m*(omegaGreenUnitColumn a x x + -omegaGreenUnitColumn a y x) +
      -(m*(omegaGreenUnitColumn a x y + -omegaGreenUnitColumn a y y)) =
        m*natCast (omegaComputedDistance x y) := by
    rw [omegaGreenUnitColumn_symmetric_unconditional a y x,
      ← omegaGreenDipoleQuadratic_eq_distance a x y]
    unfold omegaGreenDipoleQuadratic
    exact ff_gf_dipole_read_poly _ _ _ _

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_gf_variance_poly
#print axioms LocalStar.Rootless.ff_gf_dipole_read_poly
#print axioms LocalStar.Rootless.ff_gf_source_quadratic_poly
#print axioms LocalStar.Rootless.ff_gf_weighted_edge_poly
#print axioms LocalStar.Rootless.ff_gf_source_quadratic_actual
#print axioms LocalStar.Rootless.ff_gf_variance_actual
#print axioms LocalStar.Rootless.ff_gf_dipole_read_actual
