import Rootless_Global.G734GreenOverlapAndDtNInverse
import Rootless_Global.G232FiniteEdgeIntegral
import Phase3_0167.GenesisRegionalFeedback

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

theorem ff_gf_edge_dephase_equal_poly (a : QStar) :
    (𝟙+a)+(𝟙+ -a) = 𝟙+𝟙 := by
    let pa := PE.var TreeN.zero
    have hc : polyCheck ((PE.one+pa)+(PE.one+ -pa)) (PE.one+PE.one) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a]) hc

theorem ff_gf_edge_dephase_distinct_poly (a : QStar) :
    (𝟙+a)+ -(𝟙+ -a) = a+a := by
    let pa := PE.var TreeN.zero
    have hc : polyCheck ((PE.one+pa)+ -(PE.one+ -pa)) (pa+pa) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a]) hc

theorem ff_gf_rankone_resolvent_poly (r a b c : QStar) :
    (a+r*b)*(c+ -(r*(b*c))) = a*c+r*(b*c)+ -(a*r*(b*c))+ -(r*r*b*b*c) := by
    let pr := PE.var TreeN.zero
    let pa := PE.var (TreeN.succ (TreeN.zero))
    let pb := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    let pc := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
    have hc : polyCheck ((pa+pr*pb)*(pc+ -(pr*(pb*pc)))) (pa*pc+pr*(pb*pc)+ -(pa*pr*(pb*pc))+ -(pr*pr*pb*pb*pc)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [r,a,b,c]) hc

def ffGFEdgeFactor (a : QStar) (x y : Bool) : QStar :=
    if x = y then 𝟙 else a

def ffGFEdgeSign (x : Bool) : QStar := if x then -𝟙 else 𝟙

theorem ff_gf_edge_dephase_twice (a : QStar) (x y : Bool) :
    (𝟙+a)+(𝟙+ -a)*ffGFEdgeSign x*ffGFEdgeSign y =
      ffGFEdgeFactor a x y+ffGFEdgeFactor a x y := by
    cases x <;> cases y <;>
      simp only [ffGFEdgeSign,ffGFEdgeFactor,if_true,if_false,Bool.false_eq_true,
        Bool.true_eq_false,mul_one,mul_neg,neg_mul,neg_neg,
        ff_gf_edge_dephase_equal_poly,ff_gf_edge_dephase_distinct_poly]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_gf_edge_dephase_equal_poly
#print axioms LocalStar.Rootless.ff_gf_edge_dephase_distinct_poly
#print axioms LocalStar.Rootless.ff_gf_rankone_resolvent_poly
#print axioms LocalStar.Rootless.ff_gf_edge_dephase_twice
