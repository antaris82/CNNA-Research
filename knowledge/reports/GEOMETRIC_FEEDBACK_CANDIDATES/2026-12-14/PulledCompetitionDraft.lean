import Phase3_0193.GenesisFoilPulledFeedback
import Phase3_0167.GenesisRegionalFeedback
import Phase3_0163.GenesisMassTransport

open CSR CRing TField TOField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffDRPSourceOnly

set_option maxHeartbeats 10000000

theorem ff_gf_ritz_tangent_poly (x y : F) :
    x*(x+ -(x*(x*x+(𝟙+𝟙)*y*y)))+y*((𝟙+𝟙)*y+ -(y*(x*x+(𝟙+𝟙)*y*y))) = (x*x+(𝟙+𝟙)*y*y)*(𝟙+ -(x*x+y*y)) := by
    let px := PE.var TreeN.zero
    let py := PE.var (TreeN.succ (TreeN.zero))
    have hc : polyCheck (px*(px+ -(px*(px*px+(PE.one+PE.one)*py*py)))+py*((PE.one+PE.one)*py+ -(py*(px*px+(PE.one+PE.one)*py*py)))) ((px*px+(PE.one+PE.one)*py*py)*(PE.one+ -(px*px+py*py))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y]) hc

theorem ff_gf_ritz_norm_poly (x y : F) :
    (y*y*x)*(y*y*x)+(x*x*y)*(x*x*y) = (x*x)*(y*y)*(x*x+y*y) := by
    let px := PE.var TreeN.zero
    let py := PE.var (TreeN.succ (TreeN.zero))
    have hc : polyCheck ((py*py*px)*(py*py*px)+(px*px*py)*(px*px*py)) ((px*px)*(py*py)*(px*px+py*py)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y]) hc

theorem ff_gf_contrast_tangent_poly (x y : F) :
    x*((x*x+ -(y*y))*y*y*x)+y*(-((x*x+ -(y*y))*x*x*y)) = 𝟘 := by
    let px := PE.var TreeN.zero
    let py := PE.var (TreeN.succ (TreeN.zero))
    have hc : polyCheck (px*((px*px+ -(py*py))*py*py*px)+py*(-((px*px+ -(py*py))*px*px*py))) (PE.zero) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [x,y]) hc

theorem ff_gf_cayley_poly (k : F) :
    (𝟙+ -(k*k))*(𝟙+ -(k*k))+(k+k)*(k+k) = (𝟙+k*k)*(𝟙+k*k) := by
    let pk := PE.var TreeN.zero
    have hc : polyCheck ((PE.one+ -(pk*pk))*(PE.one+ -(pk*pk))+(pk+pk)*(pk+pk)) ((PE.one+pk*pk)*(PE.one+pk*pk)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [k]) hc

theorem ff_gf_contrast_swap_poly (a b d : F) :
    d*(a+ -b)*(a*b)+d*(b+ -a)*(b*a) = 𝟘 := by
    let pa := PE.var TreeN.zero
    let pb := PE.var (TreeN.succ (TreeN.zero))
    let pd := PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
    have hc : polyCheck (pd*(pa+ -pb)*(pa*pb)+pd*(pb+ -pa)*(pb*pa)) (PE.zero) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,d]) hc

def ffGFContrastTurn (p : N) (d : F) (l r x : H p) : H p :=
    S p (d*(B p l l + -B p r r)) (ffFoilAxisTurn p l r x)

theorem ff_gf_contrast_turn_tangent (p : N) (d : F) (l r x : H p) :
    B p x (ffGFContrastTurn p d l r x) = 𝟘 := by
    unfold ffGFContrastTurn
    rw [omegaHaarCompletion_pair_scale_right,ff_foil_axis_turn_tangent,mul_zero]

theorem ff_gf_contrast_turn_left (p : N) (d : F) (l r : H p)
    (ho : B p l r = 𝟘) :
    B p l (ffGFContrastTurn p d l r (A p l r)) =
      (d*(B p l l + -B p r r))*(B p l l*B p r r) := by
    unfold ffGFContrastTurn
    rw [omegaHaarCompletion_pair_scale_right,ff_foil_axis_turn_left_pair p l r ho]

theorem ff_gf_contrast_turn_right (p : N) (d : F) (l r : H p)
    (ho : B p l r = 𝟘) :
    B p r (ffGFContrastTurn p d l r (A p l r)) =
      (d*(B p l l + -B p r r))*(-(B p l l*B p r r)) := by
    unfold ffGFContrastTurn
    rw [omegaHaarCompletion_pair_scale_right,ff_foil_axis_turn_right_pair p l r ho]

theorem ff_gf_pulled_contrast_left (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b d : F) (n m : TreeN) :
    let x := X p g f a b
    let l := ffDRPPulledRecord p g f n false x
    let r := ffDRPPulledRecord p g f m true x
    B p l (ffGFContrastTurn p d l r x) =
      (d*(B p l l + -B p r r))*(B p l l*B p r r) := by
    dsimp only
    unfold ffGFContrastTurn
    rw [omegaHaarCompletion_pair_scale_right,ff_foil_pulled_turn_left_pair p g h f hf a b n m]

theorem ff_gf_pulled_contrast_right (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a b d : F) (n m : TreeN) :
    let x := X p g f a b
    let l := ffDRPPulledRecord p g f n false x
    let r := ffDRPPulledRecord p g f m true x
    B p r (ffGFContrastTurn p d l r x) =
      (d*(B p l l + -B p r r))*(-(B p l l*B p r r)) := by
    let x := X p g f a b
    let l := ffDRPPulledRecord p g f n false x
    let r := ffDRPPulledRecord p g f m true x
    change B p r (ffGFContrastTurn p d l r x) = _
    have hc : A p l r = x := ff_drp_pulled_axes_complete p g h f hf a b n m
    have ho : B p l r = 𝟘 := ff_drp_pulled_axes_orthogonal p g h f hf a b n m
    calc
        _ = B p r (ffGFContrastTurn p d l r (A p l r)) :=
            congrArg (fun y => B p r (ffGFContrastTurn p d l r y)) hc.symm
        _ = _ := ff_gf_contrast_turn_right p d l r ho

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_gf_ritz_tangent_poly
#print axioms LocalStar.Rootless.ff_gf_ritz_norm_poly
#print axioms LocalStar.Rootless.ff_gf_contrast_tangent_poly
#print axioms LocalStar.Rootless.ff_gf_cayley_poly
#print axioms LocalStar.Rootless.ff_gf_contrast_swap_poly
#print axioms LocalStar.Rootless.ff_gf_contrast_turn_tangent
#print axioms LocalStar.Rootless.ff_gf_contrast_turn_left
#print axioms LocalStar.Rootless.ff_gf_contrast_turn_right
#print axioms LocalStar.Rootless.ff_gf_pulled_contrast_left
#print axioms LocalStar.Rootless.ff_gf_pulled_contrast_right
