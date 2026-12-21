import OneOrbit
import FoilSector

open CSR CRing TField TreeR
namespace LocalStar.Rootless.Relations
open OneOrbit SingleDark PolyId

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "N" => r173RotationNorm
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "x₀" => PE.var o
local notation "x₁" => PE.var TreeN.one
local notation "x₂" => PE.var TreeN.two
local notation "x₃" => PE.var (s TreeN.two)

def sep (z w : C) : F := z.1*w.2 + -(z.2*w.1)
def sq (x : F) : F := x*x

theorem internal (b n : TreeN) (z w : C) :
        sep (orbit b n z) (orbit b n w) = sep z w := by
    let u := r240Powers (ffFoilAdjacentCoord b) n
    let X := PE.var (s (s TreeN.two))
    let Y := PE.var (s (s (s TreeN.two)))
    have hd : polyCheck
        ((x₀*x₂ + -(x₁*x₃))*(x₁*X+x₀*Y) + -((x₁*x₂+x₀*x₃)*(x₀*X + -(x₁*Y))))
        ((x₀*x₀+x₁*x₁)*(x₂*Y + -(x₃*X))) = true := by decide +kernel
    have he : sep (M u z) (M u w) = N u * sep z w :=
        polyCheck_sound (lookup [u.1,u.2,z.1,z.2,w.1,w.2]) hd
    have hu : N u = 𝟙 := c109_powers_unit _ (cr1aef_unit b) n
    rw [hu,one_mul] at he
    exact he

theorem at_sector (g : FFLateralSite) (hg : g.arity = o)
        (b : TreeN) (c : Child (r248Arity b)) (f a n h : TreeN) (z : C) :
        let p := ffFoilFeederAnchor g
        let v := omegaHaarCompletion_responseIterate p (r249Base p b)
            (r249Deep p b (s b) [c]) n (ffFoilAdjacentChart p b c z.1 z.2)
        let X := r181AlgebraClass p (.sector (r249Base p b))
        let A := r185VectorState p v X + -(r185VectorState p (ffFoilAdjacentJ p b c v) X)
        let D := fun j => contrast g b c f a j z
        D (h+n) = (lag b h).2 * A + (lag b h).1 * D n := by
    have hs := FoilSector.chart_observable (ffFoilFeederAnchor g) b c n z.1 z.2
    dsimp only at hs ⊢
    rw [hs.2.1,hs.2.2]
    exact delay_read g hg b c f a n h z

private theorem norm_orbit (b n : TreeN) (z : C) : N (orbit b n z) = N z := by
    have hu : N (r240Powers (ffFoilAdjacentCoord b) n) = 𝟙 := c109_powers_unit _ (cr1aef_unit b) n
    rw [orbit,r173Rotation_norm_mul,hu,one_mul]

private theorem defect_aux (z w : C) :
        sq ((M z z).1 + (M w w).1) + sq ((M z z).2 + (M w w).2) +
            sq (sep z w + sep z w) = sq (N z + N w) := by
    let A := (x₀*x₀ + -(x₁*x₁)) + (x₂*x₂ + -(x₃*x₃))
    let D := (x₁*x₀+x₀*x₁) + (x₃*x₂+x₂*x₃)
    let T := x₀*x₃ + -(x₁*x₂)
    let E := (x₀*x₀+x₁*x₁) + (x₂*x₂+x₃*x₃)
    have hc : polyCheck (A*A + D*D + (T+T)*(T+T)) (E*E) = true := by decide +kernel
    exact polyCheck_sound (lookup [z.1,z.2,w.1,w.2]) hc

theorem composite (g : FFLateralSite) (hg : g.arity = o)
        (b : TreeN) (c : Child (r248Arity b)) (f a n : TreeN) (z w : C) :
        let A := (doubled b n z).1 + (doubled b n w).1
        let D := contrast g b c f a n z + contrast g b c f a n w
        sq A + sq D + sq (sep z w + sep z w) = sq (N z + N w) := by
    dsimp only
    rw [contrast_eq g hg,contrast_eq g hg]
    have he := defect_aux (orbit b n z) (orbit b n w)
    rw [internal,norm_orbit,norm_orbit] at he
    exact he

theorem composite_lag (g : FFLateralSite) (hg : g.arity = o)
        (b : TreeN) (c : Child (r248Arity b)) (f a n h : TreeN) (z w : C) :
        let D := fun j => contrast g b c f a j z + contrast g b c f a j w
        let r := lag b h
        sq (D (h+n) + -(r.1 * D n)) + sq r.2 * (sq (D n) + sq (sep z w + sep z w)) =
            sq r.2 * sq (N z + N w) := by
    let r := lag b h
    let A := (doubled b n z).1 + (doubled b n w).1
    let D := fun j => contrast g b c f a j z + contrast g b c f a j w
    have hd : D (h+n) + -(r.1 * D n) = r.2 * A := by
        unfold D A r
        rw [delay_read g hg,delay_read g hg b c f a n h w,add_add_add_comm,
            ← left_distrib,← left_distrib,add_assoc,add_neg_cancel,add_zero]
    have he : sq A + sq (D n) + sq (sep z w + sep z w) = sq (N z + N w) :=
        composite g hg b c f a n z w
    have hs : sq (r.2 * A) = sq r.2 * sq A := mul_mul_mul_comm _ _ _ _
    change sq (D (h+n) + -(r.1 * D n)) + sq r.2 * (sq (D n) + sq (sep z w + sep z w)) = _
    rw [hd,hs,← left_distrib,← add_assoc,he]

end LocalStar.Rootless.Relations

#print axioms LocalStar.Rootless.Relations.internal
#print axioms LocalStar.Rootless.Relations.at_sector
#print axioms LocalStar.Rootless.Relations.composite
#print axioms LocalStar.Rootless.Relations.composite_lag
