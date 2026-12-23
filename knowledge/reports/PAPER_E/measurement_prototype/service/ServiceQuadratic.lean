import ServiceGuard
import DotHiddenEffectMixture
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.PaperEActivation
open CNNA.PaperECompletion
namespace CNNA.PaperEService
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => CNNA.PaperEActivation.price
local notation "Ready" => ffDRPPhaseReady
local notation "num" => (TreeR.natR : TreeN → F)
variable (p : N) (g : FFLateralSite)

open CNNA.DotPositiveEffectLimit CNNA.DotHiddenEffectMixture
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "J" => c109Half
local notation "G" => (𝟙+𝟙:F)
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

private def form (r q u x y : F) := x*x*r + (x*y+x*y)*u + y*y*q

private theorem expand {L : H p → H p} (h : Effect p L) (v w : H p) (x y : F) :
    B p (A p (S p x v) (S p y w)) (L (A p (S p x v) (S p y w))) =
    form (B p v (L v)) (B p w (L w)) (B p v (L w)) x y := by
    have hc : B p w (L v) = B p v (L w) :=
        (h.symmetric w v).trans (omegaHaarCompletion_pair_comm _ _ _)
    rw [h.add,h.scale,h.scale,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right]
    simp only [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right]
    rw [hc,form,right_distrib (x*y),← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,
        mul_comm y x,add_assoc,add_assoc,add_assoc]

def test (d z x y : F) := (G + -d)*(x*x) + (x*y+x*y)*z + (G+d)*(y*y)

private theorem test_identity (r q u z x y : F) :
    form r q u x y + (form G G z x y + -(form q r u x y)) = test (q + -r) z x y := by
    let a := PE.var o
    let b := PE.var (s o)
    let c := PE.var (s (s o))
    let d := PE.var (s (s (s o)))
    let f := PE.var (s (s (s (s o))))
    let h := PE.var (s (s (s (s (s o)))))
    let two := PE.one + PE.one
    exact polyCheck_sound (lookup [r,q,u,z,x,y])
        (show polyCheck ((f*f*a+(f*h+f*h)*c+h*h*b)+
          ((f*f*two+(f*h+f*h)*d+h*h*two)+ -(f*f*b+(f*h+f*h)*c+h*h*a)))
          (((two + -(b + -a))*(f*f)+(f*h+f*h)*d)+(two+(b + -a))*(h*h))
            = true from by decide +kernel)

theorem tests {L : H p → H p} (h : Effect p L) {v w : H p} (hv : B p v v = G)
    (hw : B p w w = G) (x y : F) :
    𝟘 ≤ test (B p w (L w) + -B p v (L v)) (B p v w) x y := by
    have l := h.lower (A p (S p x v) (S p y w))
    have r := h.upper (A p (S p x w) (S p y v))
    rw [expand p h] at l r
    have e := expand p (identity_effect p) w v x y
    simp only [id_eq,hv,hw,omegaHaarCompletion_pair_comm p w v] at e
    rw [e,show B p w (L v) = B p v (L w) from
        (h.symmetric w v).trans (omegaHaarCompletion_pair_comm _ _ _)] at r
    rw [← test_identity _ _ (B p v (L w))]
    have hh := TreeR.add_le_add l (CNNA.PaperECalibration.legap.mpr r)
    rwa [zero_add] at hh

end CNNA.PaperEService
