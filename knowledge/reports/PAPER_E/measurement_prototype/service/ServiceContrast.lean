import ServiceQuadratic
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

private theorem combine (d a : F) :
    test d (a*G) (G+d) (-(a*G)) + test d (a*G) (-(a*G)) (G + -d) =
    (G+G)*((G+G)*(𝟙 + -(a*a)) + -(d*d)) := by
    let x := PE.var o
    let y := PE.var (s o)
    let z := PE.one + PE.one
    let u := z+x
    let v := z + -x
    let w := -(y*z)
    exact polyCheck_sound (lookup [d,a])
        (show polyCheck ((v*(u*u)+(u*w+u*w)*(y*z)+u*(w*w))+
            (v*(w*w)+(w*v+w*v)*(y*z)+u*(v*v)))
            ((z+z)*((z+z)*(PE.one + -(y*y)) + -(x*x))) = true from by decide +kernel)

def responseAt (L : H p → H p) (v : H p) := J*B p v (L v)

theorem contrast {v : H p} (hv : Live p g v) {L : H p → H p} (h : Effect p L) :
    let d := responseAt p L v + -responseAt p L (Ready p g)
    d*d ≤ lamp p g v := by
    obtain ⟨a,w,hw,e⟩ := as_split p g hv.1
    have hc : B p (Ready p g) v = a*G := by
        rw [e,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            stored_orthogonal p g hw,add_zero,ready_norm]
    have hn : B p v v = G := (omegaHaarCompletion_pair_self p v).trans hv.2
    let d := B p v (L v) + -B p (Ready p g) (L (Ready p g))
    have ht (x y : F) : 𝟘 ≤ test d (a*G) x y := by
        rw [← hc]
        exact tests p h (ready_norm p g) hn x y
    have hu := TreeR.add_le_add (ht (G+d) (-(a*G))) (ht (-(a*G)) (G + -d))
    have hf := CNNA.Elastic.sum_pos TreeR.zero_lt_one TreeR.zero_lt_one
    have h₀ : 𝟘 < G+G := CNNA.Elastic.sum_pos hf hf
    have he : 𝟙 + -(a*a) = lamp p g v := by
        rw [← split_balance p g hv.2 a hw e,add_assoc,add_neg_cancel,add_zero]
    rw [zero_add,combine,he] at hu
    have hb : d*d ≤ (G+G)*lamp p g v := by
        apply CNNA.PaperECalibration.legap.mp
        apply TreeR.le_of_not_lt
        intro hl
        have hh := TreeR.mul_lt_mul_of_pos_left h₀ hl
        rw [mul_zero] at hh
        exact TreeR.not_lt_of_le hu hh
    have hh := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg J) hb
    have four : (J*J)*(G+G) = 𝟙 := by
        rw [mul_assoc,left_distrib J G G,left_distrib J 𝟙 𝟙,mul_one,c109_half_double,left_distrib,mul_one,c109_half_double]
    rw [← mul_assoc (J*J) (G+G),four,one_mul,mul_assoc J J,← mul_assoc J d,
        mul_left_comm J (J*d)] at hh
    change (J*_ + -(J*_))*(J*_ + -(J*_)) ≤ _
    rw [← mul_neg,← left_distrib]
    exact hh

end CNNA.PaperEService
