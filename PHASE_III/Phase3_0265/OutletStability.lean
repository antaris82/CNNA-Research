import Phase3_0265.UniformMeter
import Phase3_0212.NativeRingCertificate

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27 CNNA.LoadedContact
open CNNA.SixArm (Site)
open CNNA.InfiniteBlocks (trim)
open CNNA.DurationBound (gap)
open CNNA.SecondMoment (moment eight)
open CNNA.UniformMeter (unit_history quantitative uniform_stability)

namespace CNNA.OutletStability

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "D" => r173RotationNorm
local notation "I" => (natR (K := QStar))
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 650000

def diff (z w : C) : F := z.2*z.2 + -(w.2*w.2)

private theorem geometry (z w : C) (hz : r173RotationUnit z) (hw : r173RotationUnit w) :
    let p := z.1*w.1+z.2*w.2
    let q := z.2*w.1 + -(z.1*w.2)
    let r := z.1*w.1 + -(z.2*w.2)
    D (gap z w) = diff z w * diff z w + ((𝟙+ -p)*(𝟙+ -p)+(q*r)*(q*r)) := by
    let a := z.1
    let b := z.2
    let c := w.1
    let d := w.2
    let p := a*c+b*d
    let q := b*c + -(a*d)
    let r := a*c + -(b*d)
    let t := b*c+a*d
    change a*a+b*b=𝟙 at hz
    change c*c+d*d=𝟙 at hw
    let A := PE.var o
    let B := PE.var (s o)
    let C₀ := PE.var (s (s o))
    let D₀ := PE.var (s (s (s o)))
    have hp : p*p+q*q = 𝟙 := by
        have he : p*p+q*q = (a*a+b*b)*(c*c+d*d) := by
            exact fast_sound (lookup [a,b,c,d]) (show fastCheck
                ((A*C₀+B*D₀)*(A*C₀+B*D₀)+(B*C₀+ -(A*D₀))*(B*C₀+ -(A*D₀)))
                ((A*A+B*B)*(C₀*C₀+D₀*D₀)) = true from by decide +kernel)
        rwa [hz,hw,one_mul] at he
    have ht : r*r+t*t = 𝟙 := by
        have he : r*r+t*t = (a*a+b*b)*(c*c+d*d) := by
            exact fast_sound (lookup [a,b,c,d]) (show fastCheck
                ((A*C₀+ -(B*D₀))*(A*C₀+ -(B*D₀))+(B*C₀+A*D₀)*(B*C₀+A*D₀))
                ((A*A+B*B)*(C₀*C₀+D₀*D₀)) = true from by decide +kernel)
        rwa [hz,hw,one_mul] at he
    have hq : q*t = diff z w := by
        have he : q*t = b*b*(c*c+d*d) + -(d*d*(a*a+b*b)) := by
            exact fast_sound (lookup [a,b,c,d]) (show fastCheck
                ((B*C₀+ -(A*D₀))*(B*C₀+A*D₀))
                (B*B*(C₀*C₀+D₀*D₀)+ -(D₀*D₀*(A*A+B*B))) = true from by decide +kernel)
        rwa [hz,hw,mul_one,mul_one] at he
    have hd : D (gap z w) = a*a+b*b+(c*c+d*d)+ -(p+p) := by
        exact fast_sound (lookup [a,b,c,d]) (show fastCheck
            ((A+ -C₀)*(A+ -C₀)+(B+ -D₀)*(B+ -D₀))
            (A*A+B*B+(C₀*C₀+D₀*D₀)+ -((A*C₀+B*D₀)+(A*C₀+B*D₀))) = true from by decide +kernel)
    rw [hz,hw] at hd
    have hq₂ : (q*t)*(q*t)+(q*r)*(q*r) = q*q*(r*r+t*t) := by
        let X := PE.var o
        let Y := PE.var (s o)
        let Z := PE.var (s (s o))
        exact fast_sound (lookup [q,t,r]) (show fastCheck
            ((X*Y)*(X*Y)+(X*Z)*(X*Z)) (X*X*(Z*Z+Y*Y)) = true from by decide +kernel)
    rw [ht,mul_one,hq] at hq₂
    have he : (𝟙+ -p)*(𝟙+ -p)+q*q = 𝟙+(p*p+q*q)+ -(p+p) := by
        let P := PE.var o
        let Q := PE.var (s o)
        exact fast_sound (lookup [p,q]) (show fastCheck
            ((PE.one+ -P)*(PE.one+ -P)+Q*Q) (PE.one+(P*P+Q*Q)+ -(P+P)) = true from by decide +kernel)
    rw [hp,← hd,← hq₂] at he
    change D (gap z w) = diff z w*diff z w+((𝟙+ -p)*(𝟙+ -p)+(q*r)*(q*r))
    rw [← he]
    simp only [add_assoc,add_comm,add_left_comm]

theorem occupation_gap (z w : C) (hz : r173RotationUnit z) (hw : r173RotationUnit w) :
    diff z w*diff z w ≤ D (gap z w) := by
    rw [geometry z w hz hw]
    have h := TreeR.add_le_add (omegaReal_square_nonneg (𝟙+ -(z.1*w.1+z.2*w.2)))
        (omegaReal_square_nonneg ((z.2*w.1 + -(z.1*w.2))*(z.1*w.1 + -(z.2*w.2))))
    rw [zero_add] at h
    have hh := TreeR.add_le_add_left (diff z w*diff z w) h
    rwa [add_zero] at hh

variable (p : N) (c : Site) (b : TreeN) (x : V p)

private theorem cut_unit (hu : r173RotationUnit (meter p c x)) (d n : TreeN) :
    r173RotationUnit (meter p c (orbit p c b (trim p c x d) n)) := by
    apply unit_history
    have h := CNNA.InfiniteBlocks.preserved_prefix p c b x d o (TreeN.zero_le _)
    change meter p c (trim p c x d) = meter p c x at h
    rwa [h]

theorem quantitative_occupation (hp : pilot p c x = 𝟙) (hu : r173RotationUnit (meter p c x))
    (M : F) (hM : ∀ j, moment p c x j ≤ M) (d n : TreeN) :
    let Δ := outlet p c (orbit p c b x n) + -(outlet p c (orbit p c b (trim p c x d) n))
    I (s d)*(Δ*Δ) ≤ eight*M := by
    have hg := occupation_gap _ _ (unit_history p c b x hu n) (cut_unit p c b x hu d n)
    have hb := TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (natCast_nonneg (K := QStar) (s d))) hg
    exact TreeR.le_trans hb (quantitative p c b x hp hu M hM d n)

theorem uniform_occupation (M : F) (k : TreeN) :
    ∃ m : TreeN, ∀ (p' : N) (c' : Site) (b' : TreeN) (x' : V p'),
        pilot p' c' x' = 𝟙 → r173RotationUnit (meter p' c' x') →
        (∀ j, moment p' c' x' j ≤ M) → ∀ d n : TreeN, m ≤ₚ d →
        let Δ := outlet p' c' (orbit p' c' b' x' n) + -(outlet p' c' (orbit p' c' b' (trim p' c' x' d) n))
        Δ*Δ ≤ ofQ (eps (K := QStar) k) := by
    obtain ⟨m,hm⟩ := uniform_stability M k
    refine ⟨m,fun p' c' b' x' hp hu hM d n hd => ?_⟩
    exact TreeR.le_trans (occupation_gap _ _ (unit_history p' c' b' x' hu n)
        (cut_unit p' c' b' x' hu d n)) (hm p' c' b' x' hp hu hM d n hd)

end CNNA.OutletStability
