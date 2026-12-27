import Phase3_0174.GenesisLocalComplexCut
import Phase3_0244.CL205GGenerator
import CriticalBoundary

open CSR CRing TField TOField LocalStar LocalStar.Rootless PolyId TreeR
open LocalStar.Rootless.PaperG LocalStar.Rootless.PaperG.Dynamics
open CNNA.CriticalSplit

namespace CNNA.CriticalClock

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "F" => TreeR QStar

def readNumber (p : OmegaNode o) (g : FFLateralSite) (n : TreeN) :=
    form (mode p g n) ((clock p g).run (mode p g n))

theorem spectrum (p : OmegaNode o) (g : FFLateralSite) (n : TreeN) :
    readNumber p g n = ofQ (natCast n) := by
    change omegaHaarCompletion_pair p (ffLateralOut p g n) (read (number (mode p g n))) = _
    rw [number_mode,omegaHaarCompletion_pair_scale_right,ff_lateral_out_unit,mul_one]
    rfl

def moment (a : QStar) := c34Sum (fun j => natCast j * c34Pow a j)
def mass (a : QStar) := c34Sum (c34Pow a)

theorem measured_term (p : OmegaNode o) (g : FFLateralSite) (b n : TreeN) (r : QStar) :
    readNumber p g n * ofQ (r181HaarMultiplicity b n * c34Pow r n) =
        ofQ (natCast b * (natCast n * c34Pow (gWordRatio b r) n)) := by
    rw [spectrum,g_word_shell,← ofQ_mul,mul_left_comm]

theorem remainder (a : QStar) (n : TreeN) :
    (𝟙 + -a)*moment a n + natCast n * c34Pow a n = a * mass a n := by
    induction n with
    | nil =>
        change (𝟙 + -a)*𝟘 + 𝟘 * 𝟙 = a * 𝟘
        rw [mul_zero,zero_mul,add_zero,mul_zero]
    | cons l n ih =>
        cases l
        let u := moment a n
        let v := c34Pow a n
        let t := (natCast n : QStar)
        change (𝟙 + -a)*(u+t*v) + (𝟙+t)*(v*a) = a*(mass a n+v)
        rw [left_distrib a,← ih]
        let A := PE.var o
        let U := PE.var TreeN.one
        let V := PE.var TreeN.two
        let T := PE.var (s TreeN.two)
        exact polyCheck_sound (lookup [a,u,v,t]) (show polyCheck
            ((PE.one + -A)*(U+T*V)+(PE.one+T)*(V*A))
            ((PE.one + -A)*U+T*V+A*V) = true from by decide +kernel)

theorem critical_moment (n : TreeN) :
    moment 𝟙 n + moment 𝟙 n + natCast n = (natCast n : QStar) * natCast n := by
    have h (k : TreeN) : c34Pow 𝟙 k = 𝟙 := by
        induction k with
        | nil => rfl
        | cons l k ih =>
            cases l
            change c34Pow 𝟙 k * 𝟙 = 𝟙
            rw [ih,mul_one]
    induction n with
    | nil =>
        change (𝟘 : QStar) + 𝟘 + 𝟘 = 𝟘 * 𝟘
        rw [add_zero,add_zero,mul_zero]
    | cons l n ih =>
        cases l
        let m := moment 𝟙 n
        let t := (natCast n : QStar)
        change (m+t*c34Pow 𝟙 n)+(m+t*c34Pow 𝟙 n)+(𝟙+t) = (𝟙+t)*(𝟙+t)
        rw [h,mul_one]
        have e : (m+t)+(m+t)+(𝟙+t) = m+m+t+(𝟙+t+t) := by
            let X := PE.var o
            let Y := PE.var TreeN.one
            exact polyCheck_sound (lookup [m,t]) (show polyCheck
                ((X+Y)+(X+Y)+(PE.one+Y)) (X+X+Y+(PE.one+Y+Y)) = true from by decide +kernel)
        change m+m+t = t*t at ih
        rw [e,ih]
        let Y := PE.var o
        exact polyCheck_sound (lookup [t]) (show polyCheck
            (Y*Y+(PE.one+Y+Y)) ((PE.one+Y)*(PE.one+Y)) = true from by decide +kernel)

theorem divergent_mean (b : TreeN) (B : QStar) :
    ∃ n : TreeN, B * natCast n < moment (gWordRatio b (rho b)) n := by
    rw [critical]
    let n := s (archBound (B+B+𝟙))
    have hn : B+B+𝟙 < natCast n := by
        apply TOField.lt_of_le_of_lt (le_archBound _)
        change natCast _ < 𝟙 + natCast _
        rw [add_comm (𝟙 : QStar) (natCast _)]
        exact lt_add_of_pos_right (TOField.zero_lt_one (K := QStar))
    have hp : (𝟘 : QStar) < natCast n := omegaNoteArity_positive _
    have ht := TOField.mul_lt_mul_of_pos_right hp hn
    rw [right_distrib,one_mul,right_distrib,← critical_moment n] at ht
    refine ⟨n,?_⟩
    by_cases h : B * natCast n < moment 𝟙 n
    · exact h
    · have h' := TOField.le_of_not_lt h
      have hh := TOField.add_le_add_right (natCast n) (TOField.add_le_add h' h')
      exact False.elim (TOField.lt_irrefl _ (TOField.lt_of_lt_of_le ht hh))

end CNNA.CriticalClock
