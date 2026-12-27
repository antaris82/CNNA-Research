import CriticalHistory
import SwitchPreference

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.ContrastMemory
open CNNA.CriticalHistory

namespace CNNA.ActiveResponse

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
local notation "I" => Child (r248Arity o)
variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "Z" => omegaHaarCompletion_zero p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "A" => omegaHaarCompletion_add p
local notation "L" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "T" => first p
local notation "S" => second p i
local notation "M" => keep p i
local notation "J" => ConflictDynamics.cost p i
local notation "run" => Alternate.execute p i
local notation "R" => Interleave.lost p i
local notation "Q" => ReverseRead.lost p i
local notation "dark" => Alternate.Dark p i
set_option maxHeartbeats 520000
set_option maxRecDepth 4096

def active (x : H) := ∀ r, common p i r → B r x = 𝟘

def observable (x : H) := active p i x ∧ ∀ r, dark r → B r x = 𝟘

theorem fixed_read (x : H) (h : common p i x) : M x = x := by
    have e : Stable p i x := by
        unfold Stable first second triple
        rw [h.1,h.1,h.1,h.2,h.2,h.2]
        exact ⟨rfl,rfl⟩
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [M_self,omegaHaarCompletion_pair_comm,JoinedMean.read p i _ _ e,omegaHaarCompletion_pair_comm]

theorem erased_active (x : H) (hx : M x = Z) : active p i x := by
    intro r hr
    have h := M_self p i r x
    rw [fixed_read p i r hr,hx,omegaHaarCompletion_pair_zero_right] at h
    exact h.symm

theorem active_word (x : H) (hx : active p i x) (w : List Bool) :
    active p i (run x w) := by
    intro r hr
    rw [invariant p i r hr,hx r hr]

theorem dark_square (r : H) (h : dark r) : U (U r) = r ∧ V (V r) = r := by
    have hu : U r = T r := DoubleDark.upper p i r h.1 h.2.1
    have hv : V r = S r := DoubleDark.lower p i r h.1 h.2.2
    constructor
    · rw [hu]
      change T (U r) = _
      rw [hu,first_square]
    · rw [hv]
      change S (V r) = _
      rw [hv,second_square]

theorem observable_word (x : H) (hx : observable p i x) (w : List Bool) :
    observable p i (run x w) := by
    refine ⟨active_word p i x hx.1 w,?_⟩
    induction w with
    | nil => exact hx.2
    | cons b w ih =>
        intro r hr
        cases b
        · have e := StrictChoice.upper_pair p (U r) (run x w)
          rw [(dark_square p i r hr).1,ih _ (Alternate.upper p i r hr)] at e
          exact e
        · have e := StrictChoice.lower_pair p i (V r) (run x w)
          rw [(dark_square p i r hr).2,ih _ (Alternate.lower p i r hr)] at e
          exact e

theorem observable_diff (x y : H) (hx : observable p i x) (hy : observable p i y) :
    observable p i (D x y) := by
    constructor
    · intro r hr
      rw [omegaHaarCompletion_pair_difference_right,hx.1 r hr,hy.1 r hr,neg_zero,add_zero]
    · intro r hr
      rw [omegaHaarCompletion_pair_difference_right,hx.2 r hr,hy.2 r hr,neg_zero,add_zero]

theorem observable_mix (x y : H) (hx : observable p i x) (hy : observable p i y) (a b : F) :
    observable p i (A (L a x) (L b y)) := by
    constructor
    · intro r hr
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,hx.1 r hr,hy.1 r hr,mul_zero,mul_zero,add_zero]
    · intro r hr
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,hx.2 r hr,hy.2 r hr,mul_zero,mul_zero,add_zero]

theorem detected (x : H) (hx : observable p i x) (h : dark x) : x = Z :=
    (omegaHaarCompletion_pair_definite p x).mp (hx.2 x h)

theorem tomography (x y : H) (hx : observable p i x) (hy : observable p i y) (w : List Bool) :
    PreferenceMargin.switchRead p i (run x w) (run y w) ↔ x = y := by
    rw [PreferenceMargin.sufficient,SwitchFutureEquivalence.future_iff]
    constructor
    · intro h
      exact (omegaHaarCompletion_difference_zero_iff p x y).mp
          (detected p i _ (observable_diff p i x y hx hy) h)
    · intro e
      rw [e,← SwitchFutureEquivalence.future_iff]
      exact fun _ => rfl

theorem upper_seed (x : H) : observable p i (D (U (U x)) x) := by
    constructor
    · intro r hr
      rw [omegaHaarCompletion_pair_difference_right,show B r (U (U x)) = B r x from invariant p i r hr x [false,false],add_neg_cancel]
    · intro r hr
      have h := StrictChoice.upper_pair p (U r) (U x)
      rw [(dark_square p i r hr).1,StrictChoice.upper_pair] at h
      rw [omegaHaarCompletion_pair_difference_right,h,add_neg_cancel]

theorem lower_seed (x : H) : observable p i (D (V (V x)) x) := by
    constructor
    · intro r hr
      rw [omegaHaarCompletion_pair_difference_right,show B r (V (V x)) = B r x from invariant p i r hr x [true,true],add_neg_cancel]
    · intro r hr
      have h := StrictChoice.lower_pair p i (V r) (V x)
      rw [(dark_square p i r hr).2,StrictChoice.lower_pair] at h
      rw [omegaHaarCompletion_pair_difference_right,h,add_neg_cancel]

end CNNA.ActiveResponse
