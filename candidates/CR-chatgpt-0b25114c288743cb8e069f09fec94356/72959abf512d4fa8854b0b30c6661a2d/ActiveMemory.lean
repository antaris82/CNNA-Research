import ActiveSiblings
import FiveDirections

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

open CNNA.PreferenceMargin LocalStar.Rootless.SwitchFutureEquivalence

theorem background (x r : H) (hr : dark r) :
    SameFuture p i (A x r) x := by
    intro w
    have e : run (A x r) w = A (run x w) (run r w) :=
        EdgeLift.maps_add p (fun y => run y w) (WordTransport.word_pair p i w) x r
    rw [e,M_add,(Alternate.hidden p i r hr w).1,omegaHaarCompletion_add_zero]

theorem untouched (x r : H) (hr : dark r) (d : F) (w : List Bool) :
    valid p i (A x r) d w ↔ valid p i x d w :=
    same_choices p i _ _ (background p i x r hr) d w

theorem active_add (x r : H) (hx : active p i x) (hr : active p i r) :
    active p i (A x r) := by
    intro a ha
    rw [omegaHaarCompletion_pair_add_right,hx a ha,hr a ha,add_zero]

theorem normalized (x : H) (hx : observable p i x) (j : I) :
    E (A x (y p j)) = E x + 𝟙 := by
    have e := hx.2 _ (sibling_dark p i j)
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        e,y_unit,omegaHaarCompletion_pair_comm p x (y p j),e,zero_add,add_zero,
        omegaHaarCompletion_pair_self]

theorem imbalance (x : H) (hx : observable p i x) (j : I) (hne : j ≠ i) (w : List Bool) :
    power p i (run (A x (y p i)) w) = 𝟙 ∧ power p j (run (A x (y p i)) w) = 𝟘 ∧
    power p i (run (A x (y p j)) w) = 𝟘 ∧ power p j (run (A x (y p j)) w) = 𝟙 := by
    rw [conserved,conserved,conserved,conserved]
    have h := hx.2 _ (sibling_dark p i i)
    have g := hx.2 _ (sibling_dark p i j)
    have f : B (y p i) (y p j) = 𝟘 :=
        (omegaHaarCompletion_pair_comm p _ _).trans (orthogonal p i j hne)
    simp only [power,omegaHaarCompletion_pair_add_right,h,g,y_unit,
        orthogonal p i j hne,f,zero_add,one_mul,zero_mul]
    exact ⟨True.intro,True.intro,True.intro,True.intro⟩

theorem twins (x : H) (hx : observable p i x) :
    ∃ (j : I) (a b : H), j ≠ i ∧ active p i a ∧ active p i b ∧ E a = E b ∧
        SameFuture p i a b ∧ (∀ d w, (valid p i a d w ↔ valid p i x d w) ∧
          (valid p i b d w ↔ valid p i x d w)) ∧
        ∀ w, power p i (run a w) = 𝟙 ∧ power p j (run a w) = 𝟘 ∧
          power p i (run b w) = 𝟘 ∧ power p j (run b w) = 𝟙 := by
    obtain ⟨j,hj⟩ := StarTriangle.sibling_exists i
    have h := sibling_dark p i i
    have g := sibling_dark p i j
    refine ⟨j,A x (y p i),A x (y p j),hj,
        active_add p i x _ hx.1 (erased_active p i _ h.1),
        active_add p i x _ hx.1 (erased_active p i _ g.1),
        (normalized p i x hx i).trans (normalized p i x hx j).symm,?_,?_,imbalance p i x hx j hj⟩
    · exact fun w => (background p i x _ h w).trans (background p i x _ g w).symm
    · exact fun d w => ⟨untouched p i x _ h d w,untouched p i x _ g d w⟩

end CNNA.ActiveResponse
