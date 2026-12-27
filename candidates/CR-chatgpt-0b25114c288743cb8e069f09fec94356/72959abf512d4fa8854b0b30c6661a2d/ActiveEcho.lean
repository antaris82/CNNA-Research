import ActiveCarrier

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

theorem twice_energy (f : H → H) (hf : ∀ a b, B (f a) (f b) = B a b)
    (x : H) :
    E (D (f x) x) = (E x + -(B x (f x))) + (E x + -(B x (f x))) := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        hf,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_comm p (f x) x,
        neg_add,neg_neg,add_comm (-(B x (f x)))]

theorem ring_positive (f : H → H) (hf : ∀ a b, B (f a) (f b) = B a b)
    (r : H) (h3 : f (f (f r)) = r) (hr : M r = Z)
    (hp : 𝟘 < E (M (f r))) : 𝟘 < E (D (f (f r)) r) := by
    have e : B (M (f r)) (D (f r) r) = E (M (f r)) := by
        rw [omegaHaarCompletion_pair_difference_right,← M_self p i (f r) r,hr,
            omegaHaarCompletion_pair_zero_right,neg_zero,add_zero,← M_self p i,
            ← omegaHaarCompletion_pair_self, M_self p i (M (f r)),stops,omegaHaarCompletion_pair_comm]
    have h := StrictChoice.pos_of_test p (M (f r)) (D (f r) r) (e.symm ▸ hp)
    rw [twice_energy p _ hf] at h
    have g : B r (f (f r)) = B r (f r) := by
        rw [← hf r (f (f r)),h3,omegaHaarCompletion_pair_comm]
    rw [twice_energy p (fun x => f (f x)) (fun a b => (hf _ _).trans (hf a b)),g]
    exact h

theorem residual_positive (r x : H) (f : H → H)
    (hf : ∀ a b, B a (f b) = B (f a) b) (hr : f r = G r)
    (hx : 𝟘 < E x) (h : E x = -(B r x) + -(B r x)) : 𝟘 < E (D (f x) x) := by
    apply StrictChoice.pos_of_test p r
    rw [omegaHaarCompletion_pair_difference_right,hf,hr,omegaHaarCompletion_pair_neg_left,← h]
    exact hx

theorem subtract (a b : F) : a + -b = 𝟘 → a = b := by
    intro h
    apply CRing.add_right_cancel (c := -b)
    rw [h,add_neg_cancel]

theorem active_return (f : H → H) (hf : ∀ a b, B (f a) (f b) = B a b)
    (r x y : H) (hx : x = D (f (f r)) r) (hy : M y = Z)
    (hxy : E y = -(B x y) + -(B x y)) (hp : 𝟘 < E y)
    (ha : Stable p i (D (f r) (f (f r)))) : 𝟘 < E (M (f y)) := by
    let a := D (f r) (f (f r))
    have hz : B (f r) y = B (f (f r)) y := by
        apply subtract
        have h := JoinedMean.read p i y a ha
        rw [hy,omegaHaarCompletion_pair_zero_right] at h
        exact (omegaHaarCompletion_pair_difference_left p _ _ _).symm.trans h.symm
    have ho : B a (M (f y)) = -(B x y) := by
        rw [JoinedMean.read p i _ _ ha,hx]
        rw [omegaHaarCompletion_pair_difference_left,hf,hf,hz,
            omegaHaarCompletion_pair_difference_left,neg_add,neg_neg,add_comm]
    apply StrictChoice.pos_of_test p (A a a)
    rw [omegaHaarCompletion_pair_add_left,ho,← hxy]
    exact hp

theorem ring_identity (f : H → H) (hf : ∀ a b, B (f a) (f b) = B a b)
    (r : H) :
    E (D (f (f r)) r) = -(B r (D (f (f r)) r)) + -(B r (D (f (f r)) r)) := by
    rw [twice_energy p (fun x => f (f x)) (fun a b => (hf _ _).trans (hf a b)),
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_self,
        neg_add,neg_neg,add_comm (-(B r (f (f r))))]

theorem residual_identity (f : H → H) (hf : ∀ a b, B (f a) (f b) = B a b) (x : H) :
    E (D (f x) x) = -(B x (D (f x) x)) + -(B x (D (f x) x)) := by
    rw [twice_energy p _ hf,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_self,
        neg_add,neg_neg,add_comm (-(B x (f x)))]

end CNNA.ActiveResponse
