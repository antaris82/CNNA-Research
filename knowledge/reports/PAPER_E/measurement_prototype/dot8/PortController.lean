import DotServicePort
import H12Auxiliary

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.DotServicePort CNNA.PaperECompletion

namespace CNNA.PaperEPortController

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
variable (p v : N) (b : TreeN) (c d : Child (r248Arity b)) (l : TreeN)
variable {X : Type} (δ : X → X → F) (U : H p × X → H p × X)

def Routes (x : X) (flag : Bool) (i : H p) : Prop :=
  (U (i,x)).1 = selectedPort p v b c d l flag i

/-- Two exact branch outputs leave a fixed budget for the controller. -/
theorem budget (hc : c ≠ d) (hu : additive_isometry p δ U)
    {x y : X} {a f : Bool} {i j : H p}
    (hi : Routes p v b c d l U x a i) (hj : Routes p v b c d l U y f j) :
    let q := B p (selectedPort p v b c d l a i) (selectedPort p v b c d l f j);
    -(q+q) + δ (U (i,x)).2 (U (j,y)).2 = -(B p i j+B p i j) + δ x y := by
  have he := hu (i,x) (j,y)
  dsimp only at he
  unfold Routes at hi hj
  rw [hi,hj,ff_wd_difference_energy,ff_wd_difference_energy] at he
  simp only [← omegaHaarCompletion_pair_self,branch_pair p v b c d l hc] at he
  rw [add_assoc,add_assoc (B p i i+B p j j) (-(B p i j+B p i j))] at he
  have he' := congrArg (fun z : F => -(B p i i+B p j j)+z) he
  rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at he'
  exact he'

theorem side (hc : c ≠ d) (hu : additive_isometry p δ U)
    {x : X} {a : Bool} {i j : H p}
    (hi : Routes p v b c d l U x a i) (hj : Routes p v b c d l U x a j) :
    δ (U (i,x)).2 (U (j,x)).2 = δ x x := by
  have h := budget p v b c d l δ U hc hu hi hj
  dsimp only at h
  rw [branch_pair p v b c d l hc] at h
  have h' := congrArg (fun z : F => (B p i j+B p i j)+z) h
  rwa [← add_assoc,add_neg_cancel,zero_add,← add_assoc,add_neg_cancel,zero_add] at h'

/-- The two control inputs may differ arbitrarily. Each is reused on the vacuum
and on one common pulse. Auxiliary outputs can depend on both port and control.
The only extra laws for the auxiliary squared distance are zero on the
diagonal and invariance under changes of representatives at distance zero. -/
theorem routing_cross (hc : c ≠ d) (hu : additive_isometry p δ U)
    (hz : ∀ x, δ x x = 𝟘)
    (he : ∀ x x' y y', δ x x' = 𝟘 → δ y y' = 𝟘 → δ x y = δ x' y')
    (x y : X) (i : H p)
    (a : Routes p v b c d l U x false (Z p))
    (f : Routes p v b c d l U y true (Z p))
    (u : Routes p v b c d l U x false i)
    (w : Routes p v b c d l U y true i) :
    B p (selectedPort p v b c d l false i) (selectedPort p v b c d l true i) +
      B p (selectedPort p v b c d l false i) (selectedPort p v b c d l true i) =
      B p i i + B p i i := by
  have h₀ := budget p v b c d l δ U hc hu a f
  dsimp only at h₀
  change -(B p (Z p) _ + B p (Z p) _) + _ = _ at h₀
  simp only [omegaHaarCompletion_pair_zero_left,zero_add,neg_zero] at h₀
  have h₁ := budget p v b c d l δ U hc hu u w
  dsimp only at h₁
  have e := he _ _ _ _ ((side p v b c d l δ U hc hu u a).trans (hz x))
    ((side p v b c d l δ U hc hu w f).trans (hz y))
  rw [e,h₀] at h₁
  have h₂ := congrArg (fun z : F => -(z + -δ x y)) h₁
  rwa [add_assoc,add_neg_cancel,add_zero,neg_neg,add_assoc,add_neg_cancel,add_zero,neg_neg] at h₂

theorem impossible (hc : c ≠ d) (hu : additive_isometry p δ U)
    (hz : ∀ x, δ x x = 𝟘)
    (he : ∀ x x' y y', δ x x' = 𝟘 → δ y y' = 𝟘 → δ x y = δ x' y')
    (x y : X)
    (a : Routes p v b c d l U x false (Z p))
    (f : Routes p v b c d l U y true (Z p))
    (u : Routes p v b c d l U x false (incoming p v b d))
    (w : Routes p v b c d l U y true (incoming p v b d)) : False := by
  have h := routing_cross p v b c d l δ U hc hu hz he x y _ a f u w
  have hi : B p (incoming p v b d) (incoming p v b d) = 𝟙 := (ff_buffer_arm_gram p v b d).1 o
  rw [held_and_released_orthogonal p v b c d l hc,hi,zero_add] at h
  have q := TreeR.add_lt_add_right (𝟙:F) TreeR.zero_lt_one
  rw [zero_add] at q
  have qq := TreeR.lt_trans TreeR.zero_lt_one q
  rw [← h] at qq
  exact TreeR.lt_irrefl _ qq


local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy

def omegaDist (a b : H p) := E p (D p a b)

theorem omega_zero (a b : H p) : omegaDist p a b = 𝟘 ↔ a = b := by
  rw [omegaDist,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_definite,
      omegaHaarCompletion_difference_zero_iff]

variable (r : N) (A : H p × H r → H p × H r)

private theorem add_both (z z' : H p) (e e' : H r) :
    E p (D p z z') + omegaDist r e e' =
      (B p z z + B r e e) + (B p z' z' + B r e' e') +
      -((B p z z' + B r e e') + (B p z z' + B r e e')) := by
  rw [omegaDist,ff_wd_difference_energy,ff_wd_difference_energy]
  simp only [← omegaHaarCompletion_pair_self]
  rw [add_add_add_comm (B p z z + B p z' z'),add_add_add_comm (B p z z),
      ← neg_add,add_add_add_comm (B p z z')]

/-- Specialization to a second copy of the established Hilbert space.
No assumptions on the outgoing controller are needed. -/
theorem impossible_omega (hc : c ≠ d)
    (hu : ∀ i j, B p (A i).1 (A j).1 + B r (A i).2 (A j).2 =
        B p i.1 j.1 + B r i.2 j.2)
    (x y : H r)
    (a : Routes p v b c d l A x false (Z p))
    (f : Routes p v b c d l A y true (Z p))
    (u : Routes p v b c d l A x false (incoming p v b d))
    (w : Routes p v b c d l A y true (incoming p v b d)) : False := by
  have iso : additive_isometry p (omegaDist r) A := by
    intro i j
    rw [add_both,add_both,hu,hu,hu]
  apply impossible p v b c d l (omegaDist r) A hc iso _ _ x y a f u w
  · intro j
    exact (omega_zero r j j).mpr rfl
  · intro j j' k k' hj hk
    rw [(omega_zero r j j').mp hj, (omega_zero r k k').mp hk]

end CNNA.PaperEPortController
