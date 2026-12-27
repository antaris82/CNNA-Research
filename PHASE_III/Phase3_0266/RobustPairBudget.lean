import Phase3_0266.VanishingDark

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.InfiniteBlocks (trim)

namespace CNNA.PairBudget

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 450000

variable (p : N) (c : Site)

theorem robust_cost (x y : V p) (r t e : F) (l : TreeN) (z : OmegaHaarAnchorIndex)
    (U : V p → V p) (hu : ∀ v w, B p (U v) (U w) = B p v w)
    (hi : E p (trim p c (D p x y) l) ≤ t*t)
    (ho : t*t+(r*r+r*r) ≤ E p (D p (P p z (U x)) (P p z (U y)))+e) :
    r*r+r*r ≤ E p (D p (D p x y) (trim p c (D p x y) l))+e := by
    have h := IsometricLimit.reduced p U hu x y z
    rw [split p (D p x y) (FullReturn.inletCut c.toPorts l)] at h
    unfold trim at hi ⊢
    have h' := TreeR.le_trans h (TreeR.add_le_add_right _ hi)
    have h₁ := TreeR.le_trans ho (TreeR.add_le_add_right e h')
    rw [add_assoc (t*t)] at h₁
    have h₂ := TreeR.add_le_add_right (-(t*t)) h₁
    rw [add_comm (t*t) _,add_assoc,add_neg_cancel,add_zero,
        add_comm (t*t) _,add_assoc,add_neg_cancel,add_zero] at h₂
    exact h₂

theorem robust_fixed (x y : V p) (r t e δ : F) (hδ : 𝟘 < δ)
    (he : e+δ ≤ r*r+r*r) :
    ∃ m, ∀ l, m ≤ₚ l → E p (trim p c (D p x y) l) ≤ t*t →
      ∀ (U : V p → V p), (∀ v w, B p (U v) (U w) = B p v w) →
      ∀ z, E p (D p (P p z (U x)) (P p z (U y)))+e < t*t+(r*r+r*r) := by
    obtain ⟨m,hm⟩ := fixed_pair p c δ t hδ x y
    refine ⟨m,fun l hl hi U hu z => ?_⟩
    have h := TreeR.add_lt_add_right e (hm l hl hi U hu z)
    rw [add_assoc (t*t),add_comm δ e] at h
    exact TreeR.lt_of_lt_of_le h (TreeR.add_le_add_left _ he)

end CNNA.PairBudget
