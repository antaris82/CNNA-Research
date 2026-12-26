import Phase3_0212.NativeRingCertificate
import Phase3_0264.IsometricLimit
import Phase3_0264.LiveDischarge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.SixArm (Site)
open CNNA.InfiniteBlocks (trim small_error)
open CNNA.LoadedContact (pulse loaded)
open CNNA.Radiative (orbit autonomous_release)

namespace CNNA.PairBudget

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_residual
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site) (b : TreeN)

theorem split (x : V p) (a : OmegaHaarAnchorIndex) :
    E p x = E p (R p a x) + E p (D p x (R p a x)) := by
    have h : D p x (R p a x) = P p a x := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        have h₁ : B p z (P p a x) + B p z (R p a x) = B p z x := by
            rw [← omegaHaarCompletion_pair_add_right,omegaHaarCompletion_residual_decompose]
        rw [omegaHaarCompletion_pair_difference_right,← h₁,add_assoc,add_neg_cancel,add_zero]
    rw [h,add_comm]
    exact omegaHaarCompletion_reminimize_pythagoras p a x

theorem separation (x y : V p) :
    E p (D p x y) = (E p x + -B p x y) + -(B p x y + -E p y) := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p y x,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

private theorem squares (r u t : F) :
    ((r+u) + -(r+u)) + -((r+u) + -(r+u+t)) = t ∧
    ((r+u) + -u) + -(u + -(r+u+t)) = t+(r+r) := by
    constructor
    · let pr := PE.var o
      let pu := PE.var (s o)
      let pt := PE.var (s (s o))
      exact fast_sound (lookup [r,u,t]) (show fastCheck
          (((pr+pu) + -(pr+pu)) + -((pr+pu) + -(pr+pu+pt))) pt = true from by decide +kernel)
    · let pr := PE.var o
      let pu := PE.var (s o)
      let pt := PE.var (s (s o))
      exact fast_sound (lookup [r,u,t]) (show fastCheck
          (((pr+pu) + -pu) + -(pu + -(pr+pu+pt))) (pt+(pr+pr)) = true from by decide +kernel)

theorem actual_distances (r u t : F) (ht : u*t = 𝟙) (d n : TreeN) :
    let x := loaded p c r u
    let y := pulse p c r u t d
    let U := fun z => orbit p c b z (s (s d)+n)
    E p (D p x y) = t*t ∧ E p (D p (U x) (U y)) = t*t+(r*r+r*r) := by
    obtain ⟨h₀,h₁,_,_,_,h₂,h₃⟩ := autonomous_release p c b r u t ht d
    have hx := (h₀ o).2.1
    have hy := h₁ o
    change E p (loaded p c r u) = _ at hx
    change E p (pulse p c r u t d) = _ at hy
    dsimp only
    constructor
    · rw [separation,hx,hy,h₂]
      exact (squares (r*r) (u*u) (t*t)).1
    · rw [separation,(h₀ (s (s d)+n)).2.1,h₁,h₃]
      exact (squares (r*r) (u*u) (t*t)).2

theorem budget (x y : V p) (a z : OmegaHaarAnchorIndex) (U : V p → V p)
    (hu : ∀ v w, B p (U v) (U w) = B p v w) :
    E p (R p a (D p x y)) + E p (D p (D p x y) (R p a (D p x y))) =
    E p (D p (P p z (U x)) (P p z (U y))) + E p (R p z (D p (U x) (U y))) := by
    rw [← split,← IsometricLimit.distance p U hu x y,← omegaHaarCompletion_reminimize_difference]
    exact omegaHaarCompletion_reminimize_pythagoras p z _

theorem cost (r u t : F) (ht : u*t = 𝟙) (d n : TreeN)
    (x y : V p) (l : TreeN) (z : OmegaHaarAnchorIndex) (U : V p → V p)
    (hu : ∀ v w, B p (U v) (U w) = B p v w)
    (hin : E p (trim p c (D p x y) l) =
        E p (D p (loaded p c r u) (pulse p c r u t d)))
    (hout : E p (D p (P p z (U x)) (P p z (U y))) =
        E p (D p (orbit p c b (loaded p c r u) (s (s d)+n))
            (orbit p c b (pulse p c r u t d) (s (s d)+n)))) :
    E p (D p (D p x y) (trim p c (D p x y) l)) =
        (r*r+r*r) + E p (R p z (D p (U x) (U y))) := by
    obtain ⟨hi,ho⟩ := actual_distances p c b r u t ht d n
    have h := budget p x y (FullReturn.inletCut c.toPorts l) z U hu
    unfold trim at hin ⊢
    rw [hin,hi,hout,ho,add_assoc (t*t)] at h
    exact CRing.add_left_cancel h

theorem fixed_pair (δ t : F) (hr : 𝟘 < δ) (x y : V p) :
    ∃ m, ∀ l, m ≤ₚ l → E p (trim p c (D p x y) l) ≤ t*t →
    ∀ (U : V p → V p), (∀ v w, B p (U v) (U w) = B p v w) →
    ∀ z, E p (D p (P p z (U x)) (P p z (U y))) < t*t + δ := by
    obtain ⟨w,hw,hw'⟩ := TreeR.exists_rat_between hr
    rw [← ofQ_zero] at hw
    obtain ⟨i,hi⟩ := TOField.exists_eps_lt (TreeR.lt_of_ofQ_lt hw)
    obtain ⟨m,hm⟩ := small_error p c (D p x y) i
    refine ⟨m,fun l hl h U hu z => ?_⟩
    have ht := TreeR.lt_of_le_of_lt (hm l hl) (TreeR.lt_trans (ofQ_lt_ofQ hi) hw')
    have bound := IsometricLimit.reduced p U hu x y z
    rw [split p (D p x y) (FullReturn.inletCut c.toPorts l)] at bound
    exact TreeR.lt_of_le_of_lt (TreeR.le_trans bound (TreeR.add_le_add_right _ h))
        (by rw [add_comm (t*t),add_comm (t*t) δ]; exact TreeR.add_lt_add_right _ ht)

theorem dark_output (δ t : F) (hδ : 𝟘 < δ) (x y : V p) :
    ∃ m, ∀ l, m ≤ₚ l → E p (trim p c (D p x y) l) ≤ t*t →
    ∀ (U : V p → V p), (∀ v w, B p (U v) (U w) = B p v w) →
    ∀ z, P p z (U y) = omegaHaarCompletion_zero p →
        E p (P p z (U x)) < t*t + δ := by
    obtain ⟨m,hm⟩ := fixed_pair p c δ t hδ x y
    refine ⟨m,fun l hl hi U hu z hz => ?_⟩
    have hh := hm l hl hi U hu z
    have he : D p (P p z (U x)) (P p z (U y)) = P p z (U x) := by
        apply omegaHaarCompletion_pair_ext p
        intro v
        rw [omegaHaarCompletion_pair_difference_right,hz,omegaHaarCompletion_pair_zero_right,
            neg_zero,add_zero]
    rwa [he] at hh

end CNNA.PairBudget
