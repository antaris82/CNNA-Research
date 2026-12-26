import Phase3_0264.FullReturn
import Phase3_0264.SixArm

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.InfiniteBlocks

local notation "N" => OmegaNode TreeN.zero
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local infix:50 " ≤ₚ " => TreeN.PathLE
variable (p : N) (c : Site)
local notation "Q" => FullReturn.inletCut c.toPorts

def trim (x : V p) (l : TreeN) := omegaHaarCompletion_residual p (Q l) x
local notation "Y" => trim p c

theorem small_error (x : V p) (a : TreeN) :
    ∃ m, ∀ l, m ≤ₚ l → E p (D p x (Y x l)) ≤ ofQ (eps (K := QStar) a) := by
    obtain ⟨m,hm⟩ := ff_tail_uniform_sector p x a
    refine ⟨m,fun l hl => ?_⟩
    have hh : D p x (Y x l) = P p (Q l) x := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        have h₀ := omegaHaarCompletion_residual_decompose p (Q l) x
        have he : B p z (P p (Q l) x) + B p z (Y x l) = B p z x := by
            rw [← omegaHaarCompletion_pair_add_right]
            exact congrArg (B p z) h₀
        rw [omegaHaarCompletion_pair_difference_right,← he,add_assoc,add_neg_cancel,add_zero]
    rw [hh]
    apply hm
    unfold FullReturn.inletCut FFLateralSite.node
    rw [ff_tail_arm_depth]
    exact TreeN.lt_of_le_of_lt hl (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self l) (TreeN.le_add _ _))

end CNNA.InfiniteBlocks

open CNNA.InfiniteBlocks (small_error trim)

namespace CNNA.IsometricLimit

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 300000

variable (p : N)

theorem distance (U : V p → V p) (h : ∀ x y, B p (U x) (U y) = B p x y) (x y : V p) :
    E p (D p (U x) (U y)) = E p (D p x y) := by
    simp only [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,h]

theorem reduced (U : V p → V p) (h : ∀ x y, B p (U x) (U y) = B p x y)
    (x y : V p) (a : OmegaHaarAnchorIndex) :
    E p (D p (P p a (U x)) (P p a (U y))) ≤ E p (D p x y) := by
    rw [← omegaHaarCompletion_reminimize_difference,← distance p U h x y]
    exact omegaHaarCompletion_reminimize_energy_le p a _

theorem dark (U : V p → V p) (h : ∀ x y, B p (U x) (U y) = B p x y)
    (r u : V p) (a : OmegaHaarAnchorIndex) (hr : P p a (U r) = Z p) :
    E p (P p a (U (A p r u))) ≤ E p u := by
    have hu : D p (A p r u) r = u := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            add_comm (B p z r),add_assoc,add_neg_cancel,add_zero]
    have hz (v : V p) : D p v (Z p) = v := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
            neg_zero,add_zero]
    have hh := reduced p U h (A p r u) r a
    rwa [hr,hu,hz] at hh

theorem meter (U : V p → V p) (h : ∀ x y, B p (U x) (U y) = B p x y)
    (x y v : V p) (hv : B p v v = 𝟙) :
    let a := B p v (U x) + - B p v (U y)
    a*a ≤ E p (D p x y) := by
    let d := D p (U x) (U y)
    let w := omegaHaarCompletion_scale p (B p v d) v
    have h₁ : B p w d = B p v d * B p v d := by unfold w; rw [omegaHaarCompletion_pair_scale_left]
    have h₂ : B p w w = B p v d * B p v d := by
        unfold w
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hv,mul_one]
    have hh := omegaHaarCompletion_energy_nonneg p (D p d w)
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right p d d w,omegaHaarCompletion_pair_difference_right p w d w,
        omegaHaarCompletion_pair_comm p d w,h₁,h₂,add_neg_cancel,neg_zero,add_zero,
        omegaHaarCompletion_pair_self] at hh
    have ht := (TreeR.nonneg_iff _).1 hh
    unfold d at ht
    rw [distance p U h,omegaHaarCompletion_pair_difference_right] at ht
    exact ht

variable (c : Site) (b : TreeN)
local notation "T" => round p c.toPorts b
local notation "L" => UnaryPath.iterate T
local notation "Y" => trim p c

theorem rounds (n : TreeN) (x y : V p) : B p (L n x) (L n y) = B p x y := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        change B p (T (L n x)) (T (L n y)) = _
        rw [round_pair,ih]

theorem all_future (x : V p) (k : TreeN) :
    ∃ m, ∀ l, m ≤ₚ l → ∀ n : TreeN,
        (∀ a, E p (D p (P p a (L n x)) (P p a (L n (Y x l)))) ≤ ofQ (eps (K := QStar) k)) ∧
        ∀ v, B p v v = 𝟙 →
            let z := B p v (L n x) + -B p v (L n (Y x l))
            z*z ≤ ofQ (eps (K := QStar) k) := by
    obtain ⟨m,hm⟩ := small_error p c x k
    exact ⟨m,fun l hl n =>
        ⟨fun a => TreeR.le_trans (reduced p _ (rounds p c b n) x (Y x l) a) (hm l hl),
            fun v hv => TreeR.le_trans (meter p _ (rounds p c b n) x (Y x l) v hv) (hm l hl)⟩⟩

end CNNA.IsometricLimit
