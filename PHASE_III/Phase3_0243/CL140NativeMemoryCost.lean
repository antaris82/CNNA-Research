import Phase3_0185.GenesisDRPReadyCapacity
import Phase3_0185.GenesisDRPMetastability
import Phase3_0201.FoilProtectedOverlap

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.PaperFMemoryCost

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "K" => OmegaHaarAnchorIndex
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => ffDRPRegisterCut
local notation "W" => ffDRPProtectedRounds

theorem unretained_part (p : N) (old target : K)
    (hd : ∀ v, P p target (P p old v) = Z p) (x y : H p) :
    P p target (A p x y) = P p target (A p x (Q p old y)) := by
    have hu := congrArg (P p target) (omegaHaarCompletion_residual_decompose p old y)
    rw [omegaHaarCompletion_reminimize_add,hd,omegaHaarCompletion_zero_add] at hu
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_add,hu]

theorem retained_silent (p : N) (old target : K)
    (hd : ∀ v, P p target (P p old v) = Z p) (x y : H p)
    (hy : E p (P p old y) = E p y) :
    P p target (A p x y) = P p target x := by
    have he := omegaHaarCompletion_reminimize_pythagoras p old y
    rw [hy] at he
    have hz : E p (Q p old y) = 𝟘 := add_left_cancel (he.symm.trans (add_zero _).symm)
    have hq : Q p old y = Z p := omegaHaarNamedEnergyCompletion_pinned_injective p
        (((omegaHaarCompletion_energy_zero_iff p _).mp hz).trans (omegaHaarCompletion_zero_pinned p).symm)
    rw [unretained_part p old target hd,hq,omegaHaarCompletion_add_zero]

theorem leakage_orthogonal (p : N) (old : K) (x y : H p)
    (ho : B p x y = 𝟘) (hx : P p old x = Z p) :
    B p x (Q p old y) = 𝟘 := by
    have he := congrArg (B p x) (omegaHaarCompletion_residual_decompose p old y)
    rw [omegaHaarCompletion_pair_add_right,← omegaHaarCompletion_reminimize_selfAdjoint,
      hx,omegaHaarCompletion_pair_zero_left,zero_add,ho] at he
    exact he

theorem full_cost (p : N) (old target : K)
    (hd : ∀ v, P p target (P p old v) = Z p) (x y : H p)
    (ho : B p x y = 𝟘) (hx : P p old x = Z p)
    (hz : P p target (A p x y) = Z p) :
    E p (P p target x) * E p x ≤ E p (Q p target x) * E p (Q p old y) := by
    rw [unretained_part p old target hd] at hz
    exact ff_drp_complete_depletion_energy p target x (Q p old y)
      (leakage_orthogonal p old x y ho hx) hz

theorem leakage_budget (p : N) (old : K) (y : H p) (ε : F)
    (h : E p y ≤ E p (P p old y) + ε) :
    E p (Q p old y) ≤ ε := by
    rw [omegaHaarCompletion_reminimize_pythagoras p old y] at h
    have he := TreeR.add_le_add_left (-(E p (P p old y))) h
    rw [← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at he
    exact he

theorem partial_cost (p : N) (old target : K)
    (hd : ∀ v, P p target (P p old v) = Z p) (x y : H p) (ε : F)
    (h : E p y ≤ E p (P p old y) + ε) :
    let b := E p (P p target x)
    let w := E p (P p target (A p x y))
    (w + -b) * (w + -b) ≤ ε * ((w+w)+(b+b)) := by
    dsimp only
    rw [unretained_part p old target hd]
    have hi := ff_drp_trigger_delta_local_bound p target (fun z => z) (fun _ _ => rfl)
        (fun z => TreeR.le_refl (E p z)) x (Q p old y)
    let b := E p (P p target x)
    let w := E p (P p target (A p x (Q p old y)))
    have hn (z : H p) : 𝟘 ≤ E p z + E p z := by
      have hh := TreeR.add_le_add (omegaHaarCompletion_energy_nonneg p z)
          (omegaHaarCompletion_energy_nonneg p z)
      rw [zero_add] at hh
      exact hh
    have hpos : 𝟘 ≤ (w+w)+(b+b) := by
      have hh := TreeR.add_le_add (hn (P p target (A p x (Q p old y)))) (hn (P p target x))
      rw [zero_add] at hh
      exact hh
    have ht := TreeR.mul_le_mul_of_nonneg_left hpos (leakage_budget p old y ε h)
    rw [mul_comm _ ε,mul_comm _ (E p (Q p old y))] at ht
    exact TreeR.le_trans hi ht

theorem trajectory_cost (p : N) (old target : K)
    (hd : ∀ v, P p target (P p old v) = Z p) (x y : H p) (T : H p → H p)
    (ha : ∀ u v, T (A p u v) = A p (T u) (T v))
    (hi : ∀ u v, B p (T u) (T v) = B p u v)
    (ho : B p x y = 𝟘) (hx : P p old (T x) = Z p)
    (ε : F) (h : E p y ≤ E p (P p old (T y)) + ε)
    (hz : P p target (T (A p x y)) = Z p) :
    E p (P p target (T x)) * E p x ≤ E p (Q p target (T x)) * ε := by
    have hu (z : H p) : E p (T z) = E p z := by
      rw [← omegaHaarCompletion_pair_self,hi,omegaHaarCompletion_pair_self]
    rw [ha] at hz
    have hf := full_cost p old target hd (T x) (T y) ((hi x y).trans ho) hx hz
    rw [hu x] at hf
    exact TreeR.le_trans hf (TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p _)
      (leakage_budget p old (T y) ε (by rw [hu y]; exact h)))

theorem register_lock (p : N) (g : FFLateralSite) (x y : H p)
    (T : H p → H p) (ha : ∀ u v, T (A p u v) = A p (T u) (T v))
    (hi : ∀ u, E p (T u) = E p u)
    (hy : E p (P p (C g true) (T y)) = E p y) :
    P p (C g false) (T (A p x y)) = P p (C g false) (T x) := by
    rw [ha]
    exact retained_silent p _ _ (ff_foil_record_cross_cuts p g) _ _ (hy.trans (hi y).symm)

theorem register_budget (p : N) (g : FFLateralSite) (x y : H p)
    (T : H p → H p) (ha : ∀ u v, T (A p u v) = A p (T u) (T v))
    (hi : ∀ u, E p (T u) = E p u)
    (ε : F) (hy : E p y ≤ E p (P p (C g true) (T y)) + ε) :
    let b := E p (P p (C g false) (T x))
    let w := E p (P p (C g false) (T (A p x y)))
    (w + -b) * (w + -b) ≤ ε * ((w+w)+(b+b)) := by
    rw [ha]
    exact partial_cost p _ _ (ff_foil_record_cross_cuts p g) (T x) (T y) ε
      (by rw [hi]; exact hy)

theorem autonomous_lock (p : N) (g : FFLateralSite) (hg : g.arity = o)
    (f n j : TreeN) (d : F) (x : H p) :
    let y := ffDRPStored p g 𝟘 d (s (s j))
    P p (C g false) (W p g f (A p x y) n) = P p (C g false) (W p g f x n) := by
    let y := ffDRPStored p g 𝟘 d (s (s j))
    have hr : ∃ k, W p g f y n = ffDRPStored p g 𝟘 d (s (s k)) := by
      induction n with
      | nil => exact ⟨j,rfl⟩
      | cons r n ih =>
          cases r
          obtain ⟨k,hk⟩ := ih
          refine ⟨s (s k),?_⟩
          rw [show W p g f _ (UnitChild.only :: n) = _ from ff_drp_protected_rounds_succ p g f _ n,
            hk,ff_drp_protected_retains p g hg]
    have hl : P p (C g true) (W p g f y n) = W p g f y n := by
      obtain ⟨k,hk⟩ := hr
      rw [hk,(ff_drp_fixed_register_reads p g _ _ _).2,ffDRPStored,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_zero_add]
    exact register_lock p g x y (fun z => W p g f z n)
      (fun a b => ff_drp_protected_rounds_add p g f a b n)
      (fun a => ff_drp_protected_rounds_energy p g hg f a n)
      ((congrArg (E p) hl).trans (ff_drp_protected_rounds_energy p g hg f y n))

theorem miss_cost (w b t ε : F) (he : 𝟘 ≤ ε)
    (hh : (w + -b) * (w + -b) ≤ ε * ((w+w)+(b+b)))
    (hw : w ≤ t) (ht : t ≤ b) :
    (b + -t) * (b + -t) ≤ ε * ((t+t)+(b+b)) := by
    have hu := TreeR.add_le_add_right (-t) ht
    rw [add_neg_cancel] at hu
    have hc := TreeR.add_le_add_left (-w) hw
    rw [neg_add_cancel] at hc
    have hd := TreeR.add_le_add_right (b + -t) hc
    rw [zero_add,add_assoc (-w) t,add_comm b (-t),← add_assoc t,add_neg_cancel,zero_add,
      add_comm (-w) b,add_comm (-t) b] at hd
    have h₁ := TreeR.mul_le_mul_of_nonneg_left hu hd
    have h₂ := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans hu hd) hd
    rw [mul_comm (b + -w) (b + -t)] at h₂
    have hm : b + -w = -(w + -b) := by rw [neg_add,neg_neg,add_comm]
    have hs := TreeR.le_trans h₁ h₂
    rw [hm,neg_mul_neg] at hs
    exact TreeR.le_trans (TreeR.le_trans hs hh)
      (TreeR.mul_le_mul_of_nonneg_left he
        (TreeR.add_le_add_right (b+b) (TreeR.add_le_add hw hw)))

theorem register_threshold_survives (p : N) (g : FFLateralSite) (x y : H p)
    (T : H p → H p) (ha : ∀ u v, T (A p u v) = A p (T u) (T v))
    (hi : ∀ u, E p (T u) = E p u)
    (ε t : F) (hy : E p y ≤ E p (P p (C g true) (T y)) + ε) :
    let b := E p (P p (C g false) (T x))
    t ≤ b → ε * ((t+t)+(b+b)) < (b + -t) * (b + -t) →
    t ≤ E p (P p (C g false) (T (A p x y))) := by
    intro b ht hl
    have he := TreeR.le_trans (omegaHaarCompletion_energy_nonneg p _)
      (leakage_budget p (C g true) (T y) ε (by rw [hi]; exact hy))
    apply TreeR.le_of_not_lt
    intro hw
    exact TreeR.not_lt_of_le (miss_cost _ b t ε he (register_budget p g x y T ha hi ε hy)
      (TreeR.le_of_lt hw) ht) hl

end CNNA.PaperFMemoryCost
