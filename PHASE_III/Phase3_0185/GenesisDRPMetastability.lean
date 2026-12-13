import Phase3_0184.GenesisDRPProtectedBridge
import ConsolidatedR61.HaarCauchySchwarz

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open Energy

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale

private theorem drp_diff_add_cancel (p : N) (x u : H p) :
    D p (A p x u) x = u := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
        add_comm (B p z x) (B p z u),add_assoc,add_neg_cancel,add_zero]

private theorem drp_energy_delta_pair (p : N) (x y : H p) :
    E p y + -E p x = B p (D p y x) (A p y x) := by
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_comm p x y]
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,neg_add,
        add_assoc (E p y),← add_assoc (B p y x),add_neg_cancel,zero_add]

private theorem drp_sum_energy_le (p : N) (x y : H p) :
    E p (A p x y) ≤ (E p x + E p x) + (E p y + E p y) := by
    rw [← omegaHaarCompletion_parallelogram]
    have hh := TreeR.add_le_add_right (E p (A p x y)) (omegaHaarCompletion_energy_nonneg p (D p x y))
    rwa [zero_add] at hh

def ffDRPCutEnergy (p : N) (a : OmegaHaarAnchorIndex) (T : H p → H p) (x : H p) : R :=
    E p (P p a (T x))

def ffDRPTriggerDelta (p : N) (a : OmegaHaarAnchorIndex) (T : H p → H p) (r u : H p) : R :=
    ffDRPCutEnergy p a T (A p r u) + -ffDRPCutEnergy p a T r

theorem ff_drp_trigger_vector_change (p : N) (a : OmegaHaarAnchorIndex) (T : H p → H p)
    (hadd : ∀ x y, T (A p x y) = A p (T x) (T y)) (r u : H p) :
    D p (P p a (T (A p r u))) (P p a (T r)) = P p a (T u) := by
    rw [hadd,omegaHaarCompletion_reminimize_add,drp_diff_add_cancel]

theorem ff_drp_dark_ready_no_release (p : N) (a : OmegaHaarAnchorIndex) (T : H p → H p)
    (hadd : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hE : ∀ x, E p (T x) ≤ E p x) (r u : H p) (hd : P p a (T r) = Z p) :
    ffDRPCutEnergy p a T (A p r u) = ffDRPCutEnergy p a T u ∧
        ffDRPCutEnergy p a T (A p r u) ≤ E p u := by
    have hr : ffDRPCutEnergy p a T (A p r u) = ffDRPCutEnergy p a T u := by
        unfold ffDRPCutEnergy
        rw [hadd,omegaHaarCompletion_reminimize_add,hd,omegaHaarCompletion_zero_add]
    refine ⟨hr,?_⟩
    rw [hr]
    exact TreeR.le_trans (omegaHaarCompletion_reminimize_energy_le p a (T u)) (hE u)

theorem ff_drp_trigger_delta_local_bound (p : N) (a : OmegaHaarAnchorIndex) (T : H p → H p)
    (hadd : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hE : ∀ x, E p (T x) ≤ E p x) (r u : H p) :
    let k := ffDRPTriggerDelta p a T r u
    let x := ffDRPCutEnergy p a T r
    let y := ffDRPCutEnergy p a T (A p r u)
    k*k ≤ E p u * ((y+y)+(x+x)) := by
    dsimp only
    unfold ffDRPTriggerDelta ffDRPCutEnergy
    let v := P p a (T (A p r u))
    let w := P p a (T r)
    let e := P p a (T u)
    change (E p v + -E p w)*(E p v + -E p w) ≤ E p u * ((E p v+E p v)+(E p w+E p w))
    rw [drp_energy_delta_pair]
    have hc := r61C_haarPair_cauchySchwarz p (D p v w) (A p v w)
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self] at hc
    have heq : D p v w = e := ff_drp_trigger_vector_change p a T hadd r u
    rw [heq] at hc ⊢
    have he : E p e ≤ E p u := TreeR.le_trans (omegaHaarCompletion_reminimize_energy_le p a (T u)) (hE u)
    have h₁ : E p e * E p (A p v w) ≤ E p u * E p (A p v w) := by
        rw [mul_comm (E p e),mul_comm (E p u)]
        exact TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p _) he
    exact TreeR.le_trans (TreeR.le_trans hc h₁)
        (TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p u) (drp_sum_energy_le p v w))

theorem ff_drp_trigger_delta_uniform_bound (p : N) (a : OmegaHaarAnchorIndex) (T : H p → H p)
    (hadd : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hE : ∀ x, E p (T x) ≤ E p x) (r u : H p) :
    let k := ffDRPTriggerDelta p a T r u
    k*k ≤ E p u * ((E p (A p r u)+E p (A p r u))+(E p r+E p r)) := by
    dsimp only
    have hr : ffDRPCutEnergy p a T r ≤ E p r :=
        TreeR.le_trans (omegaHaarCompletion_reminimize_energy_le p a _) (hE r)
    have hu : ffDRPCutEnergy p a T (A p r u) ≤ E p (A p r u) :=
        TreeR.le_trans (omegaHaarCompletion_reminimize_energy_le p a _) (hE (A p r u))
    exact TreeR.le_trans (ff_drp_trigger_delta_local_bound p a T hadd hE r u)
        (TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p u)
            (TreeR.add_le_add (TreeR.add_le_add hu hu) (TreeR.add_le_add hr hr)))

theorem ff_drp_protected_rounds_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) (n : TreeN) :
    ffDRPProtectedRounds p g f (A p x y) n =
        A p (ffDRPProtectedRounds p g f x n) (ffDRPProtectedRounds p g f y n) := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        change ffDRPProtectedRound p g f (ffDRPProtectedRounds p g f (A p x y) n) =
          A p (ffDRPProtectedRound p g f (ffDRPProtectedRounds p g f x n))
            (ffDRPProtectedRound p g f (ffDRPProtectedRounds p g f y n))
        rw [ih,ff_drp_protected_round_add]

theorem ff_drp_autonomous_trigger_uniform_bound (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (a : OmegaHaarAnchorIndex) (r u : H p) (n : TreeN) :
    let T := fun x => ffDRPProtectedRounds p g f x n
    let k := ffDRPTriggerDelta p a T r u
    k*k ≤ E p u * ((E p (A p r u)+E p (A p r u))+(E p r+E p r)) := by
    dsimp only
    exact ff_drp_trigger_delta_uniform_bound p a _
        (fun x y => ff_drp_protected_rounds_add p g f x y n)
        (fun x => show E p (ffDRPProtectedRounds p g f x n) ≤ E p x from by rw [ff_drp_protected_rounds_energy p g h f x n]; exact TreeR.le_refl _) r u

theorem ff_drp_autonomous_dark_ready_bound (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (a : OmegaHaarAnchorIndex) (r u : H p) (n : TreeN)
    (hd : P p a (ffDRPProtectedRounds p g f r n) = Z p) :
    let T := fun x => ffDRPProtectedRounds p g f x n
    ffDRPCutEnergy p a T (A p r u) = ffDRPCutEnergy p a T u ∧
        ffDRPCutEnergy p a T (A p r u) ≤ E p u := by
    dsimp only
    exact ff_drp_dark_ready_no_release p a _
        (fun x y => ff_drp_protected_rounds_add p g f x y n)
        (fun x => show E p (ffDRPProtectedRounds p g f x n) ≤ E p x from by rw [ff_drp_protected_rounds_energy p g h f x n]; exact TreeR.le_refl _) r u hd

theorem ff_drp_release_requires_finite_trigger (p : N) (a : OmegaHaarAnchorIndex) (T : H p → H p)
    (hadd : ∀ x y, T (A p x y) = A p (T x) (T y))
    (hE : ∀ x, E p (T x) ≤ E p x) (r u : H p) (q M : R)
    (hq : 𝟘 ≤ q) (hgain : q ≤ ffDRPTriggerDelta p a T r u)
    (hr : E p r ≤ M) (hru : E p (A p r u) ≤ M) :
    q*q ≤ E p u * ((M+M)+(M+M)) := by
    let k := ffDRPTriggerDelta p a T r u
    have hk : 𝟘 ≤ k := TreeR.le_trans hq hgain
    have hs : q*q ≤ k*k := by
        have h₁ := TreeR.mul_le_mul_of_nonneg_left hq hgain
        have h₂ := TreeR.mul_le_mul_of_nonneg_left hk hgain
        rw [mul_comm k q] at h₂
        exact TreeR.le_trans h₁ h₂
    exact TreeR.le_trans (TreeR.le_trans hs (ff_drp_trigger_delta_uniform_bound p a T hadd hE r u))
        (TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p u)
            (TreeR.add_le_add (TreeR.add_le_add hru hru) (TreeR.add_le_add hr hr)))

theorem ff_drp_autonomous_no_oversized_release (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (a : OmegaHaarAnchorIndex) (r u : H p) (q M : R)
    (hq : 𝟘 ≤ q) (hr : E p r ≤ M) (hru : E p (A p r u) ≤ M)
    (hsmall : E p u * ((M+M)+(M+M)) < q*q) (n : TreeN) :
    ¬ q ≤ ffDRPTriggerDelta p a (fun x => ffDRPProtectedRounds p g f x n) r u := by
    intro hg
    exact (TreeR.not_lt_of_le (ff_drp_release_requires_finite_trigger p a _
        (fun x y => ff_drp_protected_rounds_add p g f x y n)
        (fun x => show E p (ffDRPProtectedRounds p g f x n) ≤ E p x from by rw [ff_drp_protected_rounds_energy p g h f x n]; exact TreeR.le_refl _)
        r u q M hq hg hr hru)) hsmall

theorem ff_drp_memory_delta_same_drive (g : FFLateralSite) (f : TreeN) (a t t' : R) :
    ffDRPNext g f a t + -ffDRPNext g f a t' = (t + -t') * ffRecordSelfAmplitude g f := by
    unfold ffDRPNext
    rw [add_sub_add_left, right_distrib,neg_mul]

theorem ff_drp_memory_delta_after_block (g : FFLateralSite) (f : TreeN) (a u t t' : R) :
    ffDRPNext g f u (ffDRPNext g f a t) + -ffDRPNext g f u (ffDRPNext g f a t') =
        (t + -t') * (ffRecordSelfAmplitude g f * ffRecordSelfAmplitude g f) := by
    rw [ff_drp_memory_delta_same_drive,ff_drp_memory_delta_same_drive,mul_assoc]

private def drpNineQ : QStar :=
    (natCast : TreeN → QStar) ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN)

set_option maxRecDepth 8192 in
theorem ff_drp_binary_ternary_block_relaxation (g : FFLateralSite) (h : g.arity = TreeN.zero) (a u t t' : R) :
    ffDRPNext g TreeN.one u (ffDRPNext g TreeN.one a t) +
        -ffDRPNext g TreeN.one u (ffDRPNext g TreeN.one a t') =
        (t + -t') * ofQ (drpNineQ * eps (K := QStar) ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN)) := by
    let v : QStar := -((natCast : TreeN → QStar) ([UnitChild.only, UnitChild.only, UnitChild.only] : TreeN) *
        eps (K := QStar) ([UnitChild.only, UnitChild.only] : TreeN))
    have hv : ffDRPCQ = v := of_decide_eq_true (inst := decEqK _ _) rfl
    have hvv : v * v = drpNineQ * eps (K := QStar) ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN) :=
        of_decide_eq_true (inst := decEqK _ _) rfl
    have hk : ffDRPCQ * ffDRPCQ = drpNineQ * eps (K := QStar) ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN) := by
        rw [hv,hvv]
    rw [ff_drp_memory_delta_after_block,(ff_drp_binary_ternary_coeffs g h).1,← ofQ_mul,hk]

def ffDRPTrainInputEnergy : List R → R
    | [] => 𝟘
    | a :: xs => a*a + ffDRPTrainInputEnergy xs

private theorem drp_train_before_pair_zero (p : N) (g : FFLateralSite) (k j : TreeN)
    (hj : TreeN.PathLT k j) (xs : List R) :
    B p (ffLateralIn p g k) (ffDRPTrain p g j xs) = 𝟘 := by
    induction xs generalizing j with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons a xs ih =>
        have hn : k ≠ j := fun he => TreeN.lt_irrefl _ (he ▸ hj)
        have h₀ : B p (ffLateralIn p g k) (ffLateralIn p g j) = 𝟘 :=
            (ff_buffer_arm_gram p g.node g.arity g.inlet).2 k j hn
        rw [ffDRPTrain,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
            h₀,ih (TreeN.succ j) (TreeN.lt_of_lt_of_le hj (TreeN.le_of_lt (TreeN.lt_succ_self j))),mul_zero,add_zero]

theorem ff_drp_train_input_energy_exact (p : N) (g : FFLateralSite) (j : TreeN) (xs : List R) :
    E p (ffDRPTrain p g j xs) = ffDRPTrainInputEnergy xs := by
    induction xs generalizing j with
    | nil =>
        rw [ffDRPTrain,ffDRPTrainInputEnergy,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
    | cons a xs ih =>
        let y := ffLateralIn p g j
        let z := ffDRPTrain p g (TreeN.succ j) xs
        have ho : B p y z = 𝟘 := drp_train_before_pair_zero p g j _ (TreeN.lt_succ_self _) xs
        have ho' : B p z y = 𝟘 := by rw [omegaHaarCompletion_pair_comm,ho]
        have hn : B p y y = 𝟙 := (ff_buffer_arm_gram p g.node g.arity g.inlet).1 j
        change E p (A p (S p a y) z) = a*a + ffDRPTrainInputEnergy xs
        rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
            omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
            hn,ho,ho',mul_zero,add_zero,zero_add,mul_one,
            omegaHaarCompletion_pair_self p z]
        exact congrArg (fun t => a*a+t) (ih (TreeN.succ j))

theorem ff_drp_autonomous_train_release_budget (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (f : TreeN) (a : OmegaHaarAnchorIndex) (r : H p) (j : TreeN) (xs : List R) (q M : R)
    (hq : 𝟘 ≤ q) (hr : E p r ≤ M) (hru : E p (A p r (ffDRPTrain p g j xs)) ≤ M)
    (n : TreeN) (hg : q ≤ ffDRPTriggerDelta p a (fun x => ffDRPProtectedRounds p g f x n) r (ffDRPTrain p g j xs)) :
    q*q ≤ ffDRPTrainInputEnergy xs * ((M+M)+(M+M)) := by
    rw [← ff_drp_train_input_energy_exact p g j xs]
    exact ff_drp_release_requires_finite_trigger p a _
        (fun x y => ff_drp_protected_rounds_add p g f x y n)
        (fun x => show E p (ffDRPProtectedRounds p g f x n) ≤ E p x from by rw [ff_drp_protected_rounds_energy p g h f x n]; exact TreeR.le_refl _)
        r (ffDRPTrain p g j xs) q M hq hg hr hru

def ffDRPPortTwoRounds (g : FFLateralSite) (f : TreeN) (a u t : R) : R :=
    ffDRPNext g f u (ffDRPNext g f a t)

def ffDRPPortPeriods (g : FFLateralSite) (f : TreeN) (a u t : R) : TreeN → R
    | [] => t
    | _ :: n => ffDRPPortTwoRounds g f a u (ffDRPPortPeriods g f a u t n)

def ffDRPBlockAttenuation (c : R) : TreeN → R
    | [] => 𝟙
    | _ :: n => ffDRPBlockAttenuation c n * c

theorem ff_drp_binary_ternary_relaxation_history (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (a u t t' : R) (n : TreeN) :
    ffDRPPortPeriods g TreeN.one a u t n + -ffDRPPortPeriods g TreeN.one a u t' n =
        (t + -t') * ffDRPBlockAttenuation (ofQ (drpNineQ * eps (K := QStar)
            ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN))) n := by
    induction n with
    | nil => rw [ffDRPPortPeriods,ffDRPPortPeriods,ffDRPBlockAttenuation,mul_one]
    | cons k n ih =>
        cases k
        rw [ffDRPPortPeriods,ffDRPPortPeriods,ffDRPBlockAttenuation]
        unfold ffDRPPortTwoRounds
        rw [ff_drp_binary_ternary_block_relaxation g h,ih,mul_assoc]

set_option maxRecDepth 8192 in
theorem ff_drp_binary_ternary_no_two_periodic_memories (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (a u t t' : R) (ht : ffDRPPortTwoRounds g TreeN.one a u t = t)
    (ht' : ffDRPPortTwoRounds g TreeN.one a u t' = t') : t = t' := by
    let lq := drpNineQ * eps (K := QStar) ([UnitChild.only, UnitChild.only, UnitChild.only, UnitChild.only] : TreeN)
    let l : R := ofQ lq
    have hh := ff_drp_binary_ternary_block_relaxation g h a u t t'
    change ffDRPPortTwoRounds g TreeN.one a u t + -ffDRPPortTwoRounds g TreeN.one a u t' =
        (t + -t') * l at hh
    rw [ht,ht'] at hh
    have hne : (𝟙 : R) + -l ≠ 𝟘 := by
        intro he
        change ofQ (𝟙 : QStar) + -ofQ lq = ofQ (𝟘 : QStar) at he
        rw [← ofQ_neg,← ofQ_add] at he
        have hq : (𝟙 : QStar) + -lq ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
        exact hq (TreeR.ofQ_injective he)
    have hz : (𝟙 + -l) * (t + -t') = 𝟘 := by
        rw [mul_comm (𝟙 + -l) (t + -t'),left_distrib,mul_neg,mul_one,← hh,add_neg_cancel]
    have hd := TreeR.eq_zero_of_mul_eq_zero_of_ne hne hz
    have he := congrArg (fun x : R => x + t') hd
    change (t + -t') + t' = 𝟘+t' at he
    rw [add_assoc,neg_add_cancel,add_zero,zero_add] at he
    exact he

#print axioms LocalStar.Rootless.ff_drp_trigger_vector_change
#print axioms LocalStar.Rootless.ff_drp_dark_ready_no_release
#print axioms LocalStar.Rootless.ff_drp_trigger_delta_local_bound
#print axioms LocalStar.Rootless.ff_drp_trigger_delta_uniform_bound
#print axioms LocalStar.Rootless.ff_drp_protected_rounds_add
#print axioms LocalStar.Rootless.ff_drp_autonomous_trigger_uniform_bound
#print axioms LocalStar.Rootless.ff_drp_autonomous_dark_ready_bound

#print axioms LocalStar.Rootless.ff_drp_release_requires_finite_trigger
#print axioms LocalStar.Rootless.ff_drp_autonomous_no_oversized_release
#print axioms LocalStar.Rootless.ff_drp_memory_delta_same_drive
#print axioms LocalStar.Rootless.ff_drp_memory_delta_after_block
#print axioms LocalStar.Rootless.ff_drp_binary_ternary_block_relaxation
#print axioms LocalStar.Rootless.ff_drp_train_input_energy_exact
#print axioms LocalStar.Rootless.ff_drp_autonomous_train_release_budget
#print axioms LocalStar.Rootless.ff_drp_binary_ternary_relaxation_history
#print axioms LocalStar.Rootless.ff_drp_binary_ternary_no_two_periodic_memories
end LocalStar.Rootless
