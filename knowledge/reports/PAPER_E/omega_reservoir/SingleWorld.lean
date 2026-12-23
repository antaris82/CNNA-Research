import InfiniteRead
import InfiniteMoment
import BlockLimit
import Phase3_0178.GenesisRecordAperture

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.LoadedContact

namespace CNNA.InfiniteBlocks

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
variable (p : N) (c : Site) (b : TreeN)
local notation "W" => ffLateralIn p c.g.second
local notation "L" => mode p c.g.first c.l
local notation "O" => orbit p c b
local notation "R" => loaded p c
local notation "M₀" => meter p c
local notation "J" => ffLateralOut p c.g.second o
local notation "Q" => FullReturn.inletCut c.toPorts
set_option maxHeartbeats 400000
set_option maxRecDepth 4096

def trim (x : V p) (l : TreeN) := omegaHaarCompletion_residual p (Q l) x
local notation "Y" => trim p c

theorem private_mode (a : Child (r248Arity c.g.first.arity)) (ha : a.idx ≠ c.g.secondIn.idx)
    (j l : TreeN) :
    P p (Q l) (mode p c.g.first a j) = Z p := by
    let d := ffTailArm c.g.first.node c.g.first.arity a o
    have hh := omegaHaarCompletion_reminimize_disjoint_zero p (Q l) d (mode p c.g.first a j)
        (ff_tail_arms_disjoint c.g.first.node c.g.first.arity c.g.first.arity c.g.secondIn a
            (Ne.symm ha) l o)
    have hu : P p d (mode p c.g.first a j) = mode p c.g.first a j :=
        ff_window_front_contains p c.g.first.node c.g.first.arity a o j (TreeN.zero_le _)
    rwa [hu] at hh

theorem kept (x u : V p) (l : TreeN) (hu : P p (Q l) u = Z p) :
    B p u (Y x l) = B p u x := by
    change B p u (D p x (P p (Q l) x)) = B p u x
    rw [omegaHaarCompletion_pair_difference_right,← omegaHaarCompletion_reminimize_selfAdjoint,
        hu,omegaHaarCompletion_pair_zero_left,neg_zero,add_zero]

theorem preserved_prefix (x : V p) (l n : TreeN) (hn : n ≤ₚ s l) :
    M₀ (O (Y x l) n) = M₀ (O x n) := by
    have hv (j : TreeN) : B p (L j) (Y x l) = B p (L j) x :=
        kept p c x _ l (private_mode p c c.l c.si _ _)
    have hp : pilot p c (Y x l) = pilot p c x := hv _
    induction n with
    | nil =>
        change M₀ (Y x l) = M₀ x
        rw [meter,meter,hv,hv]
    | cons h n ih =>
        cases h
        have hf : feed p c (Y x l) n = feed p c x n := by
            cases n with
            | nil => exact kept p c x J l (private_mode p c c.g.secondOut c.g.secondSeparate o l)
            | cons q j =>
                cases q
                have hj := TreeN.lt_of_succ_le (TreeN.le_of_lt_succ (TreeN.lt_of_succ_le hn))
                exact kept p c x (W j) l
                    (ff_record_tail_before_age_dark p (ClockInlet.inlet c.g.second) l j hj)
        change M₀ (O (Y x l) (s n)) = M₀ (O x (s n))
        rw [history,history,hp,hf,ih (TreeN.le_trans (TreeN.le_succ n) hn)]

theorem frozen (x : V p) (l n : TreeN) (hn : s l ≤ₚ n) :
    M₀ (O (Y x l) n) = M₀ (O x (s l)) := by
    obtain ⟨i,rfl⟩ := TreeN.exists_of_le hn
    clear hn
    induction i with
    | nil =>
        change M₀ (O (Y x l) (s l+o)) = _
        rw [TreeN.add_zero,preserved_prefix p c b x l _ (TreeN.le_refl _)]
    | cons a i ih =>
        cases a
        change M₀ (O (Y x l) (s l+s i)) = _
        rw [TreeN.add_succ]
        refine (hold p c b _ _ ?_).trans ih
        rw [TreeN.succ_add]
        exact FullReturn.remote_zero p c.toPorts x l _ (TreeN.le_add l i)

theorem grows (k : TreeN) : k ≤ₚ offset k := by
    induction k with
    | nil => exact TreeN.le_refl _
    | cons h k ih =>
        cases h
        change s k ≤ₚ offset (s k)
        rw [offset_succ,← TreeN.add_one k]
        exact TreeN.le_trans (TreeN.add_le_add_right _ ih)
            (TreeN.add_le_add_left _ (one_le_twoPow k))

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

theorem one_world (r : F) :
    ∃ x : V p, (∀ n, E p (O x n) = E p x) ∧
        ConvergesTo (fun n => ClosedReturn.activeEnergy p c.toPorts (O x n)) 𝟘 ∧
        (∀ a : F, ∃ t, ∀ m, t ≤ₚ m →
            a < ClockCharge.levelSum p (ClockInlet.inlet c.g.second) m x) ∧
        ∀ a : TreeN, ∃ m, ∀ k, m ≤ₚ k →
            let l := offset (k+k)
            let n := tick (s (k+k))
            E p (D p x (Y x l)) ≤ ofQ (eps (K := QStar) a) ∧
            (∀ i, i ≤ₚ s l → M₀ (O (Y x l) i) = M₀ (O x i)) ∧
            outlet p c (O x (s l)) = 𝟘 ∧ outlet p c (O (Y x l) n) = 𝟘 ∧
            outlet p c (O x n) = r*r := by
    obtain ⟨y,hy⟩ := synthesis p c
    let x := A p (R r 𝟙) y
    refine ⟨x,orbit_energy p c b x,simultaneous_decay p c b x,?_,?_⟩
    · apply InfiniteMoment.divergence p c x
      intro k j hj
      exact actual_feed p c y hy r k j hj
    · intro a
      obtain ⟨m,hm⟩ := small_error p c x a
      refine ⟨m,fun k hk => ?_⟩
      have hl := TreeN.le_trans hk (TreeN.le_trans (TreeN.le_add k k) (grows (k+k)))
      have ht : s (offset (k+k)) ≤ₚ tick (s (k+k)) :=
          TreeN.succ_le_of_lt (TreeN.lt_succ_of_le (mono (TreeN.le_succ _)))
      have hw := alternating p c b y hy r k
      refine ⟨hm _ hl,preserved_prefix p c b x _,hw.1,?_,hw.2⟩
      change outlet p c (O (Y x (offset (k+k))) (tick (s (k+k)))) = 𝟘
      rw [outlet,frozen p c b x _ _ ht]
      exact hw.1

end CNNA.InfiniteBlocks
