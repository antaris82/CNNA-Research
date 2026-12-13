import Phase3_0183.GenesisDRPCountBridge
import TreeAnalysis.DyadicPrecision

open CSR CRing TField TOField
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "one" => TreeN.one
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)

private theorem drp_residue_strict (n m : TreeN) (u v : Q)
    (h : TreeN.PathLT n m) (hu : u < 𝟙) (hv : 𝟘 ≤ v) :
    cn n + u < cn m + v := by
    have h₁ := TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt h)
    change 𝟙 + cn n ≤ cn m at h₁
    rw [add_comm (𝟙 : Q)] at h₁
    have h₂ := TOField.add_le_add_left (cn m) hv
    rw [add_zero] at h₂
    exact TOField.lt_of_lt_of_le (TOField.add_lt_add_left (cn n) hu) (TOField.le_trans h₁ h₂)

theorem ff_drp_residue_rep_unique (n m : TreeN) (u v : Q)
    (hu₀ : 𝟘 ≤ u) (hu₁ : u < 𝟙) (hv₀ : 𝟘 ≤ v) (hv₁ : v < 𝟙)
    (h : cn n + u = cn m + v) : n = m ∧ u = v := by
    rcases TreeN.lt_or_eq_or_gt n m with hlt | he | hgt
    · exact False.elim ((TOField.ne_of_lt (drp_residue_strict n m u v hlt hu₁ hv₀)) h)
    · subst m
      exact ⟨rfl,add_left_cancel h⟩
    · exact False.elim ((TOField.ne_of_lt (drp_residue_strict m n v u hgt hv₁ hu₀)) h.symm)

theorem ff_drp_unit_count_calibrate (x : Q) (hx : 𝟘 ≤ x)
    (n : TreeN) (u : Q) (hu₀ : 𝟘 ≤ u) (hu₁ : u < 𝟙)
    (h : cn n + u = x) : ffDRPUnitCount x = (n,u) := by
    obtain ⟨hb,h₀,h₁⟩ := ff_drp_unit_count_spec x hx
    obtain ⟨hn,hu⟩ := ff_drp_residue_rep_unique _ _ _ _ h₀ h₁ hu₀ hu₁ (hb.trans h.symm)
    exact Prod.ext hn hu

def ffDRPParallelCountStep (r a : Q × Q) : (TreeN × TreeN) × (Q × Q) :=
    let l := ffDRPUnitCount (r.1+a.1)
    let k := ffDRPUnitCount (r.2+a.2)
    ((l.1,k.1),(l.2,k.2))

theorem ff_drp_parallel_count_balance (r a : Q × Q)
    (hl : 𝟘 ≤ r.1+a.1) (hr : 𝟘 ≤ r.2+a.2) (ha : a.1+a.2 = 𝟙) :
    let b := ffDRPParallelCountStep r a
    (cn b.1.1 + cn b.1.2) + (b.2.1+b.2.2) = (r.1+r.2)+𝟙 := by
    dsimp only [ffDRPParallelCountStep]
    rw [add_add_add_comm,
        (ff_drp_unit_count_spec _ hl).1,(ff_drp_unit_count_spec _ hr).1,
        add_add_add_comm,ha]

def ffDRPResidueHalf : Q := eps one

def ffDRPResidueSeed (p : Bool) : Q := if p then ffDRPResidueHalf else 𝟘

def ffDRPResiduePairSeed (sync p : Bool) : Q × Q :=
    (ffDRPResidueSeed p,ffDRPResidueSeed (if sync then p else !p))

def ffDRPResidueDigit (p : Bool) : TreeN := if p then one else o

private theorem drp_residue_half_pos : (𝟘 : Q) < ffDRPResidueHalf := eps_pos _

private theorem drp_residue_half_sum : ffDRPResidueHalf+ffDRPResidueHalf = 𝟙 :=
    (eps_succ_add (K := Q) o).trans eps_zero

private theorem drp_residue_half_lt : ffDRPResidueHalf < (𝟙 : Q) := by
    rw [← drp_residue_half_sum]
    exact TOField.lt_add_of_pos_right drp_residue_half_pos

private theorem drp_residue_count_half : ffDRPUnitCount ffDRPResidueHalf = (o,ffDRPResidueHalf) := by
    apply ff_drp_unit_count_calibrate _ (TOField.le_of_lt drp_residue_half_pos) _ _
      (TOField.le_of_lt drp_residue_half_pos) drp_residue_half_lt
    exact zero_add _

private theorem drp_residue_count_one : ffDRPUnitCount (𝟙 : Q) = (one,𝟘) := by
    apply ff_drp_unit_count_calibrate _ (TOField.le_of_lt TOField.zero_lt_one) _ _
      (TOField.le_refl _) TOField.zero_lt_one
    rw [natCast_one,add_zero]

theorem ff_drp_residue_seed_step (p : Bool) :
    ffDRPUnitCount (ffDRPResidueSeed p+ffDRPResidueHalf) =
      (ffDRPResidueDigit p,ffDRPResidueSeed (!p)) := by
    cases p
    · change ffDRPUnitCount (𝟘+ffDRPResidueHalf) = (o,ffDRPResidueHalf)
      rw [zero_add,drp_residue_count_half]
    · change ffDRPUnitCount (ffDRPResidueHalf+ffDRPResidueHalf) = (one,𝟘)
      rw [drp_residue_half_sum,drp_residue_count_one]

theorem ff_drp_residue_pair_step (sync p : Bool) :
    ffDRPParallelCountStep (ffDRPResiduePairSeed sync p) (ffDRPResidueHalf,ffDRPResidueHalf) =
      ((ffDRPResidueDigit p,ffDRPResidueDigit (if sync then p else !p)),
        ffDRPResiduePairSeed sync (!p)) := by
    unfold ffDRPParallelCountStep ffDRPResiduePairSeed
    dsimp only
    rw [ff_drp_residue_seed_step p,ff_drp_residue_seed_step (if sync then p else !p)]
    cases sync <;> cases p <;> rfl

def ffDRPResidueHistory : TreeN → Q → List TreeN
  | .zero, _ => []
  | .succ n, r =>
    let step := ffDRPUnitCount (r+ffDRPResidueHalf)
    step.1 :: ffDRPResidueHistory n step.2

def ffDRPParallelHistory : TreeN → (Q × Q) → List (TreeN × TreeN)
  | .zero, _ => []
  | .succ n, r =>
    let step := ffDRPParallelCountStep r (ffDRPResidueHalf,ffDRPResidueHalf)
    step.1 :: ffDRPParallelHistory n step.2

theorem ff_drp_parallel_history_marginals (n : TreeN) (r : Q × Q) :
    (ffDRPParallelHistory n r).map Prod.fst = ffDRPResidueHistory n r.1 ∧
    (ffDRPParallelHistory n r).map Prod.snd = ffDRPResidueHistory n r.2 := by
    induction n generalizing r with
    | nil => exact ⟨rfl,rfl⟩
    | cons h n ih =>
        cases h
        let l := ffDRPUnitCount (r.1+ffDRPResidueHalf)
        let k := ffDRPUnitCount (r.2+ffDRPResidueHalf)
        constructor
        · change l.1 :: (ffDRPParallelHistory n (l.2,k.2)).map Prod.fst =
            l.1 :: ffDRPResidueHistory n l.2
          rw [(ih (l.2,k.2)).1]
        · change k.1 :: (ffDRPParallelHistory n (l.2,k.2)).map Prod.snd =
            k.1 :: ffDRPResidueHistory n k.2
          rw [(ih (l.2,k.2)).2]

theorem ff_drp_residue_pair_same_marginal_lists (n : TreeN) :
    ([false,true].map fun p => (ffDRPParallelHistory n (ffDRPResiduePairSeed true p)).map Prod.fst) =
      ([false,true].map fun p => (ffDRPParallelHistory n (ffDRPResiduePairSeed false p)).map Prod.fst) ∧
    ([false,true].map fun p => (ffDRPParallelHistory n (ffDRPResiduePairSeed true p)).map Prod.snd) =
      ([true,false].map fun p => (ffDRPParallelHistory n (ffDRPResiduePairSeed false p)).map Prod.snd) := by
    simp only [List.map_cons,List.map_nil,(ff_drp_parallel_history_marginals n _).1,
      (ff_drp_parallel_history_marginals n _).2]
    exact ⟨rfl,rfl⟩

theorem ff_drp_residue_pair_joint_control :
    ([false,true].map fun p => ffDRPParallelHistory one (ffDRPResiduePairSeed true p)) =
      [[(o,o)],[(one,one)]] ∧
    ([false,true].map fun p => ffDRPParallelHistory one (ffDRPResiduePairSeed false p)) =
      [[(o,one)],[(one,o)]] := by
    simp only [List.map_cons,List.map_nil]
    have h (sync p : Bool) :
      ffDRPParallelHistory one (ffDRPResiduePairSeed sync p) =
        [(ffDRPResidueDigit p,ffDRPResidueDigit (if sync then p else !p))] := by
      change (ffDRPParallelCountStep (ffDRPResiduePairSeed sync p)
        (ffDRPResidueHalf,ffDRPResidueHalf)).1 :: [] = _
      rw [ff_drp_residue_pair_step]
    rw [h true false,h true true,h false false,h false true]
    exact ⟨rfl,rfl⟩

private theorem drp_residue_count_below (q : Q) (h₀ : 𝟘 ≤ q) (h₁ : q < 𝟙) :
    ffDRPUnitCount q = (o,q) := by
    exact ff_drp_unit_count_calibrate q h₀ o q h₀ h₁ (zero_add q)

theorem ff_drp_residue_complementary_collision (a b : Q)
    (ha₀ : 𝟘 ≤ a) (ha₁ : a < 𝟙) (hb₀ : 𝟘 ≤ b) (hb₁ : b < 𝟙) (hab : a+b = 𝟙) :
    ffDRPParallelCountStep (b,a) (a,b) = ((one,one),(𝟘,𝟘)) ∧
    ffDRPParallelCountStep (𝟘,𝟘) (a,b) = ((o,o),(a,b)) := by
    constructor
    · unfold ffDRPParallelCountStep
      dsimp only
      rw [add_comm b a,hab,drp_residue_count_one]
    · unfold ffDRPParallelCountStep
      dsimp only
      rw [zero_add a,zero_add b,drp_residue_count_below a ha₀ ha₁,drp_residue_count_below b hb₀ hb₁]

theorem ff_drp_residue_pair_invariant_cycle (sync : Bool) :
    ([false,true].map fun p =>
      (ffDRPParallelCountStep (ffDRPResiduePairSeed sync p) (ffDRPResidueHalf,ffDRPResidueHalf)).2)
      = [ffDRPResiduePairSeed sync true,ffDRPResiduePairSeed sync false] := by
    simp only [List.map_cons,List.map_nil,ff_drp_residue_pair_step]
    rfl

theorem ff_drp_residue_threshold_dyadic (n : TreeN) :
    let q : Q := 𝟙 + -(eps n)
    ffDRPUnitCount q = (o,q) ∧ ffDRPUnitCount 𝟙 = (one,𝟘) ∧
      q + eps n = 𝟙 := by
    dsimp only
    have h₀ : (𝟘 : Q) ≤ 𝟙 + -(eps n) := TOField.sub_nonneg_of_le (eps_le_one n)
    have h₁ : (𝟙 : Q) + -(eps n) < 𝟙 := by
      have hh := TOField.add_lt_add_right (-(eps (K := Q) n)) (eps_pos (K := Q) n)
      rw [add_neg_cancel,zero_add] at hh
      have h := TOField.add_lt_add_left (𝟙 : Q) hh
      rw [add_zero] at h
      exact h
    refine ⟨drp_residue_count_below _ h₀ h₁,drp_residue_count_one,?_⟩
    rw [add_assoc,add_comm (-(eps n)),add_neg_cancel,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_residue_rep_unique
#print axioms LocalStar.Rootless.ff_drp_unit_count_calibrate
#print axioms LocalStar.Rootless.ff_drp_parallel_count_balance
#print axioms LocalStar.Rootless.ff_drp_residue_seed_step
#print axioms LocalStar.Rootless.ff_drp_residue_pair_step
#print axioms LocalStar.Rootless.ff_drp_parallel_history_marginals
#print axioms LocalStar.Rootless.ff_drp_residue_pair_same_marginal_lists
#print axioms LocalStar.Rootless.ff_drp_residue_pair_joint_control

#print axioms LocalStar.Rootless.ff_drp_residue_complementary_collision
#print axioms LocalStar.Rootless.ff_drp_residue_pair_invariant_cycle
#print axioms LocalStar.Rootless.ff_drp_residue_threshold_dyadic
