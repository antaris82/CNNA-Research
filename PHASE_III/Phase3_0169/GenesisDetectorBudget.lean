import Phase3_0159.GenesisEntryObstruction
import Phase3_0159.GenesisFiniteDetectorEffects

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "O" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "M" => ffAutoDualMark
local notation "Q" => ffAutoDualPrecursor
local notation "T" => ffAutoDualRepeat
local notation "R" => TreeR QStar

set_option maxRecDepth 8000
set_option maxHeartbeats 600000

theorem ff_detector_first_rows_dark (z : TreeZ) (b : Bool) :
    ffFirstFullInitialDark z (ffJointRow z (b,TreeN.zero)) := by
  refine ⟨ff_joint_dark_range _ _,?_⟩
  intro a k
  exact ff_joint_precursor_bank_dark z b TreeN.zero a k

theorem ff_detector_first_rows_read (z : TreeZ) (a b : Bool) :
    ffFirstEntry z a (ffJointRow z (b,TreeN.zero)) =
      if a = b then ffDarkRate else 𝟘 := by
  have h := ff_finite_response_coord_true_read z (ffJointRow z (b,TreeN.zero)) (a,TreeN.zero)
  rw [ff_joint_dark_fixed _ _ (ff_detector_first_rows_dark z b).1] at h
  change ffJointGram z (a,TreeN.zero) (b,TreeN.zero) =
    ffFirstEntry z a (ffJointRow z (b,TreeN.zero)) at h
  exact h.symm.trans (ff_joint_first_gram z a b)

theorem ff_detector_difference_budget (z : TreeZ) (x y : H (O z))
    (l : List ffHistorySlot) (hl : l.Nodup) :
    ffHistoryEnergy (fun i => B (O z) (M z i.1 TreeN.zero) (T z (TreeN.succ i.2) x) +
      -B (O z) (M z i.1 TreeN.zero) (T z (TreeN.succ i.2) y)) l ≤
      B (O z) (D (O z) x y) (D (O z) x y) := by
  apply ff_hist_minimum_energy z _ l hl (D (O z) x y)
  intro i _
  rw [← ff_hist_sample_adjoint z i.1 (TreeN.succ i.2) (D (O z) x y),
    omegaHaarCompletion_pair_difference_right,
    ff_hist_sample_adjoint z i.1 (TreeN.succ i.2) x,
    ff_hist_sample_adjoint z i.1 (TreeN.succ i.2) y]

theorem ff_detector_constant_history_energy (a : R) (l : List ffHistorySlot) :
    ffHistoryEnergy (fun _ => a) l = TreeR.ofQ (natCast (K := QStar) (countL l)) * (a*a) := by
  induction l with
  | nil =>
    change (𝟘 : R) = TreeR.ofQ (𝟘 : QStar) * (a*a)
    rw [TreeR.ofQ_zero,zero_mul]
  | cons i l ih =>
    rw [ffHistoryEnergy,ih]
    change a*a + TreeR.ofQ (natCast (K := QStar) (countL l)) * (a*a) =
      TreeR.ofQ (𝟙 + natCast (K := QStar) (countL l)) * (a*a)
    rw [TreeR.ofQ_add,TreeR.ofQ_one,right_distrib,one_mul]

theorem ff_detector_constant_history_budget (z : TreeZ) (x : H (O z)) (a : R)
    (l : List ffHistorySlot) (hl : l.Nodup)
    (h : ∀ i ∈ l, B (O z) (M z i.1 TreeN.zero) (T z (TreeN.succ i.2) x) = a) :
    TreeR.ofQ (natCast (K := QStar) (countL l)) * (a*a) ≤ B (O z) x x := by
  rw [← ff_detector_constant_history_energy]
  exact ff_hist_minimum_energy z (fun _ => a) l hl x h

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_detector_first_rows_dark
#print axioms LocalStar.Rootless.ff_detector_first_rows_read
#print axioms LocalStar.Rootless.ff_detector_difference_budget
#print axioms LocalStar.Rootless.ff_detector_constant_history_energy
#print axioms LocalStar.Rootless.ff_detector_constant_history_budget
