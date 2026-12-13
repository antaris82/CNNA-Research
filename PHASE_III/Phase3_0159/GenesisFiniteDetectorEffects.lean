import Phase3_0159.GenesisFirstDetectorEffects
import Phase3_0158.SharedRecordJointCut

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : N))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "J" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "M" => ffAutoDualMark
local notation "T" => ffAutoDualRepeat
local notation "ss" => TreeN.succ
local notation "F" => ffJointDark

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

def ffFiniteResponseCoord (z : TreeZ) (x : H (oZ z)) (i : ffHistorySlot) : TreeR QStar :=
    B (oZ z) (ffJointRow z i) x

theorem ff_finite_response_coord_true_read (z : TreeZ) (x : H (oZ z)) (i : ffHistorySlot) :
    ffFiniteResponseCoord z x i =
        B (oZ z) (M z i.1 TreeN.zero) (T z (ss i.2) (F (oZ z) x)) := by
    unfold ffFiniteResponseCoord ffJointRow ffCutPrecursor
    rw [ff_joint_dark_adjoint,ff_hist_sample_adjoint]

def ffFiniteResponseEffect (z : TreeZ) (i : ffHistorySlot) (x : H (oZ z)) : H (oZ z) :=
    S (oZ z) (ffFiniteResponseCoord z x i) (ffJointRow z i)

def ffFiniteResponseRegistered (z : TreeZ) (x : H (oZ z)) : List ffHistorySlot → H (oZ z)
    | [] => Z (oZ z)
    | i :: l => J (oZ z) (ffFiniteResponseEffect z i x) (ffFiniteResponseRegistered z x l)

def ffFiniteResponseUnregistered (z : TreeZ) (l : List ffHistorySlot) (x : H (oZ z)) : H (oZ z) :=
    D (oZ z) x (ffFiniteResponseRegistered z x l)

theorem ff_finite_response_effect_symmetric (z : TreeZ) (i : ffHistorySlot) (x y : H (oZ z)) :
    B (oZ z) (ffFiniteResponseEffect z i x) y = B (oZ z) x (ffFiniteResponseEffect z i y) := by
    unfold ffFiniteResponseEffect ffFiniteResponseCoord
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm (oZ z) x (ffJointRow z i),mul_comm]

theorem ff_finite_response_effect_energy (z : TreeZ) (i : ffHistorySlot) (x : H (oZ z)) :
    B (oZ z) x (ffFiniteResponseEffect z i x) =
        ffFiniteResponseCoord z x i * ffFiniteResponseCoord z x i := by
    unfold ffFiniteResponseEffect ffFiniteResponseCoord
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm (oZ z) x (ffJointRow z i)]

theorem ff_finite_response_effect_positive (z : TreeZ) (i : ffHistorySlot) (x : H (oZ z)) :
    𝟘 ≤ B (oZ z) x (ffFiniteResponseEffect z i x) := by
    rw [ff_finite_response_effect_energy]
    exact omegaReal_square_nonneg _

theorem ff_finite_response_registered_energy (z : TreeZ) (x : H (oZ z)) (l : List ffHistorySlot) :
    B (oZ z) x (ffFiniteResponseRegistered z x l) = ffHistoryEnergy (ffFiniteResponseCoord z x) l := by
    induction l with
    | nil => exact omegaHaarCompletion_pair_zero_right _ _
    | cons i l ih =>
        rw [ffFiniteResponseRegistered,ffHistoryEnergy,omegaHaarCompletion_pair_add_right,
            ff_finite_response_effect_energy,ih]

theorem ff_finite_response_registered_symmetric (z : TreeZ) (x y : H (oZ z)) (l : List ffHistorySlot) :
    B (oZ z) (ffFiniteResponseRegistered z x l) y = B (oZ z) x (ffFiniteResponseRegistered z y l) := by
    induction l with
    | nil =>
        unfold ffFiniteResponseRegistered
        rw [omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right]
    | cons i l ih =>
        unfold ffFiniteResponseRegistered
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
            ff_finite_response_effect_symmetric,ih]

theorem ff_finite_response_unregistered_symmetric (z : TreeZ) (x y : H (oZ z)) (l : List ffHistorySlot) :
    B (oZ z) (ffFiniteResponseUnregistered z l x) y = B (oZ z) x (ffFiniteResponseUnregistered z l y) := by
    unfold ffFiniteResponseUnregistered
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        ff_finite_response_registered_symmetric]

private theorem ff_finite_response_nonneg_neg_le_zero (s : TreeR QStar) (h : 𝟘 ≤ s) : -s ≤ 𝟘 := by
    have hh := TreeR.add_le_add_right (-s) h
    rwa [zero_add,add_neg_cancel] at hh

theorem ff_finite_response_cut_contraction (o : N) (x : H o) :
    B o (F o x) (F o x) ≤ B o x x := by
    let l := P o (ffSharedCut o false) x
    let r := P o (ffSharedCut o true) x
    rw [ff_joint_cut_energy]
    change B o x x + -(B o l l) + -(B o r r) ≤ B o x x
    have hl := TreeR.add_le_add_left (B o x x)
        (ff_finite_response_nonneg_neg_le_zero _ (omegaHaarCompletion_pair_nonneg o l))
    have hr := TreeR.add_le_add_left (B o x x + -(B o l l))
        (ff_finite_response_nonneg_neg_le_zero _ (omegaHaarCompletion_pair_nonneg o r))
    rw [add_zero] at hl hr
    exact TreeR.le_trans hr hl

theorem ff_finite_response_registered_le_energy (z : TreeZ) (x : H (oZ z))
    (l : List ffHistorySlot) (hl : l.Nodup) :
    B (oZ z) x (ffFiniteResponseRegistered z x l) ≤ B (oZ z) x x := by
    rw [ff_finite_response_registered_energy]
    exact TreeR.le_trans
        (ff_hist_minimum_energy z (ffFiniteResponseCoord z x) l hl (F (oZ z) x)
          (fun i _ => (ff_finite_response_coord_true_read z x i).symm))
        (ff_finite_response_cut_contraction (oZ z) x)

theorem ff_finite_response_unregistered_positive (z : TreeZ) (x : H (oZ z))
    (l : List ffHistorySlot) (hl : l.Nodup) :
    𝟘 ≤ B (oZ z) x (ffFiniteResponseUnregistered z l x) := by
    unfold ffFiniteResponseUnregistered
    rw [omegaHaarCompletion_pair_difference_right]
    have h := TreeR.add_le_add_right (-(B (oZ z) x (ffFiniteResponseRegistered z x l)))
        (ff_finite_response_registered_le_energy z x l hl)
    rwa [add_neg_cancel] at h

theorem ff_finite_response_effect_complete (z : TreeZ) (l : List ffHistorySlot) (x : H (oZ z)) :
    J (oZ z) (ffFiniteResponseUnregistered z l x) (ffFiniteResponseRegistered z x l) = x := by
    apply omegaHaarCompletion_pair_ext (oZ z)
    intro w
    unfold ffFiniteResponseUnregistered
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        add_assoc,neg_add_cancel,add_zero]

theorem ff_finite_response_refines_remainder (z : TreeZ) (i : ffHistorySlot) (l : List ffHistorySlot)
    (x : H (oZ z)) :
    ffFiniteResponseUnregistered z (i::l) x =
      D (oZ z) (ffFiniteResponseUnregistered z l x) (ffFiniteResponseEffect z i x) := by
    apply omegaHaarCompletion_pair_ext (oZ z)
    intro w
    unfold ffFiniteResponseUnregistered
    rw [ffFiniteResponseRegistered,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,neg_add,add_assoc,
        add_comm (-(B (oZ z) w (ffFiniteResponseEffect z i x)))
          (-(B (oZ z) w (ffFiniteResponseRegistered z x l)))]

theorem ff_finite_response_remainder_decreases (z : TreeZ) (i : ffHistorySlot) (l : List ffHistorySlot)
    (x : H (oZ z)) :
    B (oZ z) x (ffFiniteResponseUnregistered z (i::l) x) ≤
      B (oZ z) x (ffFiniteResponseUnregistered z l x) := by
    rw [ff_finite_response_refines_remainder,omegaHaarCompletion_pair_difference_right]
    have h := TreeR.add_le_add_left (B (oZ z) x (ffFiniteResponseUnregistered z l x))
       (ff_finite_response_nonneg_neg_le_zero _ (ff_finite_response_effect_positive z i x))
    rwa [add_zero] at h

theorem ff_finite_response_remainder_split (z : TreeZ) (x : H (oZ z))
    (l : List ffHistorySlot) (hl : l.Nodup) :
    let a := P (oZ z) (ffSharedCut (oZ z) false) x
    let b := P (oZ z) (ffSharedCut (oZ z) true) x
    let y := D (oZ z) (F (oZ z) x) (ffHistoryState z (ffFiniteResponseCoord z x) l)
    B (oZ z) x (ffFiniteResponseUnregistered z l x) =
        B (oZ z) y y + (B (oZ z) a a + B (oZ z) b b) := by
    dsimp only
    let o := oZ z
    let L := B o (P o (ffSharedCut o false) x) (P o (ffSharedCut o false) x)
    let R := B o (P o (ffSharedCut o true) x) (P o (ffSharedCut o true) x)
    let t := ffHistoryEnergy (ffFiniteResponseCoord z x) l
    have hc : B o (F o x) (F o x) + (L+R) = B o x x := by
        rw [ff_joint_cut_energy]
        change B o x x + -L + -R + (L+R) = B o x x
        rw [add_assoc (B o x x + -L),add_comm L R,← add_assoc (-R) R L,
            neg_add_cancel,zero_add,add_assoc,neg_add_cancel,add_zero]
    have hr := ff_hist_residual_energy z (ffFiniteResponseCoord z x) l hl (F o x) (by
        intro i _
        exact (ff_hist_sample_adjoint z i.1 _ (F o x)).trans
            (ff_finite_response_coord_true_read z x i).symm)
    rw [ffFiniteResponseUnregistered,omegaHaarCompletion_pair_difference_right,
        ff_finite_response_registered_energy,hr]
    change B o x x + -t = B o (F o x) (F o x) + -t + (L+R)
    rw [← hc,add_assoc,add_comm (L+R) (-t),← add_assoc]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_finite_response_coord_true_read
#print axioms LocalStar.Rootless.ff_finite_response_effect_symmetric
#print axioms LocalStar.Rootless.ff_finite_response_effect_positive
#print axioms LocalStar.Rootless.ff_finite_response_registered_energy
#print axioms LocalStar.Rootless.ff_finite_response_unregistered_symmetric
#print axioms LocalStar.Rootless.ff_finite_response_registered_le_energy
#print axioms LocalStar.Rootless.ff_finite_response_unregistered_positive
#print axioms LocalStar.Rootless.ff_finite_response_effect_complete

#print axioms LocalStar.Rootless.ff_finite_response_refines_remainder
#print axioms LocalStar.Rootless.ff_finite_response_remainder_decreases

#print axioms LocalStar.Rootless.ff_finite_response_remainder_split
