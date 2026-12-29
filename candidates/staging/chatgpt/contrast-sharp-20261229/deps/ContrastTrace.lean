import ContrastScalar
import PaperA_D1
import Phase3_0221.CL188WordPartition

open CSR CRing TField TOField LocalStar LocalStar.Rootless
open LocalStar.Rootless.HaarSieve

namespace CNNA.Contrast

set_option warningAsError true
set_option maxHeartbeats 1300000

local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "twoQ" => (𝟙 + 𝟙 : QStar)
local notation "fourQ" => (twoQ * twoQ)

def prefactor (b d : TreeN) : QStar :=
    inv ((r249P b + 𝟙)*(r249P d + -𝟙)) * (r249P d + -r249P b)

theorem angle_split (b d k : TreeN) : r249Lambda b d k =
        prefactor b d * (𝟙 + -W (r248Arity b) (k+k)) := by
    have hu : 𝟘 < r249P b := natCast_pos (TreeN.zero_lt_succ _)
    have hv : 𝟘 < r249P d + -𝟙 := by
        rw [r249_p_minus_one]
        exact natCast_pos (TreeN.zero_lt_succ _)
    have hp := mul_pos (lt_trans hu (lt_add_of_pos_right zero_lt_one)) hv
    have he := path_angle_trace b d k
    rw [sieveFactor_mul_normalizedTrace _ _ (TreeN.zero_lt_succ b)] at he
    rw [prefactor, mul_assoc]
    exact eq_inv_mul_of_mul_eq (ne_zero_of_pos hp) he

theorem signal_tail (b d k : TreeN) :
    signal (prefactor b d) + -signal (r249Lambda b d k) =
        fourQ * ((𝟙 + -(prefactor b d + r249Lambda b d k)) *
            (prefactor b d * W (r248Arity b) (k+k))) := by
    have hg : prefactor b d + -r249Lambda b d k =
            prefactor b d * W (r248Arity b) (k+k) := by
        rw [angle_split, left_distrib, mul_one, mul_neg, neg_add, neg_neg,
            ← add_assoc, add_neg_cancel, zero_add]
    rw [difference, hg]

theorem trace_mass (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    inv (C (TreeN.succ b)) *
        gWordPartition b (W (TreeN.succ b) TreeN.two) N =
        sieveFactor b * normalizedTrace N b := by
    have h := (g_word_two_step b hb N).2
    rw [sieveFactor_mul_normalizedTrace _ _ hb, ← h, add_sub_cancel_right]

theorem shared_mass (b d k : TreeN) (hd : TreeN.PathLT b d) :
    angleRatio b d k = inv (C (r248Arity b)) *
        gWordPartition (TreeN.succ b) (W (r248Arity b) TreeN.two) (k+k) := by
    rw [angleRatio_eq b d k hd]
    exact (trace_mass (TreeN.succ b) (k+k) (TreeN.zero_lt_succ b)).symm

end CNNA.Contrast
