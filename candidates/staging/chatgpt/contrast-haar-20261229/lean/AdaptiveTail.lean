import Phase3_0094.AdaptiveGreenBudget
import SievePowers

open CSR CRing TField TOField LocalStar ListOps

namespace LocalStar.Rootless.AdaptiveTail

open TreeN (succ)
open HaarSieve
local notation "C" => (natCast : TreeN → QStar)
local notation "W" => omegaSectorCylinderWeight
local notation "R" => omegaHaarEnergyRate

set_option warningAsError true
set_option maxHeartbeats 1300000

theorem reciprocal (b n : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    inv (R (succ b) n) = inv (C b) * W (succ b) n := by
    unfold omegaHaarEnergyRate omegaSectorCylinderWeight
    rw [r181Arity_difference, inv_mul_distrib (ne_zero_of_pos (natCast_pos hb))
        (ne_zero_of_pos (omegaCylinderLevelCount_pos _ _ (natCast_pos (TreeN.zero_lt_succ _))))]

theorem shift (b n j : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    inv (R (succ b) (n+j)) = W (succ b) n * inv (R (succ b) j) := by
    rw [reciprocal b (n+j) hb, reciprocal b j hb,
        SignTest.weight_add _ n j (TreeN.zero_lt_succ b), mul_left_comm]

def leaf (b n : TreeN) : TreeN → QStar
    | [] => 𝟘
    | _::j => leaf b n j + r181HaarMultiplicity b j *
        (inv (R (succ b) (n+j)) * inv (R (succ b) (n+j)))

theorem leaf_trace (b n N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    leaf b n N = p3coTraceTwo b N * (W (succ b) n * W (succ b) n) := by
    induction N with
    | nil =>
        change (𝟘 : QStar) = 𝟘 * _
        rw [zero_mul]
    | cons a j ih =>
        cases a
        let p := W (succ b) n
        let u := inv (R (succ b) j)
        let m := r181HaarMultiplicity b j
        change leaf b n j + m * (inv (R (succ b) (n+j)) * inv (R (succ b) (n+j))) =
            (p3coTraceTwo b j + p3coTraceTwoLevel b j) * (p*p)
        rw [ih, shift b n j hb, right_distrib, p3co_trace_two_level]
        rw [mul_mul_mul_comm p u p u, mul_comm (p*p) (u*u), mul_assoc m]

def omitted (b N : TreeN) : {w : Word (Child (succ b))} → OmegaCylinderDatum (succ b) w → QStar
    | _, .atom w _ => leaf b (Word.depth w) N
    | _, .split _ children => FinSum.sumC (succ b) (fun c => omitted b N (children c))

theorem cut_trace (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    {w : Word (Child (succ b))} (t : OmegaCylinderDatum (succ b) w) :
    omitted b N t = p3coTraceTwo b N * p3crAdaptiveCollision t := by
    induction t with
    | atom w a => exact leaf_trace b (Word.depth w) N hb
    | split w children ih =>
        change FinSum.sumC (succ b) (fun c => omitted b N (children c)) =
            p3coTraceTwo b N * FinSum.sumC (succ b) (fun c => p3crAdaptiveCollision (children c))
        rw [FinSum.sumC_congr ih, FinSum.sumC_mul_left]

theorem cut_tail (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b)
    {w : Word (Child (succ b))} (t : OmegaCylinderDatum (succ b) w) :
    C b * (C b * omitted b N t) =
        (C (succ b) * p3crAdaptiveCollision t) * (𝟙 + -W (succ b) N) := by
    rw [cut_trace b N hb, ← mul_assoc (C b) (p3coTraceTwo b N), ← mul_assoc (C b) (C b * p3coTraceTwo b N)]
    rw [p3co_trace_two_closed b N hb, mul_assoc, mul_comm (𝟙 + -W (succ b) N), ← mul_assoc]

end LocalStar.Rootless.AdaptiveTail
