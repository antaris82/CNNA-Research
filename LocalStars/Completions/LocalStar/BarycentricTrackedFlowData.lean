module

public import LocalStar.BarycentricFlowCauchy
public import LocalStar.ScalarSearch

@[expose] public section

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLE PathLT succ)
namespace LocalStar
namespace SComplex
open FTree Ground

variable {b : TreeN}

def advHit (x : BaryPtE b) (n : TreeN) : Bool :=
  @decide (bdistE (baryDecode b n) x = 𝟘) (decEqK _ _)

theorem advHit_exists (x : BaryPtE b) : ∃ n, advHit x n = true := by
  obtain ⟨n, hn⟩ := baryDecode_surj x
  exact ⟨n, @decide_eq_true _ (decEqK _ _) ((bdistE_eq_zero_iff _ _).mpr hn)⟩

def advSec (x : BaryPtE b) : BaryPt b :=
  ptOfCode (decCoefList b (Scalar.searchFirst (advHit x) (advHit_exists x)))

theorem advSec_spec (x : BaryPtE b) : BaryPtE.mk (advSec x) = x := by
  have h := Scalar.searchFirst_spec (advHit x) (advHit_exists x)
  have h0 := @of_decide_eq_true _ (decEqK _ _) h
  exact (bdistE_eq_zero_iff _ _).mp h0

theorem adv_trackedFlowData (b : TreeN) : TrackedFlowData b := by
  intro x
  induction x using Quot.ind with
  | mk p =>
    refine ⟨⟨⟨fun e => coordSeq p e, fun e => rfl⟩⟩, ?_⟩
    exact ⟨_, (realTailMod_coordC_iff _ _).mpr
      (coordTailMod_of_reps p (fun n => advSec (p.seq n)) (fun n => (advSec_spec _).symm))⟩

theorem adv_toPoint_surjective (b : TreeN) : Function.Surjective (TrackedFlowQ.toPoint (b := b)) :=
  TrackedFlowQ.toPoint_surjective_iff.mpr (adv_trackedFlowData b)

end SComplex
end LocalStar

end
