import Phase3_0271.D3ProfileBands
import Phase3_0271.D3ActualCrossBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.Crossing CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.Transverse
open CNNA.PaperEWaiting.ContactCross CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.ActualCrossBounds
open CNNA.PaperEWaiting.CosineBands CNNA.PaperEWaiting.ProfileBands CNNA.PaperEWaiting.BandAlgebra
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.ActualProfileBands
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "o" => TreeN.zero
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

private theorem Apos : 𝟘<A0 := by
  have h : 𝟘 < (threeQuarterQ*sevenInv:Q) := TOField.mul_pos threeQuarter_pos (TOField.inv_pos r162SevenQ_pos)
  have h':=ofQ_lt_ofQ h
  rw [ofQ_zero] at h'
  exact TreeR.mul_pos h' r162SqrtSevenReal_pos

theorem coefficient_apart (i : Bool) : RApart (cA i) 𝟘 := by
  cases i
  · exact Or.inr Apos
  · rw [signA]
    left
    have z:=TreeR.add_lt_add_right (-A0) Apos
    rwa [zero_add,add_neg_cancel] at z

theorem coefficient_norm_positive (i : Bool) (f : Q) : 𝟘<cA i*cA i+cB i f*cB i f := by
  have ha : 𝟘<cA i*cA i := by
    cases i
    · exact TreeR.mul_pos Apos Apos
    · rw [signA,neg_mul_neg]
      exact TreeR.mul_pos Apos Apos
  exact TreeR.lt_of_lt_of_le ha (by
    have h:=TreeR.add_le_add_left (cA i*cA i) (c109_mul_self_nonneg (cB i f))
    rwa [add_zero] at h)

private theorem sine_pos (k : TreeN) (h : onHalf true k) : 𝟘≤phaseY k := by
  have h':𝟘<Y k:=h
  have t:=ofQ_lt_ofQ h'
  rw [ofQ_zero] at t
  exact TreeR.le_of_lt (TreeR.mul_pos t r162SqrtSevenReal_pos)

private theorem sine_neg (k : TreeN) (h : onHalf false k) : phaseY k≤𝟘 := by
  have h': ¬𝟘<Y k := h
  have t:=ofQ_le_ofQ (TOField.le_of_not_lt h')
  rw [ofQ_zero] at t
  have z:=TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt r162SqrtSevenReal_pos) t
  rw [mul_zero,mul_comm] at z
  exact z

private theorem mul_nonpos_left {a b : F} (ha : 𝟘≤a) (hb : b≤𝟘) : a*b≤𝟘 := by
  have z:=TreeR.mul_le_mul_of_nonneg_left ha hb
  rwa [mul_zero] at z

private theorem mul_nonpos_right {a b : F} (ha : a≤𝟘) (hb : 𝟘≤b) : a*b≤𝟘 := by
  rw [mul_comm]
  exact mul_nonpos_left hb ha

private theorem mul_two_nonpos {a b : F} (ha : a≤𝟘) (hb : b≤𝟘) : 𝟘≤a*b := by
  have z:=r84C_mul_nonneg (nneg ha) (nneg hb)
  rwa [neg_mul_neg] at z

theorem actual_signal_pair (j : Child (r248Arity o)) (i half : Bool) (f : Q) (d : F) :
    Nonempty (ProfilePair half (cA i) (cB i f) d) := by
  have ha:=coefficient_apart i
  have hp:=coefficient_norm_positive i f
  let b:=sign i (halfQ*f+ -quarterQ)
  rcases TOField.le_total 𝟘 b with bh|bh
  · have hB:𝟘≤cB i f := by
      have h:=ofQ_le_ofQ bh
      rw [ofQ_zero] at h
      exact h
    cases half
    · exact profile_pair j false false _ _ _ ha hp (fun k hs=>mul_nonpos_left hB (sine_neg k hs))
    · exact profile_pair j true true _ _ _ ha hp (fun k hs=>r84C_mul_nonneg hB (sine_pos k hs))
  · have hB:cB i f≤𝟘 := by
      have h:=ofQ_le_ofQ bh
      rw [ofQ_zero] at h
      exact h
    cases half
    · exact profile_pair j false true _ _ _ ha hp (fun k hs=>mul_two_nonpos hB (sine_neg k hs))
    · exact profile_pair j true false _ _ _ ha hp (fun k hs=>mul_nonpos_right hB (sine_pos k hs))

def dose (i p : Bool) (f : Q) (k : TreeN) : F := profile i (CNNA.PaperEWaiting.ActualCross.parity p) f (phaseX k) (phaseY k)

structure DosePair (i p half : Bool) (f : Q) (d : F) where
  below : Band half (fun k=>dose i p f k<d) (fun k=>dose i p f k≤d)
  above : Band half (fun k=>d<dose i p f k) (fun k=>d≤dose i p f k)

theorem actual_dose_pair (j : Child (r248Arity o)) (i p half : Bool) (f : Q) (d : F) :
    Nonempty (DosePair i p half f d) := by
  let z:=center i (halfQ*(CNNA.PaperEWaiting.ActualCross.parity p+f))
  obtain ⟨A⟩:=actual_signal_pair j i half f (d+ -z)
  have he (k : TreeN) : dose i p f k=z+value (cA i) (cB i f) k:=rfl
  refine ⟨⟨A.below.map ?_ ?_,A.above.map ?_ ?_⟩⟩
  · intro k _ h
    rw [he]
    have t:=TreeR.add_lt_add_right z h
    rwa [add_assoc,neg_add_cancel,add_zero,add_comm] at t
  · intro k _ h
    rw [he] at h
    have t:=TreeR.add_le_add_right (-z) h
    rw [add_right_comm,add_neg_cancel,zero_add] at t
    exact fun hn=>hn t
  · intro k _ h
    rw [he]
    have t:=TreeR.add_lt_add_right z h
    rwa [add_assoc,neg_add_cancel,add_zero,add_comm] at t
  · intro k _ h
    rw [he] at h
    have t:=TreeR.add_le_add_right (-z) h
    rw [add_right_comm z,add_neg_cancel,zero_add] at t
    exact fun hn=>hn t

end CNNA.PaperEWaiting.ActualProfileBands
