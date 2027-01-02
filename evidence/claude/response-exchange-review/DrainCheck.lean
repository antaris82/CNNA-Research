import Fresh
import RESEARCH_R249_GENERAL_BLOCKS.R249_AncestorSpectrum
open CNNA.Powered CNNA.Powered.Arm CNNA.Resonant
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit)
namespace CNNA.Fresh.DrainCheck
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "W" => omegaHaarCompletion_responseStep
open CNNA.Wave CNNA.Traces CNNA.Occupation CNNA.Occupation.GapCheck
open Source (Live)
variable (p : N) (d : Bool → F)

/-! Stored excitation that leaves as it is read. -/
theorem rateAt (a : Bool) {x : H p} (h : Clean p x) (n : TreeN) :
    sq (Traces.signal p 𝟘 d x a n) = sq (turn (d a)).2 * sq (val p (a,light) o (Wave.run p 𝟘 d x n)) := by
    have e := cumulative p 𝟘 d a x (s n)
    rw [sumNext,(rates p d a h n).2,cumulative p 𝟘 d a x n,add_assoc] at e
    exact (add_left_cancel (add_left_cancel e)).symm
/-- The squared entries form a geometric sequence. -/
theorem waiting (a : Bool) {x : H p} (h : Clean p x) (n : TreeN) :
    sq (Traces.signal p 𝟘 d x a (s n)) = sq (turn (d a)).1 * sq (Traces.signal p 𝟘 d x a n) := by
    rw [rateAt p d a h,rateAt p d a h,(rates p d a h n).1,mul_left_comm]
/-- Whatever the apparatus, all entries together never exceed the initial weight. -/
theorem budget (k : F) (a : Bool) (x : H p) (n : TreeN) :
    historySum (Traces.signal p k d x a) n ≤ wt p x := by
    have pos (y : H p) : 𝟘 ≤ wt p y := by
        unfold wt; rw [omegaHaarCompletion_pair_self]; exact omegaHaarCompletion_energy_nonneg _ _
    have e := cumulative p k d a x n
    have f := complement p a (Wave.run p k d x n)
    have g : wt p (Wave.run p k d x n) = wt p x := by
        have q := Wave.iso p k d
        induction n with
        | nil => rfl
        | cons i n ih =>
            cases i
            exact (q _ _).trans (ih (cumulative p k d a x n) (complement p a _))
    have u := TreeR.add_le_add_right (historySum (Traces.signal p k d x a) n) (pos (cut p a x))
    have v := TreeR.add_le_add_right (mass p a (Wave.run p k d x n)) (pos (rest p a (Wave.run p k d x n)))
    rw [zero_add] at u v
    rw [f,g] at v
    exact TreeR.le_trans (e.symm ▸ u) v
/-- Partial removal leaves a second entry: removal alone does not limit the number of entries. -/
theorem twoEntries (a : Bool) {x : H p} (h : Clean p x) (hx : Live (val p (a,light) o x))
      (hc : Live (turn (d a)).1) (hd : Live (turn (d a)).2) :
    𝟘 < sq (Traces.signal p 𝟘 d x a o) ∧ 𝟘 < sq (Traces.signal p 𝟘 d x a (s o)) := by
    have e := rateAt p d a h o
    have f := waiting p d a h o
    have g : 𝟘 < sq (Traces.signal p 𝟘 d x a o) := by
        rw [e]; exact TreeR.mul_pos (Source.positive hd) (Source.positive hx)
    exact ⟨g,by rw [f]; exact TreeR.mul_pos (Source.positive hc) g⟩

/-! The native middle mode, with its material part removed after every step. -/
def kept (x : H p) := S p half (Resonant.light p (Resonant.next p (omegaHaarWitnessBinaryIndex p) (omegaHaarWitnessTernaryIndex p) (x,x)))
theorem keptMode {l : F} {x : H p}
      (h : OmegaHaarAngleMode p (omegaHaarWitnessBinaryIndex p) (omegaHaarWitnessTernaryIndex p) l x) :
    kept p x = S p (half * level l) x := by
    have e : Resonant.light p (Resonant.next p (omegaHaarWitnessBinaryIndex p) (omegaHaarWitnessTernaryIndex p) (x,x)) =
        S p (level l) x := responseLevel p h
    rw [kept,e]
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,mul_assoc]
theorem stepScale (a b : OmegaHaarAnchorIndex) (r : F) (x : H p) : W p a b (S p r x) = S p r (W p a b x) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [← omegaHaarCompletion_responseStep_reverseAdjoint p b a,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_responseStep_reverseAdjoint]
theorem outScale (r : F) (x : H p) : norm p (out p (S p r x)) = (r*r) * norm p (out p x) := by
    have e : out p (S p r x) = S p r (out p x) := by
        apply omegaHaarCompletion_pair_ext p
        intro u
        dsimp only [out,matter,Resonant.next]
        rw [stepScale,stepScale,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_difference_right,left_distrib,mul_neg]
    rw [e,norm,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,← mul_assoc]; rfl
/-- After each removal the next material part has 9/16 of the previous weight. -/
theorem drained : (Resonant.four * Resonant.four) * norm p (out p (kept p (mid p))) = Resonant.nine * norm p (out p (mid p)) := by
    rw [show kept p (mid p) = _ from keptMode p (r96E_P55 p).1,outScale,← mul_assoc]
    refine congrArg (· * norm p (out p (mid p))) ?_
    have h : Resonant.four * (half * half) = 𝟙 := by
        rw [Resonant.four,mul_mul_mul_comm,omegaRealTwo,right_distrib,one_mul,halfUnit,mul_one]
    rw [mul_mul_mul_comm half,mul_mul_mul_comm Resonant.four Resonant.four,h,one_mul,nineSquare]

/-! The angle depends on which two regions are paired and how deep. -/
theorem pairs :
    r249Lambda o TreeN.one (s o) = eps (s (s (s o))) ∧
    (𝟙+𝟙+𝟙+𝟙+𝟙+𝟙)*r249Lambda o (s TreeN.one) (s o) = 𝟙 := by
    refine ⟨?_,?_⟩ <;> exact TOField.le_antisymm (by decide +kernel) (by decide +kernel)
end CNNA.Fresh.DrainCheck
