import WindowRelease

/-! Local detector contact with the actual CL-288 two-book histories.
The two histories come from the same prepared collision stream.
No signal is sent from one detector to the other.
-/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFNativeBinary CNNA.PaperFOutletLimit
open CNNA.PaperFSibling CNNA.PaperFEventWindow CNNA.OmegaTerminalDecision

namespace CNNA.PaperEWindow
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "J" => c109Half
local notation "U" => r173RotationOne
local notation "Ready" => ffDRPPhaseReady
local notation "Record" => ffDRPPhaseRecord

/-- Different local observation times are allowed. -/
theorem budget (b n m : TreeN) : leftRead b n + rightRead b m < 𝟙 := by
  rw [(read_model b n).1,(read_model b m).2]
  exact mixed_time_budget b U (siblingPhase b) r173Rotation_one_unit (siblingPhase_unit b) n m

/-- A constructive disjunction, stronger than the negation of simultaneous exceedance. -/
theorem either_below {a d l r : F} (h : 𝟙 ≤ a+d) (hbudget : l+r < 𝟙) :
    l < a ∨ r < d := by
  have t := TreeR.lt_of_lt_of_le hbudget h
  have u := TreeR.add_lt_add_right (-r) t
  rw [add_assoc,add_neg_cancel,add_zero] at u
  rcases TreeR.lt_cotrans a u with e|e
  · exact Or.inl e
  · have f := TreeR.add_lt_add_right r e
    rw [add_assoc,neg_add_cancel,add_zero] at f
    have g := TreeR.add_lt_add_right (-a) f
    rw [add_comm a r,add_assoc,add_neg_cancel,add_zero,
        add_comm a d,add_assoc,add_neg_cancel,add_zero] at g
    exact Or.inr g

theorem inactive {k x a : F} (hk : 𝟘 ≤ k) (hx : x ≤ a) : k * (x + -a) ≤ 𝟘 := by
  have u := TreeR.add_le_add_right (-a) hx
  rw [add_neg_cancel] at u
  have w := TreeR.mul_le_mul_of_nonneg_left hk u
  rw [mul_zero] at w
  exact w

theorem active_above {k x a : F} (h : 𝟙 ≤ k * (x + -a)) (hk : 𝟘 ≤ k) : a ≤ x := by
  apply TreeR.le_of_not_lt
  intro t
  exact TreeR.not_lt_of_le (TreeR.le_trans h (inactive hk (TreeR.le_of_lt t))) TreeR.zero_lt_one

theorem at_least_one_dark (p : N) (g i : FFLateralSite) (b n m : TreeN)
    (a d k j : F) (h : 𝟙 ≤ a+d) (hk : 𝟘 ≤ k) (hj : 𝟘 ≤ j) :
    contact p g k (leftRead b n + -a) (Ready p g) = Ready p g ∨
    contact p i j (rightRead b m + -d) (Ready p i) = Ready p i := by
  rcases either_below h (budget b n m) with l|r
  · exact Or.inl (contact_ready _ _ _ _ (inactive hk (TreeR.le_of_lt l)))
  · exact Or.inr (contact_ready _ _ _ _ (inactive hj (TreeR.le_of_lt r)))

/-- The left asymptote exceeds the local saturation point strictly.
Both onset and gain are detector parameters. -/
def Margin (a k : F) := 𝟙 < k * (ofQ (halfQ + fifthQ) + -a)

theorem eventually_saturated (a k : F) (hm : Margin a k)
    (w : TreeN → TreeN) (hw : LongWindow w) :
    ∃ t, ∀ b, TreeN.PathLE t b → 𝟙 < k * (leftRead b (w b) + -a) := by
  have hl := (actual_register_limits w hw).1
  have hc := TreeR.converges_add
    (TreeR.converges_mul (omegaRealConverges_constant k)
      (TreeR.converges_add hl (omegaRealConverges_constant (-a))))
    (omegaRealConverges_constant (-𝟙))
  have hp := TreeR.add_lt_add_right (-𝟙) hm
  rw [add_neg_cancel] at hp
  obtain ⟨t,ht⟩ := eventual_positive hp hc
  refine ⟨t,fun b hb => ?_⟩
  have q := TreeR.add_lt_add_right 𝟙 (ht b hb)
  rw [zero_add,add_assoc,neg_add_cancel,add_zero,← (read_model b (w b)).1] at q
  exact q

theorem all_other_times {a d k j : F} {b n : TreeN}
    (h : 𝟙 ≤ a+d) (hk : 𝟘 ≤ k) (hj : 𝟘 ≤ j)
    (hs : 𝟙 ≤ k * (leftRead b n + -a)) (m : TreeN) :
    j * (rightRead b m + -d) ≤ 𝟘 := by
  rcases either_below h (budget b n m) with l|r
  · exact False.elim (TreeR.not_lt_of_le (active_above hs hk) l)
  · exact inactive hj (TreeR.le_of_lt r)

/-- For one locally scheduled contact per arm, the left bank becomes a
    single actual age-one record and the right stays charged at every
    possible right read time. Both books already have positive weight. -/
theorem exclusive (p : N) (g i : FFLateralSite) (a d k j : F)
    (h : 𝟙 ≤ a+d) (hk : 𝟘 ≤ k) (hj : 𝟘 ≤ j) (hm : Margin a k)
    (w : TreeN → TreeN) (hw : LongWindow w) :
    ∃ t, ∀ b, TreeN.PathLE t b →
      J < leftRead b (w b) ∧ ofQ quarterQ < rightRead b (w b) ∧
      contact p g k (leftRead b (w b) + -a) (Ready p g) = Record p g (s o) ∧
      ∀ m, contact p i j (rightRead b m + -d) (Ready p i) = Ready p i := by
  obtain ⟨t,ht⟩ := eventually_saturated a k hm w hw
  obtain ⟨u,hu⟩ := two_margins w hw
  refine ⟨TreeN.maxN t u, fun b hb => ?_⟩
  have hs := TreeR.le_of_lt (ht b (TreeN.le_trans (TreeN.le_maxN_left t u) hb))
  obtain ⟨l,r⟩ := hu b (TreeN.le_trans (TreeN.le_maxN_right t u) hb)
  rw [← (read_model b (w b)).1] at l
  rw [← (read_model b (w b)).2] at r
  exact ⟨l,r,contact_fire _ _ _ _ hs,fun m =>
    contact_ready _ _ _ _ (all_other_times h hk hj hs m)⟩

def ten : F := ofQ fiveQ + ofQ fiveQ

theorem ten_pos : 𝟘 < ten := by
  have h : (𝟘 : F) < ofQ fiveQ := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ five_pos
  have u := TreeR.add_lt_add_right (ofQ fiveQ) h
  rw [zero_add] at u
  exact TreeR.lt_trans h u

theorem ten_margin : Margin J ten := by
  unfold Margin ten
  rw [ofQ_add,halfR_agree,add_comm J,add_assoc,add_neg_cancel,add_zero,
      right_distrib,← ofQ_mul,fifth_inverse,ofQ_one]
  have h := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
  rw [zero_add] at h
  exact h

theorem half_budget : (𝟙 : F) ≤ J+J := by
  rw [c109_half_double]
  exact TreeR.le_refl _

/-- Explicit gain, threshold and observation family. -/
theorem cubic_exclusive (p : N) (g i : FFLateralSite) :
    ∃ t, ∀ b, TreeN.PathLE t b →
      J < leftRead b (cubicWindow b) ∧ ofQ quarterQ < rightRead b (cubicWindow b) ∧
      contact p g ten (leftRead b (cubicWindow b) + -J) (Ready p g) = Record p g (s o) ∧
      ∀ m, contact p i ten (rightRead b m + -J) (Ready p i) = Ready p i :=
  exclusive p g i J J ten ten half_budget (TreeR.le_of_lt ten_pos)
    (TreeR.le_of_lt ten_pos) ten_margin cubicWindow cubic_long_window

end CNNA.PaperEWindow
