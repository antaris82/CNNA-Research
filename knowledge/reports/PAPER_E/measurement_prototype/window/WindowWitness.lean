import WindowBinary

/-! No asymptotic index or unknown time in this specimen.
Arity two, native sibling beat, equal onset 1/2, gain 2^9 on both copies.
An emitted pulse is used at the next contact. -/
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeSampling CNNA.PaperFNativeBinary CNNA.PaperFOutletLimit
open CNNA.PaperFSibling CNNA.PaperFEventWindow CNNA.OmegaTerminalDecision
open CNNA.JointStep
namespace CNNA.PaperEWindow.Binary
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "t1" => TreeN.one
local notation "t2" => s t1
local notation "t3" => s t2
local notation "J" => c109Half
local notation "Q" => ofQ quarterQ
local notation "N" => OmegaNode o
local notation "Ready" => ffDRPPhaseReady
local notation "Record" => ffDRPPhaseRecord
local notation "z" => siblingPhase o

theorem e_nonneg : 𝟘 ≤ e := by
  rw [e,← ofQ_zero]
  exact ofQ_le_ofQ (TOField.le_of_lt (eps_pos _))

theorem e_small : e ≤ ofQ (eps t3) := by
  rw [e,eps_add,ofQ_mul]
  have h : (𝟘 : F) < ofQ (eps t3) := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (eps_pos _)
  have w : ofQ (eps t3) ≤ (𝟙 : F) := by
    rw [← ofQ_one]
    exact ofQ_le_ofQ (eps_le_one _)
  have u := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt h) w
  rw [mul_one] at u
  exact u

theorem residual_pos : 𝟘 ≤ 𝟙 + -e := by
  have h := TreeR.add_le_add_right (-e)
    (TreeR.le_of_lt (native_outlet_survival_interval o).2)
  rw [smallest_survival] at h
  change e + -e ≤ _ at h
  rw [add_neg_cancel] at h
  exact h

theorem residual_small : 𝟙 + -e ≤ 𝟙 := by
  have h := TreeR.add_le_add_left (𝟙 : F) (TreeR.neg_le_neg e_nonneg)
  rw [neg_zero,add_zero] at h
  exact h

theorem weighted_lower : 𝟙 + Q ≤ (𝟙 + -e)*(𝟙 + y) := by
  have hh : J ≤ 𝟙 := by
    have h := TreeR.add_le_add_right J (TreeR.le_of_lt c109_half_pos)
    rw [zero_add,c109_half_double] at h
    exact h
  have hq : e*(𝟙 + J) ≤ Q := by
    have h := TreeR.mul_le_mul_of_nonneg_left e_nonneg (TreeR.add_le_add_left 𝟙 hh)
    rw [left_distrib e 𝟙 𝟙,mul_one] at h
    have w := TreeR.add_le_add e_small e_small
    rw [← ofQ_add,eps_succ_add] at w
    exact TreeR.le_trans h w
  have u := TreeR.add_le_add_left (𝟙+J) (TreeR.neg_le_neg hq)
  have t : 𝟙+J + -Q = 𝟙 + Q := by
    rw [← q_double,add_assoc,add_assoc,add_neg_cancel,add_zero]
  rw [t] at u
  have v := TreeR.mul_le_mul_of_nonneg_left residual_pos (TreeR.add_le_add_left 𝟙 y_lower)
  apply TreeR.le_trans _ v
  rw [right_distrib,one_mul,neg_mul]
  exact u

theorem margin_two : e*Q*J ≤ rightRead o t2 + -J := by
  have w := TreeR.mul_le_mul_of_nonneg_left e_nonneg weighted_lower
  have u := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) w
  rw [mul_comm J,mul_comm J,← mul_assoc e (𝟙 + -e),mul_comm e (𝟙 + -e),
      mul_assoc ((𝟙 + -e)*e),left_distrib e 𝟙 Q,mul_one,right_distrib e] at u
  have h := TreeR.add_le_add_right (-(e*J)) u
  rw [add_comm (e*J),add_assoc,add_neg_cancel,add_zero] at h
  rw [book_initial.2.2,add_assoc,right_distrib 𝟙 (-e) J,one_mul,neg_mul,
      add_comm J (-(e*J)),add_assoc (-(e*J)),add_neg_cancel,add_zero]
  exact h

theorem steep_pos : 𝟘 < steep := by
  rw [steep,← ofQ_zero]
  exact ofQ_lt_ofQ (TOField.inv_pos (eps_pos _))

theorem steep_unit : steep * (e*Q*J) = 𝟙 := by
  rw [steep,e,← halfR_agree,← ofQ_mul,← ofQ_mul,← ofQ_mul]
  rw [mul_assoc (eps (t3+t3))]
  have h : quarterQ*halfQ = eps t3 := (eps_add t2 t1).symm
  rw [h,← eps_add (t3+t3) t3,mul_comm, TField.mul_inv_cancel _ (ne_zero_of_pos (eps_pos _)),ofQ_one]

theorem active_two : 𝟙 ≤ steep * (rightRead o t2 + -J) := by
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt steep_pos) margin_two
  rw [steep_unit] at h
  exact h

theorem pending_one : rightRead o t1 ≤ J := by
  have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) residual_small
  rw [mul_one,mul_comm] at h
  rw [book_initial.2.1]
  exact h

theorem silent_left (n : TreeN) : steep * (leftRead o n + -J) ≤ 𝟘 := by
  rcases either_below half_budget (budget o n t2) with l|r
  · exact inactive (TreeR.le_of_lt steep_pos) (TreeR.le_of_lt l)
  · exact False.elim (TreeR.not_lt_of_le (active_above active_two (TreeR.le_of_lt steep_pos)) r)

def setting (g i : FFLateralSite) : Setting := ⟨g,i,J,J,steep,steep⟩

theorem right_pending (p : N) (i : FFLateralSite) :
    series p i J steep (rightRead o) t1 = Ready p i ∧
    series p i J steep (rightRead o) t2 = Ready p i := by
  have h₀ : rightRead o o ≤ J := by
    rw [book_initial.1]
    exact TreeR.le_of_lt c109_half_pos
  have h₁ : series p i J steep (rightRead o) t1 = Ready p i :=
    contact_ready _ _ _ _ (inactive (TreeR.le_of_lt steep_pos) h₀)
  exact ⟨h₁,by rw [series_step,h₁,contact_ready _ _ _ _
    (inactive (TreeR.le_of_lt steep_pos) pending_one)]⟩

theorem one_record (p : N) (i : FFLateralSite) (n : TreeN) :
    series p i J steep (rightRead o) (t3 + n) = Record p i (s n) := by
  induction n with
  | nil =>
    change series p i J steep (rightRead o) (t3 + o) = _
    rw [TreeN.add_zero,series_step,(right_pending p i).2,contact_fire _ _ _ _ active_two]
    rfl
  | cons u n ih =>
    cases u
    change series p i J steep (rightRead o) (t3 + s n) = Record p i (s (s n))
    rw [TreeN.add_succ,series_step,ih,contact_old]

/-- At every time the left bank is charged. On the right the first
    two updates leave the bank charged, the third transfers all of it
    into a single age-one record, and that same record ages forever. -/
theorem witness (p : N) (g i : FFLateralSite) :
    (∀ m, (drive p (setting g i) o z m).bankL = Ready p g) ∧
    (drive p (setting g i) o z t1).bankR = Ready p i ∧
    (drive p (setting g i) o z t2).bankR = Ready p i ∧
    ∀ n, (drive p (setting g i) o z (t3+n)).bankR = Record p i (s n) := by
  refine ⟨fun m => ?_,?_,?_,fun n => ?_⟩
  · exact (series_model p (setting g i) o z m).1.trans
      (series_dark p g J steep (leftRead o) silent_left m)
  · exact (series_model p (setting g i) o z t1).2.trans (right_pending p i).1
  · exact (series_model p (setting g i) o z t2).2.trans (right_pending p i).2
  · exact (series_model p (setting g i) o z (t3+n)).2.trans (one_record p i n)

theorem lamp_witness (p : N) (g i : FFLateralSite) (m n : TreeN) :
    lamp p g (drive p (setting g i) o z m).bankL = 𝟘 ∧
    lamp p i (drive p (setting g i) o z t1).bankR = 𝟘 ∧
    lamp p i (drive p (setting g i) o z t2).bankR = 𝟘 ∧
    lamp p i (drive p (setting g i) o z (t3+n)).bankR = 𝟙 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := witness p g i
  rw [h₁,h₂,h₃,h₄,lamp_ready,lamp_ready,lamp_record]
  exact ⟨rfl,rfl,rfl,rfl⟩

end CNNA.PaperEWindow.Binary
