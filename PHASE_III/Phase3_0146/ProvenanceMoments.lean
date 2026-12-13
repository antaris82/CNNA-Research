import Phase3_0145.RecordApply

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "ip" => omegaHaarCompletion_pair
local notation "hld" => (fun z => p3daBinaryMode (oZ z) [p3daBinaryChild])
local notation "inp" => (fun z => p3raIncoming z TreeN.zero)
local notation "L" => p3csStep
local notation "n2" => TreeN.succ TreeN.one
local notation "n3" => TreeN.succ n2
local notation "n4" => TreeN.succ n3
local notation "n5" => TreeN.succ n4
local notation "c" => TreeR.ofQ ((natCast n4 : QStar) * inv (natCast n5))
local notation "q" => (fun n : TreeN => TreeR.ofQ ((𝟙 : QStar) * inv (natCast n)))
local notation "n8" => TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ n4)))
local notation "s" => (fun k : TreeN => TreeR.ofQ ((natCast k : QStar) * inv (natCast n8)))

theorem p3pm_hold_one (z : TreeZ) : ip (oZ z) (hld z) (L z (hld z)) = c := by
  rw [p3ca_actual_h,r169Frame_pair_right,p3da_binary_mode_unit,p3ra_emitted_held_orth,
    mul_one,mul_zero,add_zero]

theorem p3pm_hold_two (z : TreeZ) : ip (oZ z) (hld z) (L z (L z (hld z))) = c*c := by
  rw [p3ca_actual_two_step_held,r169Frame_pair_right,p3da_binary_mode_unit,mul_one]
  unfold p3tbHeldMark
  rw [r169Frame_pair_right,p3ra_emitted_held_orth,p3ra_emitted_held_orth,
    mul_zero,mul_zero,zero_add,mul_zero,add_zero]

theorem p3pm_input_one (z : TreeZ) : ip (oZ z) (inp z) (L z (inp z)) = 𝟘 := by
  change ip (oZ z) (inp z) (L z (p3daBinaryMode (oZ z) [])) = 𝟘
  rw [p3ca_actual_i,r169Frame_pair_right,omegaHaarCompletion_pair_comm _ (inp z) (hld z),
    p3ra_h_i,omegaHaarCompletion_pair_comm _ (inp z) (p3csEmitted z TreeN.zero),p3ra_r_i,
    mul_zero,mul_zero,add_zero]

theorem p3pm_input_two (z : TreeZ) : ip (oZ z) (inp z) (L z (L z (inp z))) = 𝟘 := by
  change ip (oZ z) (inp z) (L z (L z (p3daBinaryMode (oZ z) []))) = 𝟘
  rw [p3ca_actual_i]
  rw [p3tb_linear_frame (oZ z) (L z) _ _ _ _ (p3ca_step_add z) (p3ca_step_scale z)]
  rw [r169Frame_pair_right,p3cs_actual_shift,omegaHaarCompletion_pair_comm _ (inp z) (p3csEmitted z (TreeN.succ TreeN.zero)),
    p3ra_r_i,p3ca_actual_h,r169Frame_pair_right,
    omegaHaarCompletion_pair_comm _ (inp z) (hld z),p3ra_h_i,
    omegaHaarCompletion_pair_comm _ (inp z) (p3csEmitted z TreeN.zero),p3ra_r_i]
  simp only [mul_zero,add_zero]

def p3pmMomentScore (z : TreeZ) (x : H (oZ z)) : TreeR QStar :=
  s n3 + (q n2 * ip (oZ z) x (L z x) + q (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ n4)))) *
    ip (oZ z) x (L z (L z x)))

theorem p3pm_score_input (z : TreeZ) : p3pmMomentScore z (inp z) = s n3 := by
  unfold p3pmMomentScore
  rw [p3pm_input_one,p3pm_input_two,mul_zero,mul_zero,add_zero,add_zero]

theorem p3pm_score_held (z : TreeZ) :
    p3pmMomentScore z (hld z) =
      s n3 + (q n2 * c + q (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ n4)))) * (c*c)) := by
  unfold p3pmMomentScore
  rw [p3pm_hold_one,p3pm_hold_two]


def p3pmIter (z : TreeZ) : TreeN → H (oZ z) → H (oZ z)
  | [], x => x
  | _::k, x => L z (p3pmIter z k x)

theorem p3pm_iter_pair (z : TreeZ) (k : TreeN) (x y : H (oZ z)) :
    ip (oZ z) (p3pmIter z k x) (p3pmIter z k y) = ip (oZ z) x y := by
  induction k with
  | nil => rfl
  | cons u k ih =>
    cases u
    rw [p3pmIter,p3pmIter,p3cs_step_pair,ih]

theorem p3pm_iter_commute (z : TreeZ) (k : TreeN) (x : H (oZ z)) :
    p3pmIter z k (L z x) = L z (p3pmIter z k x) := by
  induction k with
  | nil => rfl
  | cons u k ih =>
    cases u
    rw [p3pmIter,p3pmIter,ih]

theorem p3pm_score_conserved (z : TreeZ) (k : TreeN) (x : H (oZ z)) :
    p3pmMomentScore z (p3pmIter z k x) = p3pmMomentScore z x := by
  unfold p3pmMomentScore
  rw [← p3pm_iter_commute,← p3pm_iter_commute,
    p3pm_iter_pair,p3pm_iter_pair]

def p3pmCumulative (a : TreeN → TreeR QStar) : TreeN → TreeR QStar
  | [] => 𝟘
  | _::k => p3pmCumulative a k + a k * a k

theorem p3pm_cumulative_monotone (a : TreeN → TreeR QStar) (k : TreeN) :
    p3pmCumulative a k ≤ p3pmCumulative a (TreeN.succ k) := by
  show p3pmCumulative a k ≤ p3pmCumulative a k + a k * a k
  have h := TreeR.add_le_add_left (p3pmCumulative a k) (omegaReal_square_nonneg (a k))
  rw [add_zero] at h
  exact h


def p3pmPower (a : TreeR QStar) : TreeN → TreeR QStar
  | [] => 𝟙
  | _::k => a * p3pmPower a k

theorem p3pm_iter_frame (z : TreeZ) (k : TreeN) (x y : H (oZ z)) (a b : TreeR QStar) :
    p3pmIter z k (r169Frame (oZ z) x y a b) =
      r169Frame (oZ z) (p3pmIter z k x) (p3pmIter z k y) a b := by
  induction k with
  | nil => rfl
  | cons u k ih =>
    cases u
    rw [p3pmIter,ih,p3pmIter,p3pmIter]
    exact p3tb_linear_frame (oZ z) (L z) _ _ _ _ (p3ca_step_add z) (p3ca_step_scale z)

theorem p3pm_iter_emit (z : TreeZ) (k : TreeN) :
    p3pmIter z k (p3csEmitted z TreeN.zero) = p3csEmitted z (k) := by
  induction k with
  | nil => rfl
  | cons u k ih =>
    cases u
    rw [p3pmIter,ih,p3cs_actual_shift]; rfl

local notation "d" => TreeR.ofQ ((natCast n3 : QStar) * inv (natCast n5))

theorem p3pm_hold_orbit (z : TreeZ) (k : TreeN) :
    p3pmIter z (TreeN.succ k) (hld z) =
      r169Frame (oZ z) (p3pmIter z k (hld z)) (p3csEmitted z (k)) c d := by
  show L z (p3pmIter z k (hld z)) = _; rw [← p3pm_iter_commute,p3ca_actual_h,p3pm_iter_frame,p3pm_iter_emit]

theorem p3pm_hold_all_moments (z : TreeZ) (k : TreeN) :
    ip (oZ z) (hld z) (p3pmIter z k (hld z)) = p3pmPower c k := by
  induction k with
  | nil => exact p3da_binary_mode_unit _ _
  | cons u k ih =>
    cases u; show ip (oZ z) (hld z) (p3pmIter z (TreeN.succ k) (hld z)) = c * p3pmPower c k
    rw [p3pm_hold_orbit,r169Frame_pair_right,ih,p3ra_emitted_held_orth,
      mul_zero,add_zero]

theorem p3pm_depth_succ_ne (k : TreeN) : TreeN.succ k ≠ TreeN.zero := by
  intro h
  change TreeN.succ k = TreeN.zero at h
  cases h

theorem p3pm_hold_all_entries (z : TreeZ) (k : TreeN) :
    ip (oZ z) (p3csEmitted z TreeN.zero) (p3pmIter z (TreeN.succ k) (hld z)) =
      d * p3pmPower c k := by
  induction k with
  | nil =>
    rw [p3pm_hold_orbit,r169Frame_pair_right]
    change c * ip (oZ z) (p3csEmitted z TreeN.zero) (hld z) +
      d * ip (oZ z) (p3csEmitted z TreeN.zero) (p3csEmitted z TreeN.zero) = d * 𝟙
    rw [p3ra_r_h,p3cs_emitted_unit,mul_zero,zero_add]
  | cons u k ih =>
    cases u; show ip (oZ z) (p3csEmitted z TreeN.zero) (p3pmIter z (TreeN.succ (TreeN.succ k)) (hld z)) = d * (c * p3pmPower c k)
    rw [p3pm_hold_orbit,r169Frame_pair_right,ih,omegaHaarCompletion_pair_comm _ (p3csEmitted z TreeN.zero),
      p3cs_emitted_orthogonal z _ _ (p3pm_depth_succ_ne k),mul_zero,add_zero,
      ← mul_assoc, mul_comm c d,mul_assoc]


theorem p3pm_input_pullback (z : TreeZ) (k : TreeN) (x : H (oZ z)) :
    ip (oZ z) (inp z) (p3pmIter z k x) = ip (oZ z) (p3raIncoming z (k)) x := by
  induction k generalizing x with
  | nil => rfl
  | cons u k ih =>
    cases u
    rw [p3pmIter,← p3pm_iter_commute,ih,p3ca_step_adj]; rfl

theorem p3pm_input_all_positive_moments (z : TreeZ) (k : TreeN) :
    ip (oZ z) (inp z) (p3pmIter z (TreeN.succ k) (inp z)) = 𝟘 := by
  rw [p3pm_input_pullback]
  exact p3ra_i_orth z _ _ (p3pm_depth_succ_ne k)


theorem p3pm_entry_mass (k : TreeN) :
    p3pmCumulative (fun j => d * p3pmPower c j) k +
      p3pmPower c k * p3pmPower c k = 𝟙 := by
  induction k with
  | nil => rw [p3pmCumulative,p3pmPower,one_mul,zero_add]
  | cons u k ih =>
    cases u
    rw [p3pmCumulative,p3pmPower]
    let t := p3pmPower c k
    change (p3pmCumulative (fun j => d * p3pmPower c j) k + (d*t)*(d*t)) + (c*t)*(c*t) = _
    rw [mul_mul_mul_comm d t d t,mul_mul_mul_comm c t c t,add_assoc,← right_distrib,
      p3ca_unit,one_mul]
    exact ih


theorem p3pm_iter_add (z : TreeZ) (j k : TreeN) (x : H (oZ z)) :
    p3pmIter z (j+k) x = p3pmIter z k (p3pmIter z j x) := by
  induction k with
  | nil => exact congrArg (fun t => p3pmIter z t x) (TreeN.add_zero j)
  | cons u k ih =>
    cases u; show p3pmIter z (j + TreeN.succ k) x = p3pmIter z (TreeN.succ k) (p3pmIter z j x)
    rw [TreeN.add_succ]; show L z (p3pmIter z (j+k) x) = L z (p3pmIter z k (p3pmIter z j x)); rw [ih]

theorem p3pm_hold_exact_output_cell (z : TreeZ) (j k : TreeN) :
    ip (oZ z) (p3csEmitted z (k)) (p3pmIter z (TreeN.succ j+k) (hld z)) =
      d * p3pmPower c j := by
  rw [← p3pm_iter_emit,p3pm_iter_add,p3pm_iter_pair,p3pm_hold_all_entries]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3pm_hold_one
#print axioms LocalStar.Rootless.p3pm_hold_two
#print axioms LocalStar.Rootless.p3pm_input_one
#print axioms LocalStar.Rootless.p3pm_input_two
#print axioms LocalStar.Rootless.p3pm_score_input
#print axioms LocalStar.Rootless.p3pm_score_held
#print axioms LocalStar.Rootless.p3pm_iter_pair
#print axioms LocalStar.Rootless.p3pm_iter_commute
#print axioms LocalStar.Rootless.p3pm_score_conserved
#print axioms LocalStar.Rootless.p3pm_cumulative_monotone
#print axioms LocalStar.Rootless.p3pm_iter_frame
#print axioms LocalStar.Rootless.p3pm_iter_emit
#print axioms LocalStar.Rootless.p3pm_hold_orbit
#print axioms LocalStar.Rootless.p3pm_hold_all_moments
#print axioms LocalStar.Rootless.p3pm_depth_succ_ne
#print axioms LocalStar.Rootless.p3pm_hold_all_entries
#print axioms LocalStar.Rootless.p3pm_input_pullback
#print axioms LocalStar.Rootless.p3pm_input_all_positive_moments
#print axioms LocalStar.Rootless.p3pm_entry_mass
#print axioms LocalStar.Rootless.p3pm_iter_add
#print axioms LocalStar.Rootless.p3pm_hold_exact_output_cell
