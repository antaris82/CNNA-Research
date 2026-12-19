import CommonCompression

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.CommonModulus
open Energy FTree Ground CommonCompression

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "d" => r86C_haarDist
local notation "n" => r85D_energyNorm
local notation "s" => TreeN.succ
local notation "u" => TreeN.one

private def halfSpanQ : QStar := 𝟙 + eps u
private def halfSpan : F := ofQ halfSpanQ
def readTolerance : F := ofQ (eps (s (s u)) : QStar)
def outputTolerance : F := ofQ (eps (s (s u)) : QStar)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem span_nonneg : (𝟘 : F) ≤ halfSpan := by
  apply TreeR.ofQ_le_ofQ
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem span_square : (𝟙 : F) + 𝟙 ≤ halfSpan * halfSpan := by
  unfold halfSpan
  rw [← TreeR.ofQ_one, ← TreeR.ofQ_add, ← TreeR.ofQ_mul]
  apply TreeR.ofQ_le_ofQ
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem tolerances_strict :
    ((halfSpan + outputTolerance) + readTolerance) + readTolerance < (𝟙 : F) + 𝟙 := by
  unfold halfSpan outputTolerance readTolerance
  rw [← TreeR.ofQ_add, ← TreeR.ofQ_add, ← TreeR.ofQ_add, ← TreeR.ofQ_one, ← TreeR.ofQ_add]
  apply TreeR.ofQ_lt_ofQ
  unfold halfSpanQ
  rw [add_assoc (𝟙 : QStar), add_assoc (𝟙 : QStar), add_assoc (𝟙 : QStar),
    add_assoc (eps (K := QStar) u), add_assoc (eps (K := QStar) u),
    eps_succ_add]
  decide +kernel

private theorem norm_le_one (p : N) (v : H p) (h : E p v ≤ 𝟙) : n p v ≤ 𝟙 :=
  r67C_le_of_sq_le _ _ (TreeR.ofQ_le_ofQ (TOField.le_of_lt TOField.zero_lt_one))
    (by rw [r85D_energyNorm_square, mul_one]; exact h)

private theorem norm_at_unit (p : N) (v : H p) (h : E p v = 𝟙) : n p v = 𝟙 := by
  unfold r85D_energyNorm
  rw [h]
  exact (r84C_sqrtR_unique 𝟙 𝟙 (TreeR.ofQ_le_ofQ (TOField.le_of_lt TOField.zero_lt_one))
    (TreeR.ofQ_le_ofQ (TOField.le_of_lt TOField.zero_lt_one)) (mul_one _)).symm

private theorem unit_read (p : N) (x v w : H p) (hv : E p v = 𝟙)
    (hp : B p w v = B p x v) : (𝟙 : F) ≤ d p v w + B p x v := by
  have hc := r85D_pair_le_norm_mul p (D p v w) v
  rw [norm_at_unit p v hv, mul_one, omegaHaarCompletion_pair_difference_left,
    hp, omegaHaarCompletion_pair_self, hv] at hc
  change (𝟙 : F) + -(B p x v) ≤ d p v w at hc
  have ha := TreeR.add_le_add_right (B p x v) hc
  rwa [add_assoc, neg_add_cancel, add_zero] at ha

private theorem changed_input_read (p : N) (x y v : H p) (hv : E p v = 𝟙) :
    B p y v ≤ d p y x + B p x v := by
  have hc := r85D_pair_le_norm_mul p (D p y x) v
  rw [norm_at_unit p v hv, mul_one, omegaHaarCompletion_pair_difference_left] at hc
  change B p y v + -(B p x v) ≤ d p y x at hc
  have ha := TreeR.add_le_add_right (B p x v) hc
  rwa [add_assoc, neg_add_cancel, add_zero] at ha

private theorem orthogonal_read_sum (p : N) (x v w : H p) (cap : F)
    (hx : E p x ≤ 𝟙) (hv : E p v = 𝟙) (hw : E p w = 𝟙)
    (horth : B p v w = 𝟘) (hcap : 𝟘 ≤ cap) (hsq : 𝟙 + 𝟙 ≤ cap * cap) :
    B p x v + B p x w ≤ cap := by
  have hrev : B p w v = 𝟘 := (omegaHaarCompletion_pair_comm p _ _).trans horth
  have he : E p (A p v w) = (𝟙 : F) + 𝟙 := by
    rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
      horth, hrev, add_zero, zero_add, omegaHaarCompletion_pair_self,
      omegaHaarCompletion_pair_self, hv, hw]
  have hnorm : n p (A p v w) ≤ cap :=
    r67C_le_of_sq_le _ _ hcap (by rw [r85D_energyNorm_square, he]; exact hsq)
  have hc := r85D_pair_le_norm_mul p x (A p v w)
  rw [omegaHaarCompletion_pair_add_right] at hc
  have hh := TreeR.mul_le_mul_of_nonneg_left (r85D_energyNorm_nonneg p (A p v w))
    (norm_le_one p x hx)
  rw [mul_one, mul_comm] at hh
  exact TreeR.le_trans hc (TreeR.le_trans hh hnorm)

theorem orthogonal_read_budget (p : N) (x y v z w q : H p) (cap : F)
    (hx : E p x ≤ 𝟙) (hv : E p v = 𝟙) (hz : E p z = 𝟙)
    (horth : B p v z = 𝟘) (hp : B p w v = B p x v) (hq : B p q z = B p y z)
    (hcap : 𝟘 ≤ cap) (hsq : 𝟙 + 𝟙 ≤ cap * cap) :
    (𝟙 : F) + 𝟙 ≤ ((cap + d p y x) + d p v w) + d p z q := by
  have ht := TreeR.add_le_add (unit_read p x v w hv hp) (unit_read p y z q hz hq)
  rw [add_add_add_comm (d p v w) (B p x v) (d p z q) (B p y z),
    add_comm (d p v w + d p z q) (B p x v + B p y z)] at ht
  have hb := TreeR.add_le_add_left (B p x v) (changed_input_read p x y z hz)
  rw [add_comm (d p y x) (B p x z), ← add_assoc] at hb
  have hb' := TreeR.le_trans hb (TreeR.add_le_add_right (d p y x)
    (orthogonal_read_sum p x v z cap hx hv hz horth hcap hsq))
  have hend := TreeR.le_trans ht (TreeR.add_le_add_right (d p v w + d p z q) hb')
  rwa [← add_assoc] at hend

theorem read_sum_obstruction (p : N) (x y v z w q : H p)
    (hx : E p x ≤ 𝟙) (hv : E p v = 𝟙) (hz : E p z = 𝟙)
    (horth : B p v z = 𝟘) (hp : B p w v = B p x v) (hq : B p q z = B p y z)
    (hclose : d p y x ≤ outputTolerance) :
    ¬ (d p v w ≤ readTolerance ∧ d p z q ≤ readTolerance) := by
  intro err
  have ht := orthogonal_read_budget p x y v z w q halfSpan hx hv hz horth hp hq span_nonneg span_square
  have hb := TreeR.add_le_add (TreeR.add_le_add (TreeR.add_le_add_left halfSpan hclose) err.1) err.2
  exact TreeR.not_lt_of_le (TreeR.le_trans ht hb) tolerances_strict

theorem actual_small_output_gap_obstructs_two_reads (p : N) (b : TreeN)
    (c : Child (r248Arity b)) (x y : H p) (hx : E p x ≤ 𝟙)
    (hclose : d p y x ≤ outputTolerance) :
    ¬ (d p (quarterProbe p b c) (ffO4ActiveProjection p b c x) ≤ readTolerance ∧
       d p (quarterProbe p (s b) (liftChild b c))
         (ffO4ActiveProjection p (s b) (liftChild b c) y) ≤ readTolerance) :=
  read_sum_obstruction p x y _ _ _ _ hx (quarter_unit p b c) (quarter_unit p (s b) (liftChild b c))
    (consecutive_quarters_orthogonal p b c) (active_pair p b c x 𝟘 (-𝟙))
    (active_pair p (s b) (liftChild b c) y 𝟘 (-𝟙)) hclose

theorem base_to_fixed_edge_dyadic (p : N) (b k : TreeN) (c : Child (r248Arity b))
    (h : TreeN.PathLE (twoPow (s (k + k))) (r248Arity b)) :
    d p (baseProbe p b c) (commonEdgeProbe p c.idx) ≤ ofQ (eps k : QStar) := by
  apply r67C_le_of_sq_le _ _ (TreeR.ofQ_le_ofQ (eps_nonneg k))
  rw [r86C_haarDist_square, base_to_common_edge_sqdist]
  have hi : inv (natCast (r248Arity b) : QStar) ≤ eps (s (k + k)) :=
    TOField.inv_le_inv (TOField.natCast_twoPow_pos (s (k + k))) (TOField.natCast_le h)
  have ht := TreeR.add_le_add (TreeR.ofQ_le_ofQ hi) (TreeR.ofQ_le_ofQ hi)
  rw [← TreeR.ofQ_add, ← TreeR.ofQ_add, eps_succ_add, eps_add, TreeR.ofQ_mul] at ht
  exact ht

theorem consecutive_inputs_dyadic (p : N) (b k : TreeN) (c : Child (r248Arity b))
    (h : TreeN.PathLE (twoPow (s (s k + s k))) (r248Arity b)) :
    d p (baseProbe p (s b) (liftChild b c)) (baseProbe p b c) ≤ ofQ (eps k : QStar) := by
  have h₀ := base_to_fixed_edge_dyadic p b (s k) c h
  have h₁ := base_to_fixed_edge_dyadic p (s b) (s k) (liftChild b c)
    (TreeN.le_trans h (TreeN.le_succ _))
  have ht := r87C_haarDist_triangle p (baseProbe p (s b) (liftChild b c))
    (commonEdgeProbe p c.idx) (baseProbe p b c)
  rw [r87C_haarDist_comm p (commonEdgeProbe p c.idx)] at ht
  have he := TreeR.add_le_add h₁ h₀
  rw [← TreeR.ofQ_add, eps_succ_add] at he
  exact TreeR.le_trans ht he

theorem no_same_step_with_shared_modulus (p : N) (U : H p → H p)
    (hunit : ∀ b (c : Child (r248Arity b)), E p (U (baseProbe p b c)) ≤ 𝟙)
    (hmod : ∃ k : TreeN, ∀ x y, d p y x ≤ ofQ (eps k : QStar) →
      d p (U y) (U x) ≤ outputTolerance) :
    ¬ ∀ b (c : Child (r248Arity b)),
      d p (quarterProbe p b c) (ffO4ActiveProjection p b c (U (baseProbe p b c)))
        ≤ readTolerance := by
  intro hall
  obtain ⟨k, hk⟩ := hmod
  let b := twoPow (s (s k + s k))
  let c : Child (r248Arity b) := ⟨TreeN.zero, TreeN.zero_lt_succ _⟩
  have hb : TreeN.PathLE (twoPow (s (s k + s k))) (r248Arity b) :=
    TreeN.le_trans (TreeN.le_succ b) (TreeN.le_succ (s b))
  have hh := actual_small_output_gap_obstructs_two_reads p b c
    (U (baseProbe p b c)) (U (baseProbe p (s b) (liftChild b c))) (hunit b c)
    (hk _ _ (consecutive_inputs_dyadic p b k c hb))
  exact hh ⟨hall b c, hall (s b) (liftChild b c)⟩
theorem no_same_step_continuous_at_fixed_edge (p : N) (U : H p → H p)
    (hunit : ∀ b (c : Child (r248Arity b)), E p (U (baseProbe p b c)) ≤ 𝟙)
    (hcont : ∃ k : TreeN, ∀ x, d p x (commonEdgeProbe p TreeN.zero) ≤ ofQ (eps k : QStar) →
      d p (U x) (U (commonEdgeProbe p TreeN.zero)) ≤ ofQ (eps (s (s (s u))) : QStar)) :
    ¬ ∀ b (c : Child (r248Arity b)),
      d p (quarterProbe p b c) (ffO4ActiveProjection p b c (U (baseProbe p b c)))
        ≤ readTolerance := by
  intro hall
  obtain ⟨k, hk⟩ := hcont
  let b := twoPow (s (k + k))
  let c : Child (r248Arity b) := ⟨TreeN.zero, TreeN.zero_lt_succ _⟩
  let x := baseProbe p b c
  let y := baseProbe p (s b) (liftChild b c)
  let e := commonEdgeProbe p TreeN.zero
  have hb : TreeN.PathLE (twoPow (s (k + k))) (r248Arity b) :=
    TreeN.le_trans (TreeN.le_succ b) (TreeN.le_succ (s b))
  have hx : d p x e ≤ ofQ (eps k : QStar) := base_to_fixed_edge_dyadic p b k c hb
  have hy : d p y e ≤ ofQ (eps k : QStar) :=
    base_to_fixed_edge_dyadic p (s b) k (liftChild b c) (TreeN.le_trans hb (TreeN.le_succ _))
  have ht := r87C_haarDist_triangle p (U y) (U e) (U x)
  rw [r87C_haarDist_comm p (U e) (U x)] at ht
  have hh := TreeR.add_le_add (hk y hy) (hk x hx)
  rw [← TreeR.ofQ_add, eps_succ_add] at hh
  exact actual_small_output_gap_obstructs_two_reads p b c (U x) (U y) (hunit b c)
    (TreeR.le_trans ht hh) ⟨hall b c, hall (s b) (liftChild b c)⟩
end LocalStar.Rootless.CommonModulus

#print axioms LocalStar.Rootless.CommonModulus.orthogonal_read_budget
#print axioms LocalStar.Rootless.CommonModulus.read_sum_obstruction
#print axioms LocalStar.Rootless.CommonModulus.actual_small_output_gap_obstructs_two_reads
#print axioms LocalStar.Rootless.CommonModulus.base_to_fixed_edge_dyadic
#print axioms LocalStar.Rootless.CommonModulus.consecutive_inputs_dyadic
#print axioms LocalStar.Rootless.CommonModulus.no_same_step_with_shared_modulus
#print axioms LocalStar.Rootless.CommonModulus.no_same_step_continuous_at_fixed_edge
