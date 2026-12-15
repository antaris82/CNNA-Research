import Phase3_0206.GenesisDRPResidualCoupling
-- CL-91 (claim 4b7389c0c02e46ab9b2eb3843c2354be): accepted candidate ComplementaryCounter.lean, body verbatim.

/-!
CL-91 (Paper E, EW-C2). Complementary parallel counter on the actual QStar step
`ffDRPParallelCountStep`: exactly one count off the threshold collision, the collision
itself, the finite count ledger and `q`-step return via the native count trains, and
indefinite exclusion of the collision on the half-shifted (odd-numerator) rational grid.
The one-step branches are adopted from the ChatGPT staging draft
`knowledge/reports/PAPER_E_CANDIDATES/2026-12-14/ComplementaryCounterDraft.lean`.
-/

open CSR CRing TField TOField
namespace LocalStar.Rootless

local notation "Q" => QStar
local notation "o" => TreeN.zero
local notation "one" => TreeN.one
local notation "cn" => (natCast : TreeN → Q)

/-! ### Order and ring helpers -/

private theorem ew_lt_cancel_left {x y : Q} (z : Q) (h : z + x < z + y) : x < y :=
  (TOField.lt_or_le x y).elim id
    (fun hyx => absurd h (TOField.not_lt_of_le (TOField.add_le_add_left z hyx)))

private theorem ew_complement_cancel (t : Q) :
    t + (𝟙 + -t) = 𝟙 := by
  rw [← add_assoc,add_comm t 𝟙,add_assoc,add_neg_cancel,add_zero]

private theorem ew_complement_positive (t : Q) (h : t < 𝟙) :
    𝟘 < 𝟙 + -t := by
  have hh := TOField.add_lt_add_right (-t) h
  rw [add_neg_cancel] at hh
  exact hh

private theorem ew_complement_below (t : Q) (h : 𝟘 < t) :
    𝟙 + -t < 𝟙 := by
  have hh := TOField.add_lt_add_right (𝟙 + -t) h
  rw [zero_add,ew_complement_cancel t] at hh
  exact hh

private theorem ew_eq_complement {t u : Q} (h : t + u = 𝟙) : u = 𝟙 + -t := by
  apply add_left_cancel (a := t)
  rw [h, ew_complement_cancel]

/-! ### One step (adopted from the staging draft) -/

theorem ff_ew_complementary_counts (t : Q) (h0 : 𝟘 < t) (h1 : t < 𝟙) :
    ffDRPUnitCount t = (o,t) ∧
    ffDRPUnitCount (𝟙 + (𝟙 + -t)) = (one,𝟙 + -t) ∧
    𝟘 < 𝟙 + -t ∧ 𝟙 + -t < 𝟙 ∧ t + (𝟙 + -t) = 𝟙 := by
  have hc0 := ew_complement_positive t h1
  have hc1 := ew_complement_below t h0
  have hp := TOField.add_le_add (TOField.le_of_lt (TOField.zero_lt_one (K := Q)))
    (TOField.le_of_lt hc0)
  rw [zero_add] at hp
  refine ⟨?_,?_,hc0,hc1,ew_complement_cancel t⟩
  · exact ff_drp_unit_count_calibrate t (TOField.le_of_lt h0)
      o t (TOField.le_of_lt h0) h1 (zero_add t)
  · apply ff_drp_unit_count_calibrate _ hp one _ (TOField.le_of_lt hc0) hc1
    rw [natCast_one]

private theorem ew_complement_input (r a : Q × Q)
    (hr : r.1+r.2 = 𝟙) (ha : a.1+a.2 = 𝟙) :
    r.2+a.2 = 𝟙 + (𝟙 + -(r.1+a.1)) := by
  let t := r.1+a.1
  have hsum : t+(r.2+a.2) = 𝟙+𝟙 := by
    change (r.1+a.1)+(r.2+a.2) = 𝟙+𝟙
    rw [add_add_add_comm,hr,ha]
  apply add_left_cancel (a := t)
  rw [hsum]
  have h : t+(𝟙+(𝟙+-t)) = 𝟙+𝟙 := by
    calc
      t+(𝟙+(𝟙+-t)) = 𝟙+(t+(𝟙+-t)) := by
        rw [← add_assoc,add_comm t 𝟙,add_assoc]
      _ = 𝟙+𝟙 := by rw [ew_complement_cancel t]
  exact h.symm

theorem ff_ew_parallel_left_below (r a : Q × Q)
    (hr : r.1+r.2 = 𝟙) (ha : a.1+a.2 = 𝟙)
    (h0 : 𝟘 < r.1+a.1) (h1 : r.1+a.1 < 𝟙) :
    ffDRPParallelCountStep r a =
      ((o,one),(r.1+a.1,𝟙 + -(r.1+a.1))) := by
  obtain ⟨hl,hh,_,_,_⟩ := ff_ew_complementary_counts (r.1+a.1) h0 h1
  unfold ffDRPParallelCountStep
  dsimp only
  rw [hl,ew_complement_input r a hr ha,hh]

theorem ff_ew_parallel_right_below (r a : Q × Q)
    (hr : r.1+r.2 = 𝟙) (ha : a.1+a.2 = 𝟙)
    (h0 : 𝟘 < r.2+a.2) (h1 : r.2+a.2 < 𝟙) :
    ffDRPParallelCountStep r a =
      ((one,o),(𝟙 + -(r.2+a.2),r.2+a.2)) := by
  obtain ⟨hl,hh,_,_,_⟩ := ff_ew_complementary_counts (r.2+a.2) h0 h1
  have he := ew_complement_input (r.2,r.1) (a.2,a.1)
    (by rw [add_comm]; exact hr) (by rw [add_comm]; exact ha)
  change r.1+a.1 = 𝟙+(𝟙+-(r.2+a.2)) at he
  unfold ffDRPParallelCountStep
  dsimp only
  rw [hl,he,hh]

/-- Off the threshold collision, a step from strictly interior complementary residues with
normalized nonnegative increments produces exactly one unit count and again strictly
interior complementary residues. -/
theorem ff_ew_parallel_exactly_one (r a : Q × Q)
    (hr : r.1+r.2 = 𝟙) (ha : a.1+a.2 = 𝟙)
    (hr0 : 𝟘 < r.1) (hr1 : r.1 < 𝟙) (ha0 : 𝟘 ≤ a.1) (ha1 : 𝟘 ≤ a.2)
    (hne : r.1+a.1 ≠ 𝟙) :
    ((ffDRPParallelCountStep r a).1 = (o,one) ∨ (ffDRPParallelCountStep r a).1 = (one,o)) ∧
    (ffDRPParallelCountStep r a).2.1 + (ffDRPParallelCountStep r a).2.2 = 𝟙 ∧
    𝟘 < (ffDRPParallelCountStep r a).2.1 ∧ (ffDRPParallelCountStep r a).2.1 < 𝟙 := by
  rcases TOField.lt_or_le (r.1+a.1) 𝟙 with hx | hx
  · have h0 : 𝟘 < r.1+a.1 := by
      have hh := TOField.add_le_add_left r.1 ha0
      rw [add_zero] at hh
      exact TOField.lt_of_lt_of_le hr0 hh
    rw [ff_ew_parallel_left_below r a hr ha h0 hx]
    exact ⟨Or.inl rfl, ew_complement_cancel _, h0, hx⟩
  · have hgt : 𝟙 < r.1+a.1 := TOField.lt_of_le_of_ne hx (Ne.symm hne)
    have hr2 : 𝟘 < r.2 := by
      apply ew_lt_cancel_left r.1
      rw [add_zero, hr]
      exact hr1
    have hy0 : 𝟘 < r.2+a.2 := by
      have hh := TOField.add_le_add_left r.2 ha1
      rw [add_zero] at hh
      exact TOField.lt_of_lt_of_le hr2 hh
    have hy1 : r.2+a.2 < 𝟙 := by
      rw [ew_complement_input r a hr ha]
      have hn : 𝟙 + -(r.1+a.1) < 𝟘 := by
        have hh := TOField.add_lt_add_right (-(r.1+a.1)) hgt
        rw [add_neg_cancel] at hh
        exact hh
      have hh := TOField.add_lt_add_left 𝟙 hn
      rw [add_zero] at hh
      exact hh
    rw [ff_ew_parallel_right_below r a hr ha hy0 hy1]
    refine ⟨Or.inr rfl, ?_, ew_complement_positive _ hy1, ew_complement_below _ hy0⟩
    rw [add_comm]
    exact ew_complement_cancel _

/-- The exact threshold collision: both counters fire and both residues vanish, so the
strict interior class is left. -/
theorem ff_ew_parallel_collision (r a : Q × Q)
    (hr : r.1+r.2 = 𝟙) (ha : a.1+a.2 = 𝟙) (hc : r.1+a.1 = 𝟙) :
    ffDRPParallelCountStep r a = ((one,one),(𝟘,𝟘)) := by
  have h2 : r.2+a.2 = 𝟙 := by
    rw [ew_complement_input r a hr ha, hc, add_neg_cancel, add_zero]
  have hone : ffDRPUnitCount (𝟙 : Q) = (one,𝟘) :=
    ff_drp_unit_count_calibrate 𝟙 (TOField.zero_le_one) one 𝟘 (TOField.le_refl _)
      TOField.zero_lt_one (by rw [natCast_one, add_zero])
  unfold ffDRPParallelCountStep
  dsimp only
  rw [hc, h2, hone]

/-! ### Runs over finitely many steps and the count ledger -/

/-- `N` copies of one increment, indexed by the native path count. -/
def ffEWConstInputs (x : Q) : TreeN → List Q
  | [] => []
  | _ :: n => x :: ffEWConstInputs x n

/-- Iterate the actual parallel count step `N` times with constant increments `a`,
accumulating both counters. -/
def ffEWParallelRun (a : Q × Q) : TreeN → Q × Q → (TreeN × TreeN) × (Q × Q)
  | [], r => ((o,o),r)
  | _ :: n, r =>
      let b := ffDRPParallelCountStep r a
      let v := ffEWParallelRun a n b.2
      ((b.1.1+v.1.1,b.1.2+v.1.2),v.2)

theorem ff_ew_const_inputs_sum (x : Q) (N : TreeN) :
    ffDRPCountInputSum (ffEWConstInputs x N) = cn N * x := by
  induction N with
  | nil => exact (zero_mul x).symm
  | cons c n ih =>
      change x + ffDRPCountInputSum (ffEWConstInputs x n) = (𝟙 + cn n) * x
      rw [ih, right_distrib, one_mul]

theorem ff_ew_const_inputs_nonneg (x : Q) (hx : 𝟘 ≤ x) (N : TreeN) :
    ∀ y ∈ ffEWConstInputs x N, 𝟘 ≤ y := by
  induction N with
  | nil => intro y hy; cases hy
  | cons c n ih =>
      intro y hy
      cases hy with
      | head => exact hx
      | tail _ h => exact ih y h

/-- The left counter of the parallel run is the native count train of the left increments. -/
theorem ff_ew_run_left_train (a : Q × Q) (N : TreeN) (r : Q × Q) :
    (ffEWParallelRun a N r).1.1 = (ffDRPCountTrain r.1 (ffEWConstInputs a.1 N)).1 ∧
    (ffEWParallelRun a N r).2.1 = (ffDRPCountTrain r.1 (ffEWConstInputs a.1 N)).2 := by
  induction N generalizing r with
  | nil => exact ⟨rfl, rfl⟩
  | cons c n ih =>
      obtain ⟨h1, h2⟩ := ih (ffDRPParallelCountStep r a).2
      constructor
      · show (ffDRPParallelCountStep r a).1.1 +
            (ffEWParallelRun a n (ffDRPParallelCountStep r a).2).1.1 = _
        rw [h1]; rfl
      · show (ffEWParallelRun a n (ffDRPParallelCountStep r a).2).2.1 = _
        rw [h2]; rfl

/-- The right counter of the parallel run is the native count train of the right increments. -/
theorem ff_ew_run_right_train (a : Q × Q) (N : TreeN) (r : Q × Q) :
    (ffEWParallelRun a N r).1.2 = (ffDRPCountTrain r.2 (ffEWConstInputs a.2 N)).1 ∧
    (ffEWParallelRun a N r).2.2 = (ffDRPCountTrain r.2 (ffEWConstInputs a.2 N)).2 := by
  induction N generalizing r with
  | nil => exact ⟨rfl, rfl⟩
  | cons c n ih =>
      obtain ⟨h1, h2⟩ := ih (ffDRPParallelCountStep r a).2
      constructor
      · show (ffDRPParallelCountStep r a).1.2 +
            (ffEWParallelRun a n (ffDRPParallelCountStep r a).2).1.2 = _
        rw [h1]; rfl
      · show (ffEWParallelRun a n (ffDRPParallelCountStep r a).2).2.2 = _
        rw [h2]; rfl

/-- Finite count ledger for one counter: `C(N) + r_N = r_0 + N x`, and the deterministic
discrepancy bound `|C(N) - N x| < 1`. -/
theorem ff_ew_train_ledger (x r : Q) (N : TreeN) (hx : 𝟘 ≤ x) (hr0 : 𝟘 ≤ r) (hr1 : r < 𝟙) :
    let t := ffDRPCountTrain r (ffEWConstInputs x N)
    cn t.1 + t.2 = r + cn N * x ∧ 𝟘 ≤ t.2 ∧ t.2 < 𝟙 ∧
      cn t.1 < cn N * x + 𝟙 ∧ cn N * x < cn t.1 + 𝟙 := by
  dsimp only
  obtain ⟨hb, hs0, hs1⟩ := ff_drp_count_train_balance (ffEWConstInputs x N) r hr0 hr1
    (ff_ew_const_inputs_nonneg x hx N)
  rw [ff_ew_const_inputs_sum] at hb
  refine ⟨hb, hs0, hs1, ?_, ?_⟩
  · have h1 := TOField.add_le_add_left (cn (ffDRPCountTrain r (ffEWConstInputs x N)).1) hs0
    rw [add_zero, hb] at h1
    have h2 := TOField.add_lt_add_right (cn N * x) hr1
    rw [add_comm 𝟙] at h2
    exact TOField.lt_of_le_of_lt h1 h2
  · have h1 := TOField.add_le_add_right (cn N * x) hr0
    rw [zero_add, ← hb] at h1
    exact TOField.lt_of_le_of_lt h1
      (TOField.add_lt_add_left (cn (ffDRPCountTrain r (ffEWConstInputs x N)).1) hs1)

/-- Return after `q` steps: if `q x` is the native count `m`, the counter has fired exactly
`m` times and its residue is back at the seed. -/
theorem ff_ew_train_period (x r : Q) (q m : TreeN) (hx : 𝟘 ≤ x) (hr0 : 𝟘 ≤ r) (hr1 : r < 𝟙)
    (hqm : cn q * x = cn m) :
    ffDRPCountTrain r (ffEWConstInputs x q) = (m, r) := by
  obtain ⟨hb, hs0, hs1, _, _⟩ := ff_ew_train_ledger x r q hx hr0 hr1
  rw [hqm, add_comm r] at hb
  obtain ⟨hn, hu⟩ := ff_drp_residue_rep_unique _ _ _ _ hs0 hs1 hr0 hr1 hb
  exact Prod.ext hn hu

/-- Ledger of both counters of the actual parallel run. -/
theorem ff_ew_run_ledger (a r : Q × Q) (N : TreeN) (ha0 : 𝟘 ≤ a.1) (ha1 : 𝟘 ≤ a.2)
    (hr0 : 𝟘 ≤ r.1) (hr1 : r.1 < 𝟙) (hs0 : 𝟘 ≤ r.2) (hs1 : r.2 < 𝟙) :
    cn (ffEWParallelRun a N r).1.1 + (ffEWParallelRun a N r).2.1 = r.1 + cn N * a.1 ∧
    cn (ffEWParallelRun a N r).1.2 + (ffEWParallelRun a N r).2.2 = r.2 + cn N * a.2 ∧
    cn (ffEWParallelRun a N r).1.1 < cn N * a.1 + 𝟙 ∧
    cn N * a.1 < cn (ffEWParallelRun a N r).1.1 + 𝟙 ∧
    cn (ffEWParallelRun a N r).1.2 < cn N * a.2 + 𝟙 ∧
    cn N * a.2 < cn (ffEWParallelRun a N r).1.2 + 𝟙 := by
  obtain ⟨l1, l2⟩ := ff_ew_run_left_train a N r
  obtain ⟨r1, r2⟩ := ff_ew_run_right_train a N r
  obtain ⟨hl, _, _, hl1, hl2⟩ := ff_ew_train_ledger a.1 r.1 N ha0 hr0 hr1
  obtain ⟨hr, _, _, hr1', hr2⟩ := ff_ew_train_ledger a.2 r.2 N ha1 hs0 hs1
  rw [l1, l2, r1, r2]
  exact ⟨hl, hr, hl1, hl2, hr1', hr2⟩

/-- `q`-step return of the actual parallel run with rational increments `q a = (m, m')`. -/
theorem ff_ew_run_period (a r : Q × Q) (q m m' : TreeN) (ha0 : 𝟘 ≤ a.1) (ha1 : 𝟘 ≤ a.2)
    (hr0 : 𝟘 ≤ r.1) (hr1 : r.1 < 𝟙) (hs0 : 𝟘 ≤ r.2) (hs1 : r.2 < 𝟙)
    (hm : cn q * a.1 = cn m) (hm' : cn q * a.2 = cn m') :
    ffEWParallelRun a q r = ((m, m'), r) := by
  obtain ⟨l1, l2⟩ := ff_ew_run_left_train a q r
  obtain ⟨r1, r2⟩ := ff_ew_run_right_train a q r
  have pl := ff_ew_train_period a.1 r.1 q m ha0 hr0 hr1 hm
  have pr := ff_ew_train_period a.2 r.2 q m' ha1 hs0 hs1 hm'
  rw [pl] at l1 l2
  rw [pr] at r1 r2
  exact Prod.ext (Prod.ext l1 r1) (Prod.ext l2 r2)

/-! ### Half-shifted rational grid: indefinite exclusion of the collision -/

private theorem ew_mul_lt_right {a b e : Q} (he : 𝟘 < e) (h : a < b) : a * e < b * e := by
  rcases TOField.lt_or_le (a * e) (b * e) with hl | hl
  · exact hl
  · have hi := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt (TOField.inv_pos he)) hl
    have hc : e * TField.inv e = 𝟙 := TField.mul_inv_cancel e (TOField.ne_of_lt he).symm
    rw [mul_assoc, mul_assoc, hc, mul_one, mul_one] at hi
    exact absurd h (TOField.not_lt_of_le hi)

private theorem ew_mul_right_cancel {a b e : Q} (he : 𝟘 < e) (h : a * e = b * e) : a = b := by
  rcases TOField.lt_or_le a b with hab | hba
  · exact absurd h (TOField.ne_of_lt (ew_mul_lt_right he hab))
  · rcases TOField.lt_or_le b a with hba' | hab'
    · exact absurd h.symm (TOField.ne_of_lt (ew_mul_lt_right he hba'))
    · exact TOField.le_antisymm hab' hba

private theorem ew_cast_succ (k : TreeN) : cn (TreeN.succ k) = cn k + 𝟙 := by
  rw [add_comm]; rfl

/-- No native count lies strictly between `k` and `k + 1`. -/
theorem ff_ew_no_count_between (k q : TreeN) (h : Q) (h0 : 𝟘 < h) (h1 : h < 𝟙) :
    cn k + h ≠ cn q := by
  intro he
  rcases TreeN.le_or_lt q k with hqk | hkq
  · have hle := TOField.natCast_le (K := Q) hqk
    have hlt := TOField.add_lt_add_left (cn k) h0
    rw [add_zero, he] at hlt
    exact TOField.not_lt_of_le hle hlt
  · have hle := TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt hkq)
    rw [ew_cast_succ] at hle
    have hlt := TOField.add_lt_add_left (cn k) h1
    rw [he] at hlt
    exact TOField.not_lt_of_le hle hlt

private theorem ew_le_of_lt_succ_cast {q k : TreeN} (h : cn q < cn k + 𝟙) : TreeN.PathLE q k := by
  rcases TreeN.le_or_lt q k with hqk | hkq
  · exact hqk
  · have hle := TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt hkq)
    rw [ew_cast_succ] at hle
    exact absurd h (TOField.not_lt_of_le hle)

/-- Points `(j + h) e` of the half-shifted grid of mesh `e`. -/
def ffEWGrid (h e x : Q) : Prop := ∃ j : TreeN, x = (cn j + h) * e

/-- With `h = 1/2` and `e = 1/q` the grid point `(j + h) e` is `(2j+1)/(2q)`. -/
theorem ff_ew_grid_odd_numerator (q j : TreeN) (h e : Q) (hh : h + h = 𝟙)
    (he : cn q * e = 𝟙) :
    ((cn j + h) * e) * (cn q + cn q) = cn (j + j) + 𝟙 := by
  rw [mul_assoc, left_distrib, mul_comm e, he, left_distrib, mul_one,
    add_add_add_comm, hh, natCast_add]

/-- One step on the grid: with increments `(m e, 1 - m e)`, `m ≤ q`, `q e = 1`, a grid
residue in `(0,1)` never meets the collision; exactly one counter fires, the residues stay
strictly interior and complementary, and the new residue is again a grid point. -/
theorem ff_ew_grid_step (q m : TreeN) (h e : Q) (he : cn q * e = 𝟙) (he0 : 𝟘 < e)
    (hh0 : 𝟘 < h) (hh1 : h < 𝟙) (hmq : TreeN.PathLE m q) (r : Q × Q)
    (hr : r.1 + r.2 = 𝟙) (hg : ffEWGrid h e r.1) (hr0 : 𝟘 < r.1) (hr1 : r.1 < 𝟙) :
    let b := ffDRPParallelCountStep r (cn m * e, 𝟙 + -(cn m * e))
    (b.1 = (o,one) ∨ b.1 = (one,o)) ∧ b.2.1 + b.2.2 = 𝟙 ∧ 𝟘 < b.2.1 ∧ b.2.1 < 𝟙 ∧
      ffEWGrid h e b.2.1 := by
  dsimp only
  obtain ⟨j, hj⟩ := hg
  have ha0 : 𝟘 ≤ cn m * e := TOField.mul_nonneg (TOField.natCast_nonneg m) (TOField.le_of_lt he0)
  have ha1le : cn m * e ≤ 𝟙 := by
    rw [← he]
    exact TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt he0) (TOField.natCast_le hmq)
  have ha1 : 𝟘 ≤ 𝟙 + -(cn m * e) := by
    have hh := TOField.add_le_add_right (-(cn m * e)) ha1le
    rw [add_neg_cancel] at hh
    exact hh
  have hx : r.1 + cn m * e = (cn (j + m) + h) * e := by
    rw [hj, ← right_distrib, add_right_comm, natCast_add]
  have hne : r.1 + cn m * e ≠ 𝟙 := by
    intro h1
    rw [hx, ← he] at h1
    exact ff_ew_no_count_between (j + m) q h hh0 hh1 (ew_mul_right_cancel he0 h1)
  obtain ⟨hc, hs, hb0, hb1⟩ := ff_ew_parallel_exactly_one r (cn m * e, 𝟙 + -(cn m * e)) hr
    (ew_complement_cancel _) hr0 hr1 ha0 ha1 hne
  refine ⟨hc, hs, hb0, hb1, ?_⟩
  change ffEWGrid h e (ffDRPUnitCount (r.1 + cn m * e)).2
  rcases TOField.lt_or_le (r.1 + cn m * e) 𝟙 with hlt | hge
  · have hpos : 𝟘 < r.1 + cn m * e := by
      have hh := TOField.add_le_add_left r.1 ha0
      rw [add_zero] at hh
      exact TOField.lt_of_lt_of_le hr0 hh
    rw [(ff_ew_complementary_counts _ hpos hlt).1]
    exact ⟨j + m, hx⟩
  · have hgt : 𝟙 < r.1 + cn m * e := TOField.lt_of_le_of_ne hge (Ne.symm hne)
    have hq : cn q < cn (j + m) + 𝟙 := by
      have hqh : cn q < cn (j + m) + h := by
        rcases TOField.lt_or_le (cn q) (cn (j + m) + h) with hl | hl
        · exact hl
        · have hm := TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt he0) hl
          rw [← hx, he] at hm
          exact absurd hgt (TOField.not_lt_of_le hm)
      exact TOField.lt_trans hqh (TOField.add_lt_add_left _ hh1)
    obtain ⟨j', hj'⟩ := TreeN.exists_of_le (ew_le_of_lt_succ_cast hq)
    have hsplit : cn TreeN.one + (cn j' + h) * e = r.1 + cn m * e := by
      rw [hx, hj', natCast_add, add_assoc, right_distrib (cn q) (cn j' + h) e, he, natCast_one]
    have hy0 : 𝟘 ≤ (cn j' + h) * e :=
      TOField.mul_nonneg (TOField.le_of_lt (TOField.lt_of_le_of_lt (TOField.natCast_nonneg j')
        (by have hh := TOField.add_lt_add_left (cn j') hh0; rw [add_zero] at hh; exact hh)))
        (TOField.le_of_lt he0)
    have hy1 : (cn j' + h) * e < 𝟙 := by
      have h2 : r.1 + cn m * e < 𝟙 + 𝟙 := TOField.add_lt_add_of_lt_of_le hr1 ha1le
      rw [← hsplit, natCast_one] at h2
      exact ew_lt_cancel_left 𝟙 h2
    rw [ff_drp_unit_count_calibrate _ (TOField.le_trans (TOField.le_of_lt TOField.zero_lt_one)
      (TOField.le_of_lt hgt)) TreeN.one _ hy0 hy1 hsplit]
    exact ⟨j', rfl⟩

private theorem ew_count_sum_left (x y n : TreeN) (h : x + y = n) :
    (o + x) + (one + y) = UnitChild.only :: n := by
  rw [← h]
  exact TreeN.add_succ x y

private theorem ew_count_sum_right (x y n : TreeN) (h : x + y = n) :
    (one + x) + (o + y) = UnitChild.only :: n := by
  rw [← h]
  rfl

/-- Indefinite invariance along the actual parallel run: from a grid seed in `(0,1)` with
complementary residues, every step fires exactly one counter, so after `N` steps the two
counts add up to `N`; the residues stay strictly interior, complementary and on the grid. -/
theorem ff_ew_grid_run (q m : TreeN) (h e : Q) (he : cn q * e = 𝟙) (he0 : 𝟘 < e)
    (hh0 : 𝟘 < h) (hh1 : h < 𝟙) (hmq : TreeN.PathLE m q) (N : TreeN) :
    ∀ r : Q × Q, r.1 + r.2 = 𝟙 → ffEWGrid h e r.1 → 𝟘 < r.1 → r.1 < 𝟙 →
      let t := ffEWParallelRun (cn m * e, 𝟙 + -(cn m * e)) N r
      t.1.1 + t.1.2 = N ∧ t.2.1 + t.2.2 = 𝟙 ∧ 𝟘 < t.2.1 ∧ t.2.1 < 𝟙 ∧ ffEWGrid h e t.2.1 := by
  induction N with
  | nil => intro r hr hg h0 h1; exact ⟨rfl, hr, h0, h1, hg⟩
  | cons c n ih =>
      intro r hr hg h0 h1
      obtain ⟨hc, hs, hb0, hb1, hbg⟩ := ff_ew_grid_step q m h e he he0 hh0 hh1 hmq r hr hg h0 h1
      obtain ⟨hn, ht⟩ := ih _ hs hbg hb0 hb1
      cases c
      refine ⟨?_, ht⟩
      show (ffDRPParallelCountStep r (cn m * e, 𝟙 + -(cn m * e))).1.1 + _ +
          ((ffDRPParallelCountStep r (cn m * e, 𝟙 + -(cn m * e))).1.2 + _) = _
      rcases hc with hc | hc <;> rw [hc]
      · exact ew_count_sum_left _ _ _ hn
      · exact ew_count_sum_right _ _ _ hn

/-- The seed class: for `j < q` the grid point `(j + h) e` lies strictly inside `(0,1)`. -/
theorem ff_ew_grid_seed_interior (q j : TreeN) (h e : Q) (he : cn q * e = 𝟙) (he0 : 𝟘 < e)
    (hh0 : 𝟘 < h) (hh1 : h < 𝟙) (hj : TreeN.PathLT j q) :
    𝟘 < (cn j + h) * e ∧ (cn j + h) * e < 𝟙 := by
  have hpos : 𝟘 < cn j + h := by
    have hh := TOField.add_lt_add_left (cn j) hh0
    rw [add_zero] at hh
    exact TOField.lt_of_le_of_lt (TOField.natCast_nonneg j) hh
  refine ⟨TOField.mul_pos hpos he0, ?_⟩
  rw [← he]
  apply ew_mul_lt_right he0
  have hle := TOField.natCast_le (K := Q) (TreeN.succ_le_of_lt hj)
  rw [ew_cast_succ] at hle
  exact TOField.lt_of_lt_of_le (TOField.add_lt_add_left (cn j) hh1) hle

private theorem ew_le_add (m m' : TreeN) : TreeN.PathLE m (m + m') := by
  induction m with
  | nil => exact TreeN.PathLE.zero_le _
  | cons c n ih => exact TreeN.PathLE.succ_le c c ih

/-- Instance of the `q`-step return for the grid increments: with `q = m + m'` the run
returns to its seed after `q` steps with counts `(m, m')`. -/
theorem ff_ew_grid_run_period (q m m' : TreeN) (e : Q) (he : cn q * e = 𝟙) (he0 : 𝟘 < e)
    (hq : q = m + m') (r : Q × Q) (hr0 : 𝟘 ≤ r.1) (hr1 : r.1 < 𝟙) (hs0 : 𝟘 ≤ r.2)
    (hs1 : r.2 < 𝟙) :
    ffEWParallelRun (cn m * e, 𝟙 + -(cn m * e)) q r = ((m, m'), r) := by
  have hmq : TreeN.PathLE m q := by
    rw [hq]
    exact ew_le_add m m'
  have ha0 : 𝟘 ≤ cn m * e := TOField.mul_nonneg (TOField.natCast_nonneg m) (TOField.le_of_lt he0)
  have ha1le : cn m * e ≤ 𝟙 := by
    rw [← he]
    exact TOField.mul_le_mul_of_nonneg_right (TOField.le_of_lt he0) (TOField.natCast_le hmq)
  have ha1 : 𝟘 ≤ 𝟙 + -(cn m * e) := by
    have hh := TOField.add_le_add_right (-(cn m * e)) ha1le
    rw [add_neg_cancel] at hh
    exact hh
  have hm : cn q * (cn m * e) = cn m := by
    rw [mul_left_comm, he, mul_one]
  have hm' : cn q * (𝟙 + -(cn m * e)) = cn m' := by
    rw [left_distrib, mul_one, mul_neg, hm, hq, natCast_add, add_right_comm, add_neg_cancel,
      zero_add]
  exact ff_ew_run_period _ r q m m' ha0 ha1 hr0 hr1 hs0 hs1 hm hm'

/-! ### The concrete odd-numerator instance -/

/-- The mesh `e = 1/q` exists natively for `q > 0`. -/
theorem ff_ew_inverse_mesh (q : TreeN) (hq : TreeN.PathLT o q) :
    cn q * TField.inv (cn q) = 𝟙 ∧ 𝟘 < TField.inv (cn q) :=
  ⟨TField.mul_inv_cancel _ (TField.natCast_ne_zero_of_pos hq),
    TOField.inv_pos (TOField.natCast_pos hq)⟩

/-- The native half used by the existing residue seeds. -/
theorem ff_ew_half_facts :
    ffDRPResidueHalf + ffDRPResidueHalf = (𝟙 : Q) ∧ (𝟘 : Q) < ffDRPResidueHalf ∧
      ffDRPResidueHalf < (𝟙 : Q) := by
  have hp : (𝟘 : Q) < ffDRPResidueHalf := eps_pos _
  have hs : ffDRPResidueHalf + ffDRPResidueHalf = (𝟙 : Q) := by
    unfold ffDRPResidueHalf
    exact eps_succ_add TreeN.zero
  refine ⟨hs, hp, ?_⟩
  rw [← hs]
  exact TOField.lt_add_of_pos_right hp

/-- Odd-numerator instance of EW-C2: for `0 < q`, `m ≤ q`, `j < q`, the seed
`r = (2j+1)/(2q)` (i.e. `(j + 1/2)/q`) with complementary right residue and increments
`(m/q, 1 - m/q)` fires exactly one counter at every one of `N` steps (the counts add up to
`N`), and the residues stay strictly interior, complementary and on the odd grid. -/
theorem ff_ew_odd_grid_run (q m j N : TreeN) (hq : TreeN.PathLT o q)
    (hmq : TreeN.PathLE m q) (hj : TreeN.PathLT j q) :
    let e := TField.inv (cn q)
    let r := ((cn j + ffDRPResidueHalf) * e, 𝟙 + -((cn j + ffDRPResidueHalf) * e))
    let t := ffEWParallelRun (cn m * e, 𝟙 + -(cn m * e)) N r
    t.1.1 + t.1.2 = N ∧ t.2.1 + t.2.2 = 𝟙 ∧ 𝟘 < t.2.1 ∧ t.2.1 < 𝟙 ∧
      ffEWGrid ffDRPResidueHalf e t.2.1 := by
  dsimp only
  obtain ⟨he, he0⟩ := ff_ew_inverse_mesh q hq
  obtain ⟨_, hh0, hh1⟩ := ff_ew_half_facts
  obtain ⟨hr0, hr1⟩ := ff_ew_grid_seed_interior q j _ _ he he0 hh0 hh1 hj
  exact ff_ew_grid_run q m _ _ he he0 hh0 hh1 hmq N _ (ew_complement_cancel _) ⟨j, rfl⟩ hr0 hr1

end LocalStar.Rootless
