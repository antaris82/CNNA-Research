import Rootless_Global.G559HaarCommutatorSkew


namespace LocalStar.Rootless.IntrinsicLaneRead

open CSR CRing TField TreeR
open Energy



variable (o : OmegaNode TreeN.zero)

local notation "H" => OmegaHaarNamedEnergyCompletion o
local notation "R" => TreeR QStar
local notation "ip" => omegaHaarCompletion_pair o
local notation "ad" => omegaHaarCompletion_add o
local notation "df" => omegaHaarCompletion_difference o
local notation "sc" => omegaHaarCompletion_scale o
local notation "zr" => omegaHaarCompletion_zero o

def delta (j k : TreeN) : R := if j = k then 𝟙 else 𝟘

structure Bank where
  r : TreeN → H
  s : TreeN → H
  rr : ∀ j k, ip (r j) (r k) = delta j k
  ss : ∀ j k, ip (s j) (s k) = delta j k
  rs : ∀ j k, ip (r j) (s k) = 𝟘

variable {o}

def plus (B : Bank o) (j : TreeN) : H := ad (B.r j) (B.s j)
def minus (B : Bank o) (j : TreeN) : H := df (B.r j) (B.s j)

theorem sr (B : Bank o) (j k : TreeN) : ip (B.s j) (B.r k) = 𝟘 := by
  rw [omegaHaarCompletion_pair_comm, B.rs]

theorem plus_pair (B : Bank o) (j k : TreeN) :
    ip (plus B j) (plus B k) = delta j k + delta j k := by
  simp only [plus, omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
    B.rr, B.ss, B.rs, sr, add_zero, zero_add]

theorem minus_pair (B : Bank o) (j k : TreeN) :
    ip (minus B j) (minus B k) = delta j k + delta j k := by
  simp only [minus, omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
    B.rr, B.ss, B.rs, sr, neg_zero, add_zero, zero_add, neg_neg]

theorem cross_pair (B : Bank o) (j k : TreeN) : ip (plus B j) (minus B k) = 𝟘 := by
  simp only [plus, minus, omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_difference_right,
    B.rr, B.ss, B.rs, sr, add_zero, zero_add, add_neg_cancel]

theorem back_pair (B : Bank o) (j k : TreeN) : ip (minus B j) (plus B k) = 𝟘 := by
  rw [omegaHaarCompletion_pair_comm, cross_pair]

theorem delta_shift (K j k : TreeN) : delta (j+K) (k+K) = delta j k := by
  unfold delta
  by_cases h : j = k
  · rw [ite_eq_left h, ite_eq_left (congrArg (fun n => n+K) h)]
  · rw [ite_eq_right h, ite_eq_right (fun e => h (TreeN.add_right_cancel e))]

def mixed (B : Bank o) (η : R) (K : TreeN) (label : Bool) (j : TreeN) : H :=
  if label then sc η (df (plus B j) (minus B (j+K)))
  else sc η (ad (plus B j) (minus B (j+K)))

theorem half_cancel (η t : R) (hη : η * (𝟙+𝟙) = 𝟙) :
    η * (η * ((t+t)+(t+t))) = t := by
  have hd (x : R) : η * (x+x) = x := by
    have hx : (𝟙+𝟙)*x=x+x := by rw [CSR.right_distrib, CSR.one_mul]
    rw [← hx, ← CSR.mul_assoc, hη, CSR.one_mul]
  rw [hd, hd]

theorem mixed_same (B : Bank o) (η : R) (hη : η*(𝟙+𝟙)=𝟙)
    (K j k : TreeN) (label : Bool) :
    ip (mixed B η K label j) (mixed B η K label k) = delta j k := by
  cases label
  · simp only [mixed, Bool.false_eq_true, ite_false, omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_add_left,
      omegaHaarCompletion_pair_add_right, plus_pair, minus_pair, cross_pair, back_pair,
      delta_shift, add_zero, zero_add]
    rw [← CSR.left_distrib]
    exact half_cancel η _ hη
  · simp only [mixed, ite_true, omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
      plus_pair, minus_pair, cross_pair, back_pair, delta_shift, neg_zero, add_zero, zero_add]
    rw [CRing.mul_neg, neg_neg, ← CSR.left_distrib]
    exact half_cancel η _ hη

theorem mixed_cross (B : Bank o) (η : R) (K j k : TreeN) :
    ip (mixed B η K false j) (mixed B η K true k) = 𝟘 := by
  simp only [mixed, Bool.false_eq_true, ite_false, ite_true, omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_difference_right, plus_pair, minus_pair, cross_pair, back_pair,
    delta_shift, add_zero, zero_add, add_neg_cancel, mul_zero]

structure Step (B : Bank o) where
  f : H → H
  add : ∀ a b, f (ad a b) = ad (f a) (f b)
  dif : ∀ a b, f (df a b) = df (f a) (f b)
  scale : ∀ η a, f (sc η a) = sc η (f a)
  r_next : ∀ j, f (B.r j) = B.r ((TreeN.succ j))
  s_next : ∀ j, f (B.s j) = B.s ((TreeN.succ j))

theorem mixed_shift (B : Bank o) (L : Step B) (η : R) (K j : TreeN) (label : Bool) :
    L.f (mixed B η K label j) = mixed B η K label ((TreeN.succ j)) := by
  have hj : TreeN.succ (j+K) = TreeN.succ j + K := rfl
  cases label <;> simp only [mixed, Bool.false_eq_true, ite_false, ite_true, L.scale,
    L.add, L.dif, plus, minus, L.r_next, L.s_next, hj]

def line (v x : H) : H := sc (ip v x) v

theorem line_read (v x : H) : ip x (line v x) = ip v x * ip v x := by
  rw [line, omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_comm o x v]

theorem line_idempotent (v : H) (hv : ip v v = 𝟙) (x : H) :
    line v (line v x) = line v x := by
  unfold line
  rw [omegaHaarCompletion_pair_scale_right, hv, CSR.mul_one]

theorem line_disjoint (v w : H) (hvw : ip v w = 𝟘) (x : H) :
    line v (line w x) = zr := by
  unfold line
  rw [omegaHaarCompletion_pair_scale_right, hvw, mul_zero, omegaHaarCompletion_scale_zero]

def finiteLine (F : TreeN → H) (x : H) : TreeN → H
  | [] => zr
  | _::n => ad (finiteLine F x n) (line (F n) x)

def squareSum (F : TreeN → H) (x : H) : TreeN → R
  | [] => 𝟘
  | _::n => squareSum F x n + ip (F n) x * ip (F n) x

theorem finiteLine_read (F : TreeN → H) (x : H) (n : TreeN) :
    ip x (finiteLine F x n) = squareSum F x n := by
  induction n with
  | nil => exact omegaHaarCompletion_pair_zero_right o x
  | cons u n ih =>
    cases u
    rw [finiteLine, omegaHaarCompletion_pair_add_right, ih, line_read, squareSum]

def effect (B : Bank o) (η : R) (K : TreeN) (label : Bool) (n : TreeN) (x : H) : H :=
  finiteLine (mixed B η K label) x n

theorem effect_read (B : Bank o) (η : R) (K : TreeN) (label : Bool) (n : TreeN) (x : H) :
    ip x (effect B η K label n x) = squareSum (mixed B η K label) x n :=
  finiteLine_read _ x n

theorem line_symmetric (v x y : H) : ip (line v x) y = ip x (line v y) := by
  rw [line, line, omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_comm o x v, mul_comm]

theorem finiteLine_symmetric (F : TreeN → H) (x y : H) (n : TreeN) :
    ip (finiteLine F x n) y = ip x (finiteLine F y n) := by
  induction n with
  | nil =>
    rw [finiteLine, finiteLine, omegaHaarCompletion_pair_zero_left, omegaHaarCompletion_pair_zero_right]
  | cons u n ih =>
    cases u
    rw [finiteLine, finiteLine, omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
      ih, line_symmetric]

theorem finiteLine_coeff (F : TreeN → H) (hF : ∀ j k, ip (F j) (F k) = delta j k)
    (x : H) (j n : TreeN) :
    ip (F j) (finiteLine F x n) = if TreeN.PathLT j n then ip (F j) x else 𝟘 := by
  induction n with
  | nil =>
    rw [finiteLine, omegaHaarCompletion_pair_zero_right, ite_eq_right ((show ¬ TreeN.PathLT j ([] : TreeN) from TreeN.not_lt_zero j))]
  | cons u n ih =>
    cases u
    rw [finiteLine, omegaHaarCompletion_pair_add_right, line, omegaHaarCompletion_pair_scale_right,
      hF, ih]
    by_cases hjn : j=n
    · subst j
      rw [delta, ite_eq_left rfl, CSR.mul_one, ite_eq_right (TreeN.lt_irrefl _), CSR.zero_add,
        ite_eq_left (show TreeN.PathLT n (UnitChild.only :: n) from TreeN.lt_succ_self n)]
    · rw [delta, ite_eq_right hjn, CSR.mul_zero, CSR.add_zero]
      by_cases hj : TreeN.PathLT j n
      · rw [ite_eq_left hj, ite_eq_left (show TreeN.PathLT j (UnitChild.only :: n) from TreeN.lt_trans hj (TreeN.lt_succ_self n))]
      · rw [ite_eq_right hj, ite_eq_right (show ¬ TreeN.PathLT j (UnitChild.only :: n) from fun hsu => (TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ hsu)).elim hjn hj)]

theorem finiteLine_congr (F : TreeN → H) (x y : H) (n : TreeN)
    (h : ∀ j, TreeN.PathLT j n → ip (F j) x = ip (F j) y) :
    finiteLine F x n = finiteLine F y n := by
  induction n with
  | nil => rfl
  | cons u n ih =>
    cases u
    rw [finiteLine, finiteLine, ih (fun j hj => h j (TreeN.lt_trans hj (TreeN.lt_succ_self n))), line, line,
      h n (TreeN.lt_succ_self n)]

theorem effect_idempotent (B : Bank o) (η : R) (hη : η*(𝟙+𝟙)=𝟙)
    (K : TreeN) (label : Bool) (n : TreeN) (x : H) :
    effect B η K label n (effect B η K label n x) = effect B η K label n x := by
  unfold effect
  apply finiteLine_congr
  intro j hj
  rw [finiteLine_coeff _ (fun j k => mixed_same B η hη K j k label), ite_eq_left hj]

theorem effect_symmetric (B : Bank o) (η : R) (K : TreeN)
    (label : Bool) (n : TreeN) (x y : H) :
    ip (effect B η K label n x) y = ip x (effect B η K label n y) :=
  finiteLine_symmetric _ x y n

def exactHalf : R := TreeR.ofQ (inv (𝟙+𝟙 : QStar))

theorem exactHalf_ok : exactHalf * (𝟙+𝟙) = 𝟙 := by
  have hp := TOField.add_lt_add_left (𝟙 : QStar) (TOField.zero_lt_one (K := QStar))
  rw [CSR.add_zero] at hp
  have hn : (𝟙+𝟙 : QStar) ≠ 𝟘 :=
    (TOField.ne_of_lt (TOField.lt_trans TOField.zero_lt_one hp)).symm
  have h2 : (𝟙+𝟙 : R) = TreeR.ofQ (𝟙+𝟙 : QStar) := by
    rw [TreeR.ofQ_add, TreeR.ofQ_one]
  rw [exactHalf, h2, ← TreeR.ofQ_mul, CSR.mul_comm, TField.mul_inv_cancel' hn, TreeR.ofQ_one]

theorem mixed_coefficient (B : Bank o) (η : R) (K j : TreeN) (label : Bool) (x : H) :
    ip (mixed B η K label j) x =
      η * ((ip (B.r j) x + ip (B.s j) x) +
        (if label then -(ip (B.r (j+K)) x + -ip (B.s (j+K)) x)
         else ip (B.r (j+K)) x + -ip (B.s (j+K)) x)) := by
  cases label <;> simp only [mixed, plus, minus, Bool.false_eq_true, ite_false, ite_true,
    omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_difference_left]

theorem exact_effect_bounds (B : Bank o) (K : TreeN) (label : Bool) (n : TreeN) (x : H) :
    let E := effect B exactHalf K label n
    𝟘 ≤ ip x (E x) ∧ ip x (E x) ≤ ip x x := by
  dsimp only
  let E := effect B exactHalf K label n
  have h : ip (E x) (E x) = ip x (E x) := by
    rw [show ip (E x) (E x) = ip x (E (E x)) from effect_symmetric B exactHalf K label n x (E x)]
    rw [show E (E x) = E x from effect_idempotent B exactHalf exactHalf_ok K label n x]
  have hpos : 𝟘 ≤ ip (E x) (E x) := by
    rw [omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_energy_nonneg o _
  have hc : ip (df x (E x)) (df x (E x)) = ip x x + -ip x (E x) := by
    rw [omegaHaarCompletion_pair_difference_left, omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_comm o (E x) x,
      h, add_neg_cancel, neg_zero, CSR.add_zero]
  have hcpos : 𝟘 ≤ ip (df x (E x)) (df x (E x)) := by
    rw [omegaHaarCompletion_pair_self]
    exact omegaHaarCompletion_energy_nonneg o _
  rw [hc] at hcpos
  have hh := TreeR.add_le_add_right (ip x (E x)) hcpos
  rw [CSR.zero_add, CSR.add_assoc, CRing.neg_add_cancel, CSR.add_zero] at hh
  exact ⟨h ▸ hpos, hh⟩

end LocalStar.Rootless.IntrinsicLaneRead

#print axioms LocalStar.Rootless.IntrinsicLaneRead.mixed_same
#print axioms LocalStar.Rootless.IntrinsicLaneRead.mixed_cross
#print axioms LocalStar.Rootless.IntrinsicLaneRead.mixed_shift
#print axioms LocalStar.Rootless.IntrinsicLaneRead.line_idempotent
#print axioms LocalStar.Rootless.IntrinsicLaneRead.line_disjoint
#print axioms LocalStar.Rootless.IntrinsicLaneRead.effect_read

#print axioms LocalStar.Rootless.IntrinsicLaneRead.effect_idempotent
#print axioms LocalStar.Rootless.IntrinsicLaneRead.effect_symmetric

#print axioms LocalStar.Rootless.IntrinsicLaneRead.exactHalf_ok
#print axioms LocalStar.Rootless.IntrinsicLaneRead.mixed_coefficient
#print axioms LocalStar.Rootless.IntrinsicLaneRead.exact_effect_bounds
