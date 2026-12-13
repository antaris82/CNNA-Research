import Phase3_0200.FoilNativeFlow
import FoilCandidate.FoilClassicalFlow
import Bridge.RealEvaluation
import ConsolidatedR73.HilbertBridges

open CSR CRing TField TreeR LocalStar.Rootless CNNAComparison Filter Topology
namespace CNNA.FoilClassical

noncomputable section

private theorem rat_nat (n : TreeN) :
    rationalValue (TField.natCast (K := QStar) n) = (count n:ℝ) := by
  induction n with
  | nil => change rationalValue (𝟘 : QStar) = ((0:ℕ):ℝ); simpa using rational_zero
  | cons u n ih =>
    cases u
    change rationalValue ((𝟙 : QStar) + TField.natCast n) = ((count n+1:ℕ):ℝ)
    rw [rational_add,rational_one,ih]
    push_cast
    ring

private theorem rat_inv (x : QStar) (hx : x ≠ 𝟘) :
    rationalValue (TField.inv x) = (rationalValue x)⁻¹ := by
  have hn : rationalValue x ≠ 0 := fun h => hx (rational_injective (h.trans rational_zero.symm))
  have he := congrArg rationalValue (TField.mul_inv_cancel' hx)
  rw [rational_mul,rational_one] at he
  rw [← one_div]
  exact (eq_div_iff hn).mpr ((_root_.mul_comm _ _).trans he)

theorem adjacent_lambda_value (n : ℕ) :
    rationalValue (ffGapAdjacent (path n)) = adjacentLambda n := by
  rw [ff_foil_adjacent_native_lambda]
  unfold r249P r249M
  have h : (TField.natCast (K := QStar) (r248Arity (path n))) ≠ 𝟘 :=
    TField.natCast_succ_ne_zero _
  rw [rational_mul,rational_mul,rational_mul,rat_inv _ h,rat_nat,rat_nat]
  have h₁ : count (r248Arity (path n)) = n+2 := count_path (n+2)
  have h₂ : count (TreeN.succ (path n)) = n+1 := count_path (n+1)
  rw [h₁,h₂]
  unfold adjacentLambda
  push_cast
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  field_simp [hn]

def evaluatedCoord (q : r173RotationCoord) : ℂ :=
  (realValue q.1 : ℂ)+(realValue q.2 : ℂ)*Complex.I

private theorem eval_mul (x y : r173RotationCoord) :
    evaluatedCoord (r173RotationMul x y) = evaluatedCoord x * evaluatedCoord y := by
  apply Complex.ext <;> simp [evaluatedCoord,r173RotationMul,real_add,real_mul,real_neg,
    Complex.mul_re,Complex.mul_im] <;> ring

private theorem eval_powers (q : r173RotationCoord) (n : ℕ) :
    evaluatedCoord (r240Powers q (path n)) = evaluatedCoord q ^ n := by
  induction n with
  | zero =>
    change evaluatedCoord r173RotationOne = _
    simp [evaluatedCoord,r173RotationOne,real_one,real_zero]
  | succ n ih =>
    change evaluatedCoord (r173RotationMul q (r240Powers q (path n))) = _
    rw [eval_mul,ih,pow_succ,_root_.mul_comm]

theorem adjacent_rotation_value (n : ℕ) (c : Child (r248Arity (path n))) :
    evaluatedCoord (ffFoilAdjacentCoord (path n)) = adjacentResponse n := by
  let b := path n
  let lam : TreeR QStar := TreeR.ofQ (ffGapAdjacent b)
  let r := ffFoilAdjacentNormalizer b
  let d := (1-adjacentLambda n)*adjacentLambda n
  have hlam : realValue lam = adjacentLambda n := (real_ofQ _).trans (adjacent_lambda_value n)
  have hd : realValue ((𝟙 + -lam)*lam) = d := by
    unfold d
    rw [real_mul,real_add,real_one,real_neg,hlam]
    rfl
  have hr : 0 ≤ realValue r :=
    (real_le 𝟘 r).mp (r84C_sqrtR_nonneg _) |> fun h => by rwa [real_zero] at h
  have hg := congrArg realValue (ff_foil_adjacent_normalizes b c)
  change realValue ((r*r)*((𝟙+ -lam)*lam)) = realValue 𝟙 at hg
  rw [real_mul,real_mul,hd,real_one] at hg
  have hd₀ : 0 ≤ d := by
    unfold d
    rw [← adjacentRoot_sq]
    have hp : (adjacentRoot n)^2 ≤ 1 := by
      have h := adjacentRoot_le_one n
      have h₀ : 0 ≤ adjacentRoot n := by unfold adjacentRoot adjacentR; positivity
      nlinarith
    exact mul_nonneg (sub_nonneg.mpr hp) (sq_nonneg _)
  have hsv : realValue r * d = Real.sqrt d := by
    have hh := Real.sqrt_sq (mul_nonneg hr hd₀)
    rw [show (realValue r*d)^2 = d by linear_combination d*hg] at hh
    exact hh.symm
  have htwo : realValue omegaRealTwo = 2 := by
    change realValue ((𝟙 : TreeR QStar)+𝟙) = 2
    rw [real_add,real_one]
    norm_num
  change (realValue (omegaRealTwo*lam + -(𝟙 : TreeR QStar)) : ℂ) +
    (realValue (omegaRealTwo*(r*((𝟙+ -lam)*lam))) : ℂ)*Complex.I = adjacentResponse n
  rw [real_add,real_neg,real_one,real_mul,real_mul,real_mul,htwo,hlam,hd,hsv]
  rfl

def observed (p : OmegaNode TreeN.zero) (n m : ℕ) (c : Child (r248Arity (path n)))
    (z : ℂ) : ℂ :=
  let b := path n
  evaluatedCoord (ffFoilAdjacentRead p b c
    (omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (TreeN.succ b) [c]) (path m)
      (ffFoilAdjacentChart p b c (realInput z.re) (realInput z.im))))

theorem observed_exact (p : OmegaNode TreeN.zero) (n m : ℕ) (c : Child (r248Arity (path n)))
    (z : ℂ) : observed p n m c z = adjacentResponse n ^ m * z := by
  unfold observed
  dsimp only
  rw [ff_foil_adjacent_actual_read,eval_mul,eval_powers,adjacent_rotation_value n c]
  congr 1
  apply Complex.ext <;> simp [evaluatedCoord,realInput_spec]

theorem native_continuous_flow (p : OmegaNode TreeN.zero) (c : ∀ n : ℕ, Child (r248Arity (path n)))
    (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    Tendsto (fun n => observed p n (2*clock t n) (c n) z) atTop
      (𝓝 (Complex.exp ((↑(-t):ℂ)*Complex.I)*z)) := by
  simp only [observed_exact]
  exact (adjacent_continuous_flow t ht).mul_const z

local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P0" => OmegaNode TreeN.zero

def chartValue (p : P0) (b : TreeN) (c : Child (r248Arity b)) (z : ℂ) : H p :=
    ffFoilAdjacentChart p b c (realInput z.re) (realInput z.im)

theorem chart_value_distance (p : P0) (b : TreeN) (c : Child (r248Arity b)) (z w : ℂ) :
    realValue (r73HaarSqDist p (chartValue p b c z) (chartValue p b c w)) =
      Complex.normSq (z-w) := by
  unfold chartValue r73HaarSqDist
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  simp only [ff_foil_adjacent_chart_pair,real_add,real_neg,real_mul,realInput_spec,
    Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  ring

def transported (p : P0) (b : TreeN) (c : Child (r248Arity b)) (n m : ℕ)
    (d : Child (r248Arity (path n))) (z : ℂ) : H p :=
  ffFoilAdjacentTransport p (path n) b d c
    (omegaHaarCompletion_responseIterate p (r249Base p (path n)) (r249Deep p (path n) (TreeN.succ (path n)) [d])
      (path m) (chartValue p (path n) d z))

theorem transported_eq (p : P0) (b : TreeN) (c : Child (r248Arity b)) (n m : ℕ)
    (d : Child (r248Arity (path n))) (z : ℂ) :
    transported p b c n m d z = chartValue p b c (observed p n m d z) := by
  unfold transported ffFoilAdjacentTransport chartValue observed
  dsimp only
  apply congrArg₂ (ffFoilAdjacentChart p b c)
  · apply real_injective
    simp [evaluatedCoord,realInput_spec]
  · apply real_injective
    simp [evaluatedCoord,realInput_spec]

theorem transported_energy_limit (p : P0) (b : TreeN) (c : Child (r248Arity b))
    (d : ∀ n : ℕ, Child (r248Arity (path n))) (t : ℝ) (ht : 0 ≤ t) (z : ℂ) :
    Tendsto (fun n => realValue (r73HaarSqDist p
       (transported p b c n (2*clock t n) (d n) z)
       (chartValue p b c (Complex.exp ((↑(-t):ℂ)*Complex.I)*z)))) atTop (𝓝 0) := by
  let w := Complex.exp ((↑(-t):ℂ)*Complex.I)*z
  have hh := (native_continuous_flow p d t ht z).sub_const w
  change Tendsto _ _ (𝓝 (w-w)) at hh
  rw [_root_.sub_self] at hh
  have hx := Complex.continuous_normSq.continuousAt.tendsto.comp hh
  rw [Complex.normSq_zero] at hx
  change Tendsto (fun n => Complex.normSq (observed p n (2*clock t n) (d n) z - w)) atTop (𝓝 0) at hx
  simpa only [transported_eq,chart_value_distance,w] using hx

end
end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.adjacent_lambda_value
#print axioms CNNA.FoilClassical.adjacent_rotation_value
#print axioms CNNA.FoilClassical.observed_exact
#print axioms CNNA.FoilClassical.native_continuous_flow
#print axioms CNNA.FoilClassical.chart_value_distance
#print axioms CNNA.FoilClassical.transported_eq
#print axioms CNNA.FoilClassical.transported_energy_limit
