import Phase3_0261.CL288NativeBinaryPhaseCounter
import Phase3_0212.CR1aefTrace

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.PaperFNativeBinary.SeedInvariant

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "S" => r162SqrtSevenReal
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)

private theorem adjacent_poly (a b c d t : Q) :
    d*(c*a + -(d*t*b)) + c*(d*a+c*b) =
    (c*c+d*d*t)*b + (d+d)*(c*a + -(d*t*b)) := by
  let A := PE.var o
  let B := PE.var (s o)
  let C := PE.var (s (s o))
  let D := PE.var (s (s (s o)))
  let T := PE.var (s (s (s (s o))))
  exact polyCheck_sound (lookup [a,b,c,d,t]) (show polyCheck
    (D*(C*A + -(D*T*B)) + C*(D*A+C*B))
    ((C*C+D*D*T)*B + (D+D)*(C*A + -(D*T*B))) = true from by decide +kernel)

theorem adjacent (n : TreeN) :
    (phaseOrbit (s (s n))).2 = (phaseOrbit n).2 + halfQ*(phaseOrbit (s n)).1 := by
  let z := phaseOrbit n
  change quarterQ*(phaseC*z.1 + -(quarterQ*r162SevenQ*z.2)) +
    phaseC*(quarterQ*z.1+phaseC*z.2) =
    z.2 + halfQ*(phaseC*z.1 + -(quarterQ*r162SevenQ*z.2))
  rw [adjacent_poly, phase_coeff_norm, one_mul, quarter_double]

theorem prefix_second (n : TreeN) :
    (weightPrefix weight (s n)).2 =
    ((𝟙 : Q)+𝟙)*((phaseOrbit n).2 * (phaseOrbit (s n)).2) := by
  induction n with
  | nil =>
    change (𝟘 : Q) + 𝟙*𝟘 = (𝟙+𝟙)*(𝟘*(phaseOrbit (s o)).2)
    rw [zero_mul, mul_zero, mul_zero, add_zero]
  | cons d n ih =>
    cases d
    change (weightPrefix weight (s n)).2 + (phaseOrbit (s n)).1*(phaseOrbit (s n)).2 =
      (𝟙+𝟙)*((phaseOrbit (s n)).2*(phaseOrbit (s (s n))).2)
    rw [ih, adjacent, mul_comm (phaseOrbit (s n)).2, right_distrib (phaseOrbit n).2, left_distrib,
      mul_assoc halfQ, ← mul_assoc (𝟙+𝟙) halfQ, right_distrib 𝟙 𝟙 halfQ,
      one_mul, half_double, one_mul]

theorem initial_weights : weight o = qconst halfQ ∧ counterWeight o = qconst halfQ := by
  change (halfQ, (𝟙 : Q)*𝟘) = (halfQ,𝟘) ∧ (halfQ,-((𝟙 : Q)*𝟘)) = (halfQ,𝟘)
  rw [mul_zero,neg_zero]
  exact ⟨rfl,rfl⟩

private theorem first_step :
    countStep (qconst 𝟘) (qconst halfQ) = (o,qconst halfQ) := by
  have he : qadd (qconst 𝟘) (qconst halfQ) = qconst halfQ := by
    change ((𝟘 : Q)+halfQ, (𝟘 : Q)+𝟘) = (halfQ,𝟘)
    rw [zero_add,zero_add]
  have h : ¬ (𝟙 ≤ eval (qadd (qconst 𝟘) (qconst halfQ))) := by
    rw [he,eval_const,← ofQ_one]
    exact fun hh => TreeR.not_lt_of_le hh (ofQ_lt_ofQ ff_ew_half_facts.2.2)
  letI := decideGEOne (qadd (qconst 𝟘) (qconst halfQ))
  unfold countStep
  rw [ite_eq_right h,he]

theorem zero_first : run 𝟘 weight (s o) = (o,qconst halfQ) ∧
    run 𝟘 counterWeight (s o) = (o,qconst halfQ) := by
  let f := fun t : TreeN × Quad => (o+t.1,t.2)
  change f (countStep (qconst 𝟘) (weight o)) = (o,qconst halfQ) ∧
    f (countStep (qconst 𝟘) (counterWeight o)) = (o,qconst halfQ)
  rw [initial_weights.1,initial_weights.2,first_step]
  exact ⟨rfl,rfl⟩

private theorem product_powers (w : r173RotationCoord) (n k : TreeN) :
    r240Powers w (n+k) = r173RotationMul (r240Powers w n) (r240Powers w k) := by
  induction n with
  | nil =>
    change r240Powers w k = r173RotationMul r173RotationOne (r240Powers w k)
    rw [r173Rotation_mul_comm, r173Rotation_mul_one]
  | cons d n ih =>
    cases d
    change r173RotationMul w (r240Powers w (n+k)) =
      r173RotationMul (r173RotationMul w (r240Powers w n)) (r240Powers w k)
    rw [ih, r173Rotation_mul_assoc]

theorem second_ne (c : Child (r248Arity o)) (n : TreeN) :
    (phaseOrbit (s n)).2 ≠ 𝟘 := by
  intro h
  let z := phasePoint (phaseOrbit (s n))
  have hz : z.2 = 𝟘 := by
    change ofQ (phaseOrbit (s n)).2*S = 𝟘
    rw [h, ofQ_zero, zero_mul]
  have hu : z.1*z.1 + z.2*z.2 = 𝟙 := phase_unit c (s n)
  apply cr1aef_no_positive_return o (n + s n)
  change (r240Powers (ffFoilAdjacentCoord o) (s n + s n)).1 = 𝟙
  rw [product_powers,← phase_power c]
  change z.1*z.1 + -(z.2*z.2) = 𝟙
  rw [hz,zero_mul,add_zero] at hu
  rw [hz,zero_mul,neg_zero,add_zero,hu]

theorem prefix_second_ne (c : Child (r248Arity o)) (n : TreeN) :
    (weightPrefix weight (s (s n))).2 ≠ 𝟘 := by
  rw [prefix_second]
  refine TField.mul_ne_zero' ?_ (TField.mul_ne_zero' (second_ne c n) (second_ne c (s n)))
  exact Ne.symm (TOField.ne_of_lt
    (TOField.lt_trans TOField.zero_lt_one (TOField.lt_add_of_pos_right TOField.zero_lt_one)))

theorem prefix_irrational (c : Child (r248Arity o)) (n : TreeN) (q : Q) :
    eval (weightPrefix weight (s (s n))) ≠ ofQ q := by
  intro h
  let z := weightPrefix weight (s (s n))
  have hh : ofQ z.1 + ofQ z.2*S + -ofQ q = 𝟘 := by
    change eval z + -ofQ q = 𝟘
    rw [h,add_neg_cancel]
  rw [add_right_comm,← ofQ_neg,← ofQ_add] at hh
  exact prefix_second_ne c n (eval_injective_zero _ _ hh).2

theorem no_threshold (c : Child (r248Arity o)) (seed : Q) (n : TreeN) :
    eval (qadd (run seed weight (s n)).2 (weight (s n))) ≠ 𝟙 := by
  intro h
  have hh := congrArg (fun x : F => x + eval (weight (s n))) (run_ledger seed weight (s n))
  let k := (run seed weight (s n)).1
  change ofQ (cn k) + eval (run seed weight (s n)).2 + eval (weight (s n)) =
    ofQ seed + eval (weightPrefix weight (s n)) + eval (weight (s n)) at hh
  rw [add_assoc,add_assoc,← eval_add,← eval_add,h] at hh
  apply prefix_irrational c n ((cn k+𝟙)+ -seed)
  rw [ofQ_add,ofQ_neg,ofQ_add,ofQ_one,hh,add_right_comm,add_neg_cancel,zero_add]
  rfl

theorem complementary_after_zero (c : Child (r248Arity o)) (n : TreeN) :
    eval (run 𝟘 weight (s n)).2 + eval (run 𝟘 counterWeight (s n)).2 = 𝟙 := by
  induction n with
  | nil =>
    change eval (run 𝟘 weight (s o)).2 + eval (run 𝟘 counterWeight (s o)).2 = 𝟙
    rw [zero_first.1,zero_first.2]
    change eval (qconst halfQ) + eval (qconst halfQ) = 𝟙
    rw [eval_const,← ofQ_add,half_double,ofQ_one]
  | cons d n ih =>
    cases d
    change eval (countStep (run 𝟘 weight (s n)).2 (weight (s n))).2 +
      eval (countStep (run 𝟘 counterWeight (s n)).2 (counterWeight (s n))).2 = 𝟙
    apply parallel_residue _ _ _ _ ih _ (no_threshold c 𝟘 n)
    rw [← eval_add,weights_complement,eval_const,ofQ_one]

theorem each_after_zero (c : Child (r248Arity o)) (n : TreeN) :
    let l := countStep (run 𝟘 weight (s n)).2 (weight (s n))
    let r := countStep (run 𝟘 counterWeight (s n)).2 (counterWeight (s n))
    (l.1 = TreeN.one ∧ r.1 = o) ∨ (l.1 = o ∧ r.1 = TreeN.one) := by
  dsimp only
  apply parallel_exactly_one _ _ _ _ (complementary_after_zero c n) _ (no_threshold c 𝟘 n)
  rw [← eval_add,weights_complement,eval_const,ofQ_one]

theorem total_after_zero (c : Child (r248Arity o)) (n : TreeN) :
    (run 𝟘 weight (s n)).1 + (run 𝟘 counterWeight (s n)).1 = n := by
  induction n with
  | nil =>
    change (run 𝟘 weight (s o)).1 + (run 𝟘 counterWeight (s o)).1 = o
    rw [zero_first.1,zero_first.2]
    rfl
  | cons d n ih =>
    cases d
    change ((run 𝟘 weight (s n)).1+(countStep (run 𝟘 weight (s n)).2 (weight (s n))).1) +
      ((run 𝟘 counterWeight (s n)).1+
      (countStep (run 𝟘 counterWeight (s n)).2 (counterWeight (s n))).1) = s n
    rcases each_after_zero c n with h | h
    · rw [h.1,h.2,TreeN.add_zero,TreeN.add_one,TreeN.succ_add,ih]
    · rw [h.1,h.2,TreeN.add_zero,TreeN.add_one,TreeN.add_succ,ih]

end CNNA.PaperFNativeBinary.SeedInvariant
