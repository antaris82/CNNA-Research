import Phase3_0200.FoilNativeFlow
-- CR-claude-1aefefb3 (claim 259bfd05aa5749bda1d58a7354f2d944): accepted candidate CR1aefTrace.lean, body verbatim; integrated as native module Phase3_0212.CR1aefTrace.

/-!
# CR-claude-1aefefb3 (remainder of CL-109, Paper E EW-PH4): integer trace binding

For the actual adjacent foil rotation `q = ffFoilAdjacentCoord b` (scalar arity `P = b + 2`,
`λ = ffGapAdjacent b = (P−1)/P³`, trace `q.1 + q.1 = 4(P−1)/P³ − 2`), this module binds the
trace to the coprime integer recurrence of R240:

* odd `P`: numerator `a = 4(P−1) − 2P³`, denominator `d = P³`;
* even `P = 2M`: reduced numerator `a = 2M(1 − 2M²) − 1`, denominator `d = 2M³`;
* `cr1aef_trace_hyp`: `r235Embed d · (q.1 + q.1) = r235Embed a` (the hypothesis of
  `r240_trace_embedding`), with explicit Bézout witnesses `a·u + d·v = 1`;
* `cr1aef_trace_embedding`: every power `q^n` has `d^n (2 Re q^n)` equal to the integer
  `(r240Trace a d n).1`;
* `cr1aef_no_positive_return`: no positive power of the actual adjacent rotation has first
  coordinate one (`r240_positive_power_no_return`).

The Bézout polynomials (even case, odd case modulo `P`, cube lift) are taken from ChatGPT's
draft `knowledge/reports/PAPER_E_CANDIDATES/2026-12-14-RG-PH-CLOSURE/TraceArithmeticDraft.lean`
(`ff_ew_even_trace_bezout_poly`, `ff_ew_odd_trace_bezout_mod_p`, `ff_ew_trace_bezout_lift_poly`),
restated here under local names so that this module does not import the unbuilt draft.
-/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "F" => TreeR QStar

set_option maxHeartbeats 10000000

/-! ## Parity of the arity parameter -/

theorem cr1aef_parity (b : TreeN) : ∃ m : TreeN, b = m + m ∨ b = TreeN.succ (m + m) := by
  induction b with
  | nil => exact ⟨TreeN.zero, Or.inl rfl⟩
  | cons c n ih =>
    cases c
    obtain ⟨m, hm | hm⟩ := ih
    · exact ⟨m, Or.inr (congrArg TreeN.succ hm)⟩
    · refine ⟨TreeN.succ m, Or.inl ?_⟩
      change TreeN.succ n = TreeN.succ m + TreeN.succ m
      rw [TreeN.succ_add, TreeN.add_succ, hm]

/-! ## Bézout polynomials (from the ChatGPT draft, restated) -/

theorem cr1aef_even_bezout_poly (m : TreeZ) :
    (((𝟙+𝟙)*m*(𝟙+ -((𝟙+𝟙)*(m*m))))+ -𝟙)*(-(𝟙+((𝟙+𝟙)*m*(𝟙+ -((𝟙+𝟙)*(m*m))))+((𝟙+𝟙)*m*(𝟙+ -((𝟙+𝟙)*(m*m))))*((𝟙+𝟙)*m*(𝟙+ -((𝟙+𝟙)*(m*m))))))+((𝟙+𝟙)*(m*m*m))*(((𝟙+𝟙)+(𝟙+𝟙))*((𝟙+ -((𝟙+𝟙)*(m*m)))*(𝟙+ -((𝟙+𝟙)*(m*m)))*(𝟙+ -((𝟙+𝟙)*(m*m))))) = 𝟙 := by
  let pm := PE.var TreeN.zero
  have h : polyCheck ((((PE.one+PE.one)*pm*(PE.one+ -((PE.one+PE.one)*(pm*pm))))+ -PE.one)*(-(PE.one+((PE.one+PE.one)*pm*(PE.one+ -((PE.one+PE.one)*(pm*pm))))+((PE.one+PE.one)*pm*(PE.one+ -((PE.one+PE.one)*(pm*pm))))*((PE.one+PE.one)*pm*(PE.one+ -((PE.one+PE.one)*(pm*pm))))))+((PE.one+PE.one)*(pm*pm*pm))*(((PE.one+PE.one)+(PE.one+PE.one))*((PE.one+ -((PE.one+PE.one)*(pm*pm)))*(PE.one+ -((PE.one+PE.one)*(pm*pm)))*(PE.one+ -((PE.one+PE.one)*(pm*pm)))))) (PE.one) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [m]) h

theorem cr1aef_odd_bezout_mod_p (m : TreeZ) :
    (((𝟙+𝟙)+(𝟙+𝟙))*((m+m+𝟙)+ -𝟙)+ -((𝟙+𝟙)*((m+m+𝟙)*(m+m+𝟙)*(m+m+𝟙))))*(-((m+𝟙)*(m+𝟙)))+(m+m+𝟙)*((((𝟙+𝟙)+(𝟙+𝟙))+ -((𝟙+𝟙)*((m+m+𝟙)*(m+m+𝟙))))*((m+𝟙)*(m+𝟙))+ -(m+m+𝟙)+ -(𝟙+𝟙)) = 𝟙 := by
  let pm := PE.var TreeN.zero
  have h : polyCheck ((((PE.one+PE.one)+(PE.one+PE.one))*((pm+pm+PE.one)+ -PE.one)+ -((PE.one+PE.one)*((pm+pm+PE.one)*(pm+pm+PE.one)*(pm+pm+PE.one))))*(-((pm+PE.one)*(pm+PE.one)))+(pm+pm+PE.one)*((((PE.one+PE.one)+(PE.one+PE.one))+ -((PE.one+PE.one)*((pm+pm+PE.one)*(pm+pm+PE.one))))*((pm+PE.one)*(pm+PE.one))+ -(pm+pm+PE.one)+ -(PE.one+PE.one))) (PE.one) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [m]) h

theorem cr1aef_bezout_lift_poly (a d u v : TreeZ) :
    a*(u*(𝟙+(d*v+(d*v)*(d*v))))+(d*d*d)*(v*v*v) =
      (a*u+d*v)*(𝟙+(d*v+(d*v)*(d*v)))+ -(d*v+(d*v)*(d*v)) := by
  let pa := PE.var TreeN.zero
  let pd := PE.var (TreeN.succ TreeN.zero)
  let pu := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
  let pv := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
  have h : polyCheck (pa*(pu*(PE.one+(pd*pv+(pd*pv)*(pd*pv))))+(pd*pd*pd)*(pv*pv*pv))
      ((pa*pu+pd*pv)*(PE.one+(pd*pv+(pd*pv)*(pd*pv)))+ -(pd*pv+(pd*pv)*(pd*pv))) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [a,d,u,v]) h

theorem cr1aef_bezout_cube (a d u v : TreeZ) (h : a*u+d*v = 𝟙) :
    a*(u*(𝟙+(d*v+(d*v)*(d*v))))+(d*d*d)*(v*v*v) = 𝟙 := by
  rw [cr1aef_bezout_lift_poly, h, one_mul, add_assoc, add_neg_cancel, add_zero]


/-! ## Integer numerators and denominators -/

/-- The actual scalar arity `P = b + 2` as an integer. -/
def cr1aefP (b : TreeN) : TreeZ := TreeZ.ofN (r248Arity b)

/-- Odd arity: numerator `4(P−1) − 2P³`. -/
def cr1aefOddNum (p : TreeZ) : TreeZ := ((𝟙+𝟙)+(𝟙+𝟙))*(p + -𝟙) + -((𝟙+𝟙)*(p*p*p))
/-- Odd arity: denominator `P³`. -/
def cr1aefOddDen (p : TreeZ) : TreeZ := p*p*p
/-- Even arity `P = 2M`: reduced numerator `2M(1 − 2M²) − 1`. -/
def cr1aefEvenNum (m : TreeZ) : TreeZ := (𝟙+𝟙)*m*(𝟙+ -((𝟙+𝟙)*(m*m))) + -𝟙
/-- Even arity `P = 2M`: reduced denominator `2M³`. -/
def cr1aefEvenDen (m : TreeZ) : TreeZ := (𝟙+𝟙)*(m*m*m)

theorem cr1aef_odd_bezout (m : TreeZ) :
    ∃ u v : TreeZ, cr1aefOddNum (m+m+𝟙)*u + cr1aefOddDen (m+m+𝟙)*v = 𝟙 := by
  have h := cr1aef_odd_bezout_mod_p m
  exact ⟨_, _, cr1aef_bezout_cube _ _ _ _ h⟩

theorem cr1aef_even_bezout (m : TreeZ) :
    ∃ u v : TreeZ, cr1aefEvenNum m*u + cr1aefEvenDen m*v = 𝟙 :=
  ⟨_, _, cr1aef_even_bezout_poly m⟩

/-! ## Arity parity in integers -/

theorem cr1aef_P_even (m : TreeN) :
    cr1aefP (m + m) = TreeZ.ofN (TreeN.succ m) + TreeZ.ofN (TreeN.succ m) := by
  have h : r248Arity (m + m) = TreeN.succ m + TreeN.succ m := by
    change TreeN.succ (TreeN.succ (m + m)) = TreeN.succ m + TreeN.succ m
    rw [TreeN.succ_add, TreeN.add_succ]
  unfold cr1aefP
  rw [h, TreeZ.ofN_add]

theorem cr1aef_P_odd (m : TreeN) :
    cr1aefP (TreeN.succ (m + m)) = TreeZ.ofN (TreeN.succ m) + TreeZ.ofN (TreeN.succ m) + 𝟙 := by
  have h : r248Arity (TreeN.succ (m + m)) = (TreeN.succ m + TreeN.succ m) + TreeN.one := by
    change TreeN.succ (TreeN.succ (TreeN.succ (m + m))) =
      (TreeN.succ m + TreeN.succ m) + TreeN.succ TreeN.zero
    rw [TreeN.add_succ (TreeN.succ m + TreeN.succ m) TreeN.zero, TreeN.add_zero,
      TreeN.succ_add, TreeN.add_succ]
  unfold cr1aefP
  rw [h, TreeZ.ofN_add, TreeZ.ofN_add, TreeZ.ofN_one]

/-! ## Denominators are not units -/

theorem cr1aef_odd_den_nonunit (b : TreeN) (z : TreeZ) : cr1aefOddDen (cr1aefP b)*z ≠ 𝟙 := by
  have he : cr1aefOddDen (cr1aefP b)*z = cr1aefP b*((cr1aefP b*cr1aefP b)*z) := by
    let p := PE.var TreeN.zero
    let w := PE.var (TreeN.succ TreeN.zero)
    have hc : polyCheck ((p*p*p)*w) (p*((p*p)*w)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [cr1aefP b, z]) hc
  rw [he]
  exact r240_integer_den_nonunit b _

theorem cr1aef_even_den_nonunit (m z : TreeZ) : cr1aefEvenDen m*z ≠ 𝟙 := by
  have he : cr1aefEvenDen m*z = (𝟙+𝟙)*((m*m*m)*z) := by
    unfold cr1aefEvenDen
    rw [mul_assoc]
  have h2 : (𝟙+𝟙 : TreeZ) = TreeZ.ofN (TreeN.succ (TreeN.succ TreeN.zero)) :=
    (TreeZ.ofN_add TreeN.one TreeN.one).symm
  rw [he, h2]
  exact r240_integer_den_nonunit TreeN.zero _

/-! ## The actual adjacent coordinate in real coordinates -/

private theorem cr1aef_embed_one : r235Embed (𝟙 : TreeZ) = (𝟙 : F) := rfl

theorem cr1aef_P_embed (b : TreeN) : r235Embed (cr1aefP b) = ofQ (r249P b) := by
  unfold cr1aefP
  change TreeR.ofZRα (TreeZ.ofN (r248Arity b)) = _
  rw [← TreeR.natR_eq_ofZRα]
  rfl

theorem cr1aef_PT (b : TreeN) : ofQ (r249P b) * ofQ (inv (r249P b)) = (𝟙 : F) := by
  have hp : (𝟘 : QStar) < r249P b := natCast_pos (TreeN.zero_lt_succ _)
  rw [← ofQ_mul, TField.mul_inv_cancel _ (fun h => TOField.lt_irrefl _ (h ▸ hp)), ofQ_one]

theorem cr1aef_first (b : TreeN) :
    (ffFoilAdjacentCoord b).1 =
      (𝟙+𝟙)*((ofQ (inv (r249P b))*ofQ (inv (r249P b)))*((ofQ (r249P b) + -𝟙)*ofQ (inv (r249P b))))
        + -𝟙 := by
  change omegaRealTwo*ofQ (ffGapAdjacent b) + -𝟙 = _
  have hM : r249M b = r249P b + -𝟙 := by
    change natCast (K := QStar) (TreeN.succ b) = (𝟙 + natCast (TreeN.succ b)) + -𝟙
    rw [add_comm, ← add_assoc, neg_add_cancel, zero_add]
  rw [ff_foil_adjacent_native_lambda, hM, ofQ_mul, ofQ_mul, ofQ_mul, ofQ_add, ofQ_neg, ofQ_one]
  rfl

theorem cr1aef_unit (b : TreeN) : r173RotationUnit (ffFoilAdjacentCoord b) :=
  r240_mode_coord_unit _ _ (ff_foil_adjacent_normalizes b ⟨TreeN.zero, TreeN.zero_lt_succ _⟩)

/-! ## The R240 trace hypotheses -/

private theorem cr1aef_odd_poly (P T : F) :
    P*P*P*(((𝟙+𝟙)*((T*T)*((P + -𝟙)*T)) + -𝟙) + ((𝟙+𝟙)*((T*T)*((P + -𝟙)*T)) + -𝟙)) =
      ((P*T)*(P*T)*(P*T))*(((𝟙+𝟙)+(𝟙+𝟙))*(P + -𝟙)) + -((𝟙+𝟙)*(P*P*P)) := by
  let p := PE.var TreeN.zero
  let t := PE.var (TreeN.succ TreeN.zero)
  have hc : polyCheck (p*p*p*(((PE.one+PE.one)*((t*t)*((p + -PE.one)*t)) + -PE.one) +
      ((PE.one+PE.one)*((t*t)*((p + -PE.one)*t)) + -PE.one)))
      (((p*t)*(p*t)*(p*t))*(((PE.one+PE.one)+(PE.one+PE.one))*(p + -PE.one)) +
        -((PE.one+PE.one)*(p*p*p))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [P, T]) hc

private theorem cr1aef_even_poly (M T : F) :
    ((𝟙+𝟙)*(M*M*M))*(((𝟙+𝟙)*((T*T)*(((M+M) + -𝟙)*T)) + -𝟙) +
        ((𝟙+𝟙)*((T*T)*(((M+M) + -𝟙)*T)) + -𝟙)) =
      (((M+M)*T)*((M+M)*T)*((M+M)*T))*((M+M) + -𝟙) + -((𝟙+𝟙)*((𝟙+𝟙)*(M*M*M))) := by
  let m := PE.var TreeN.zero
  let t := PE.var (TreeN.succ TreeN.zero)
  have hc : polyCheck (((PE.one+PE.one)*(m*m*m))*(((PE.one+PE.one)*((t*t)*(((m+m) + -PE.one)*t)) + -PE.one) +
      ((PE.one+PE.one)*((t*t)*(((m+m) + -PE.one)*t)) + -PE.one)))
      ((((m+m)*t)*((m+m)*t)*((m+m)*t))*((m+m) + -PE.one) +
        -((PE.one+PE.one)*((PE.one+PE.one)*(m*m*m)))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [M, T]) hc

private theorem cr1aef_even_tail (M : F) :
    ((M+M) + -𝟙) + -((𝟙+𝟙)*((𝟙+𝟙)*(M*M*M))) = (𝟙+𝟙)*M*(𝟙+ -((𝟙+𝟙)*(M*M))) + -𝟙 := by
  let m := PE.var TreeN.zero
  have hc : polyCheck (((m+m) + -PE.one) + -((PE.one+PE.one)*((PE.one+PE.one)*(m*m*m))))
      ((PE.one+PE.one)*m*(PE.one+ -((PE.one+PE.one)*(m*m))) + -PE.one) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [M]) hc

theorem cr1aef_odd_hyp (b : TreeN) :
    r235Embed (cr1aefOddDen (cr1aefP b))*((ffFoilAdjacentCoord b).1 + (ffFoilAdjacentCoord b).1) =
      r235Embed (cr1aefOddNum (cr1aefP b)) := by
  unfold cr1aefOddDen cr1aefOddNum
  simp only [r235_embed_add, r235_embed_mul, r235_embed_neg, cr1aef_P_embed]
  rw [cr1aef_first, cr1aef_odd_poly, cr1aef_PT, one_mul, one_mul, one_mul]
  rfl

theorem cr1aef_even_hyp (m : TreeN) :
    r235Embed (cr1aefEvenDen (TreeZ.ofN (TreeN.succ m)))*
        ((ffFoilAdjacentCoord (m + m)).1 + (ffFoilAdjacentCoord (m + m)).1) =
      r235Embed (cr1aefEvenNum (TreeZ.ofN (TreeN.succ m))) := by
  have hP : ofQ (r249P (m + m)) = r235Embed (TreeZ.ofN (TreeN.succ m)) + r235Embed (TreeZ.ofN (TreeN.succ m)) := by
    rw [← cr1aef_P_embed, cr1aef_P_even, r235_embed_add]
  have hPT := cr1aef_PT (m + m)
  rw [hP] at hPT
  rw [cr1aef_first, hP]
  unfold cr1aefEvenDen cr1aefEvenNum
  simp only [r235_embed_add, r235_embed_mul, r235_embed_neg, cr1aef_embed_one]
  rw [cr1aef_even_poly, hPT, one_mul, one_mul, one_mul, cr1aef_even_tail]

/-! ## Combined binding for every arity -/

/-- For every actual arity there are coprime integers `a`, `d` (with `d` not a unit) such that
`d · (q.1 + q.1) = a` for the actual adjacent rotation `q`: odd `P` uses `(4(P−1) − 2P³, P³)`,
even `P = 2M` uses `(2M(1 − 2M²) − 1, 2M³)`. -/
theorem cr1aef_trace_data (b : TreeN) :
    ∃ a d : TreeZ,
      r235Embed d*((ffFoilAdjacentCoord b).1 + (ffFoilAdjacentCoord b).1) = r235Embed a ∧
      (∃ u v : TreeZ, a*u + d*v = 𝟙) ∧ (∀ z : TreeZ, d*z ≠ 𝟙) := by
  obtain ⟨m, hm | hm⟩ := cr1aef_parity b
  · subst hm
    exact ⟨_, _, cr1aef_even_hyp m, cr1aef_even_bezout _, cr1aef_even_den_nonunit _⟩
  · subst hm
    refine ⟨_, _, cr1aef_odd_hyp _, ?_, cr1aef_odd_den_nonunit _⟩
    rw [cr1aef_P_odd]
    exact cr1aef_odd_bezout _

/-- Integer trace recurrence of the actual adjacent rotation: `d^n (2 Re q^n)` is the integer
`(r240Trace a d n).1`, and the next numerator stays coprime to `d`. -/
theorem cr1aef_trace_embedding (b n : TreeN) :
    ∃ a d : TreeZ, (∃ u v : TreeZ, a*u + d*v = 𝟙) ∧ (∀ z : TreeZ, d*z ≠ 𝟙) ∧
      r235Embed (r240Trace a d n).1 =
        r235Embed (r240Den d n)*((r240Powers (ffFoilAdjacentCoord b) n).1 +
          (r240Powers (ffFoilAdjacentCoord b) n).1) ∧
      ∃ w t : TreeZ, (r240Trace a d n).2*w + d*t = 𝟙 := by
  obtain ⟨a, d, h, hc, hd⟩ := cr1aef_trace_data b
  exact ⟨a, d, hc, hd, (r240_trace_embedding _ (cr1aef_unit b) a d h n).1,
    r240_trace_bezout a d hc n⟩

/-- No positive power of the actual adjacent foil rotation returns to first coordinate one. -/
theorem cr1aef_no_positive_return (b n : TreeN) :
    (r240Powers (ffFoilAdjacentCoord b) (TreeN.succ n)).1 ≠ 𝟙 := by
  obtain ⟨a, d, h, hc, hd⟩ := cr1aef_trace_data b
  exact r240_positive_power_no_return _ (cr1aef_unit b) a d h hc hd n

end LocalStar.Rootless
