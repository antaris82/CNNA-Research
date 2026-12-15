import Phase3_0212.C109Clock
-- CL-109 (claim fb38b75102774816984d44a31b4065e0): accepted candidate C109Main.lean, body verbatim, intra-candidate imports renamed to Phase3_0212; integrated as native module Phase3_0212.C109Main.

/-!
# CL-109 (Paper E, EW-PH4), part C binding: the actual doubled clock

Binds the generic doubled clock (`c109_generic_clock`) to the actual adjacent foil rotation:
the doubled tick is `Q = q·q` with `q = ffFoilAdjacentCoord b`; `2n` actual ticks are `n` doubled
ticks (`c109_dbl_powers`); the uncrossed test is the rational inequality `2 r² > 1` on the actual
rational trace (`c109Uncrossed`), whose sign is the sign of `x² − y²` (part B).

`c109_doubled_clock`: for every arity `P = b + 2 ≥ 2` there is a first failure index `k + 1 ≤ P`
of the rational test; the actual chart axis after `2(k+1)` actual ticks, fed and protected,
stores a left (wrong) register energy `≤ D` and a right register energy `≥ 1 − D`, where
`D = 1 − C² ≤ 16/P²` (`c109_rational_bounds`).
-/

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "F" => TreeR QStar
local notation "E" => omegaHaarCompletion_energy

/-- `2n`. -/
def c109Dbl : TreeN → TreeN
  | [] => []
  | _ :: n => s (s (c109Dbl n))

/-- The actual doubled foil tick. -/
def c109Q (b : TreeN) : r173RotationCoord :=
  r173RotationMul (ffFoilAdjacentCoord b) (ffFoilAdjacentCoord b)

/-- Rational trace value after `2n` actual ticks. -/
def c109Rho (b n : TreeN) : QStar := (c109Trace (c109FirstCoord b) (c109Dbl n)).1

/-- Rational uncrossed test `2 r² > 1` (the actual read is strictly closer to the axis than to
the mirror). -/
def c109Uncrossed (b n : TreeN) : Prop := 𝟙 < (c109Rho b n + c109Rho b n) * c109Rho b n

/-- Half-step threshold `4λ(1−λ) = (1 − C)/2` (`= sin²(2 arcsin √λ) ≤ 4 arcsin²√λ`). -/
def c109H (b : TreeN) : QStar := ((𝟙+𝟙)*(𝟙+𝟙))*(ffGapAdjacent b*(𝟙 + -ffGapAdjacent b))

theorem c109_dbl_powers (b n : TreeN) :
    r240Powers (ffFoilAdjacentCoord b) (c109Dbl n) = r240Powers (c109Q b) n := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    cases d
    change r173RotationMul (ffFoilAdjacentCoord b) (r173RotationMul (ffFoilAdjacentCoord b)
      (r240Powers (ffFoilAdjacentCoord b) (c109Dbl n))) = r173RotationMul (c109Q b) (r240Powers (c109Q b) n)
    rw [← r173Rotation_mul_assoc, ih]
    rfl

theorem c109_coord_second_nonneg (b : TreeN) (c : Child (r248Arity b)) :
    (𝟘 : F) ≤ (ffFoilAdjacentCoord b).2 := by
  have h := p3cy_adjacent_angle_strict b c
  change (𝟘 : QStar) < ffGapAdjacent b ∧ ffGapAdjacent b < 𝟙 at h
  have hl : (𝟘 : F) ≤ ofQ (ffGapAdjacent b) := by
    rw [← ofQ_zero]; exact ofQ_le_ofQ (TOField.le_of_lt h.1)
  have hm : (𝟘 : F) ≤ 𝟙 + -ofQ (ffGapAdjacent b) := by
    rw [← ofQ_one, ← ofQ_neg, ← ofQ_add, ← ofQ_zero]
    apply ofQ_le_ofQ
    exact TOField.sub_nonneg_of_le (TOField.le_of_lt h.2)
  change (𝟘 : F) ≤ omegaRealTwo*(ffFoilAdjacentNormalizer b*((𝟙 + -ofQ (ffGapAdjacent b))*ofQ (ffGapAdjacent b)))
  unfold ffFoilAdjacentNormalizer
  exact c109_mul_nonneg omegaRealTwo_nonneg (c109_mul_nonneg (r84C_sqrtR_nonneg _) (c109_mul_nonneg hm hl))

private theorem c109_Q1_poly (u v : F) (h : v*v = 𝟙 + -(u*u)) : u*u + -(v*v) = (u+u)*u + -𝟙 := by
  rw [h]
  have hc : polyCheck (PE.var o*PE.var o + -(PE.one + -(PE.var o*PE.var o)))
      ((PE.var o + PE.var o)*PE.var o + -PE.one) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [u]) hc

private theorem c109_Q2_poly (u v : F) : -(v*u + u*v) = (v + v)*(-u) := by
  have hc : polyCheck (-(PE.var (s o)*PE.var o + PE.var o*PE.var (s o)))
      ((PE.var (s o) + PE.var (s o))*(-PE.var o)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [u,v]) hc

theorem c109_Q_data (b : TreeN) (c : Child (r248Arity b)) :
    (c109Q b).1 = ofQ (c109C b) ∧ (𝟘 : F) ≤ -(c109Q b).2 ∧ r173RotationUnit (c109Q b) ∧
      (c109Q b).2 * (c109Q b).2 = ofQ (c109D b) := by
  have hq := c109_coord_unit b c
  have hu : r173RotationUnit (c109Q b) := r173Rotation_mul_unit _ _ hq hq
  have hq' : (ffFoilAdjacentCoord b).1*(ffFoilAdjacentCoord b).1 +
      (ffFoilAdjacentCoord b).2*(ffFoilAdjacentCoord b).2 = 𝟙 := hq
  have hq2 : (ffFoilAdjacentCoord b).2*(ffFoilAdjacentCoord b).2 =
      𝟙 + -((ffFoilAdjacentCoord b).1*(ffFoilAdjacentCoord b).1) := by
    rw [← hq', c109_add_neg_cancel_left]
  have h1 : (c109Q b).1 = ofQ (c109C b) := by
    change (ffFoilAdjacentCoord b).1*(ffFoilAdjacentCoord b).1 +
      -((ffFoilAdjacentCoord b).2*(ffFoilAdjacentCoord b).2) = _
    rw [c109_Q1_poly _ _ hq2]
    unfold c109C
    rw [ofQ_add, ofQ_mul, ofQ_add, ofQ_neg, ofQ_one, ← c109_coord_first]
  refine ⟨h1, ?_, hu, ?_⟩
  · change (𝟘 : F) ≤ -((ffFoilAdjacentCoord b).2*(ffFoilAdjacentCoord b).1 +
      (ffFoilAdjacentCoord b).1*(ffFoilAdjacentCoord b).2)
    rw [c109_Q2_poly, c109_coord_first, ← ofQ_neg]
    have hs := c109_coord_second_nonneg b c
    have ha : (𝟘 : F) ≤ ofQ (-c109FirstCoord b) := by
      rw [← ofQ_zero]; exact ofQ_le_ofQ (c109_rational_bounds b).2.1
    exact c109_mul_nonneg (c109_add_nonneg hs hs) ha
  · have hu' : (c109Q b).1*(c109Q b).1 + (c109Q b).2*(c109Q b).2 = 𝟙 := hu
    rw [← c109_add_neg_cancel_left ((c109Q b).1*(c109Q b).1) ((c109Q b).2*(c109Q b).2), hu', h1]
    unfold c109D
    rw [ofQ_add, ofQ_one, ofQ_neg, ofQ_mul]

private theorem c109_sq_split (p σ : F) : (p*(-σ))*(p*(-σ)) = (p*p)*(σ*σ) := by
  have hc : polyCheck ((PE.var o*(-PE.var (s o)))*(PE.var o*(-PE.var (s o))))
      ((PE.var o*PE.var o)*(PE.var (s o)*PE.var (s o))) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [p,σ]) hc

private theorem c109_diff_sq (X : F) : (X + -𝟙)*(X + 𝟙) = X*X + -𝟙 := by
  have hc : polyCheck ((PE.var o + -PE.one)*(PE.var o + PE.one)) (PE.var o*PE.var o + -PE.one) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [X]) hc

/-- `P·(−σ) > 1`: the doubled tick sweeps more than `1/P` per step. -/
theorem c109_sweep (b : TreeN) (c : Child (r248Arity b)) :
    𝟙 < ofQ (natCast (r248Arity b)) * -(c109Q b).2 := by
  obtain ⟨_, hσ, _, hσσ⟩ := c109_Q_data b c
  have hp : (𝟘 : F) ≤ ofQ (natCast (K := QStar) (r248Arity b)) := by
    rw [← ofQ_zero]; exact ofQ_le_ofQ (natCast_nonneg _)
  have hX : (𝟘 : F) ≤ ofQ (natCast (r248Arity b)) * -(c109Q b).2 := c109_mul_nonneg hp hσ
  have hXX : (𝟙 : F) < (ofQ (natCast (r248Arity b)) * -(c109Q b).2) * (ofQ (natCast (r248Arity b)) * -(c109Q b).2) := by
    rw [c109_sq_split, hσσ, ← ofQ_mul, ← ofQ_mul, ← ofQ_one]
    exact ofQ_lt_ofQ (c109_rational_bounds b).2.2.1
  have hpos : (𝟘 : F) < (ofQ (natCast (r248Arity b)) * -(c109Q b).2 + -𝟙) *
      (ofQ (natCast (r248Arity b)) * -(c109Q b).2 + 𝟙) := by
    rw [c109_diff_sq]
    have h1 := TreeR.add_lt_add_right (-𝟙) hXX
    rwa [add_neg_cancel] at h1
  have hX1 : (𝟘 : F) < ofQ (natCast (r248Arity b)) * -(c109Q b).2 + 𝟙 := by
    have h1 := TreeR.add_le_add_right (𝟙 : F) hX
    rw [zero_add] at h1
    exact TreeR.lt_of_lt_of_le TreeR.zero_lt_one h1
  have h2 := c109_pos_of_mul_pos hX1 hpos
  have h3 := TreeR.add_lt_add_right (𝟙 : F) h2
  rwa [zero_add, add_assoc, neg_add_cancel, add_zero] at h3

theorem c109_test_sign (b : TreeN) (c : Child (r248Arity b)) (n : TreeN) :
    (c109Uncrossed b n → (𝟘 : F) <
      (r240Powers (c109Q b) n).1*(r240Powers (c109Q b) n).1 + -((r240Powers (c109Q b) n).2*(r240Powers (c109Q b) n).2)) ∧
    (¬ c109Uncrossed b n →
      (r240Powers (c109Q b) n).1*(r240Powers (c109Q b) n).1 + -((r240Powers (c109Q b) n).2*(r240Powers (c109Q b) n).2) < 𝟘) := by
  obtain ⟨h1, h2⟩ := c109_mirror_defect_rational b c (c109Dbl n)
  rw [c109_dbl_powers] at h1
  rw [h1]
  constructor
  · intro ht
    rw [← ofQ_zero]
    apply ofQ_lt_ofQ
    have h3 := TOField.add_lt_add_right (-𝟙) ht
    rwa [add_neg_cancel] at h3
  · intro ht
    rw [← ofQ_zero]
    apply ofQ_lt_ofQ
    apply TOField.lt_of_le_of_ne _ h2
    have h3 := TOField.add_le_add_right (-𝟙) (TOField.le_of_not_lt ht)
    rwa [add_neg_cancel] at h3

/-- **Actual doubled clock (CL-109 part C).** -/
theorem c109_doubled_clock (g : FFLateralSite) (h : g.arity = o) (b f m : TreeN)
    (c : Child (r248Arity b)) :
    ∃ k, TreeN.PathLE (s k) (r248Arity b) ∧ c109All (c109Uncrossed b) k ∧
      ¬ c109Uncrossed b (s k) ∧
      let p := ffFoilFeederAnchor g
      let z := r240Powers (ffFoilAdjacentCoord b) (c109Dbl (s k))
      omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (s b) [c]) (c109Dbl (s k))
          (ffFoilAdjacentChart p b c 𝟙 𝟘) = ffFoilAdjacentChart p b c z.1 z.2 ∧
      E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g false) (c109State g b f m c z.1 z.2))
        ≤ ofQ (c109D b) ∧
      ofQ (𝟙 + -c109D b) ≤
        E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g true) (c109State g b f m c z.1 z.2)) ∧
      let z₀ := r240Powers (ffFoilAdjacentCoord b) (c109Dbl k)
      omegaHaarCompletion_responseIterate p (r249Base p b) (r249Deep p b (s b) [c]) (c109Dbl k)
          (ffFoilAdjacentChart p b c 𝟙 𝟘) = ffFoilAdjacentChart p b c z₀.1 z₀.2 ∧
      ¬ (ofQ (c109H b) <
          E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g false) (c109State g b f m c z₀.1 z₀.2)) ∧
        ofQ (c109H b) <
          E p (omegaHaarCompletion_reminimize p (ffDRPRegisterCut g false) (c109State g b f m c z.1 z.2))) := by
  obtain ⟨hQ1, hσ, hu, hσσ⟩ := c109_Q_data b c
  have hc : (𝟘 : F) ≤ (c109Q b).1 := by
    rw [hQ1, ← ofQ_zero]; exact ofQ_le_ofQ (c109_rational_bounds b).1
  have hdec : ∀ n, c109Uncrossed b n ∨ ¬ c109Uncrossed b n := by
    intro n
    cases TOField.lt_or_le 𝟙 ((c109Rho b n + c109Rho b n) * c109Rho b n) with
    | inl h1 => exact Or.inl h1
    | inr h1 => exact Or.inr (TOField.not_lt_of_le h1)
  have h0 : c109Uncrossed b o := by
    change (𝟙 : QStar) < (𝟙 + 𝟙) * 𝟙
    rw [mul_one]
    exact TOField.lt_add_of_pos_right TOField.zero_lt_one
  obtain ⟨k, hk, hA, hnt, hdn, hsq⟩ := c109_generic_clock (c109Q b) hc hσ hu (c109Uncrossed b)
    (fun n => (c109_test_sign b c n).1) (fun n => (c109_test_sign b c n).2) hdec h0 (r248Arity b)
    (c109_sweep b c)
  refine ⟨k, hk, hA, hnt, ?_⟩
  dsimp only
  have hit := ff_foil_adjacent_actual_iterate (ffFoilFeederAnchor g) b c (c109Dbl (s k)) 𝟙 𝟘
  dsimp only at hit
  rw [show ((𝟙 : F),(𝟘 : F)) = r173RotationOne from rfl, r173Rotation_mul_one] at hit
  rw [c109_dbl_powers] at hit ⊢
  obtain ⟨hl, _⟩ := c109_feeder_register_energies g h b f m c
    (r240Powers (c109Q b) (s k)).1 (r240Powers (c109Q b) (s k)).2
  have hcomp := c109_feeder_register_complete g h b f m c
    (r240Powers (c109Q b) (s k)).1 (r240Powers (c109Q b) (s k)).2
  have hunit : (r240Powers (c109Q b) (s k)).1*(r240Powers (c109Q b) (s k)).1 +
      (r240Powers (c109Q b) (s k)).2*(r240Powers (c109Q b) (s k)).2 = 𝟙 := c109_powers_unit _ hu (s k)
  rw [hunit] at hcomp
  have hEL : E (ffFoilFeederAnchor g) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
      (ffDRPRegisterCut g false) (c109State g b f m c (r240Powers (c109Q b) (s k)).1
        (r240Powers (c109Q b) (s k)).2)) ≤ ofQ (c109D b) := by
    rw [hl, ← hσσ]
    have h1 := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos) hsq
    have hh : c109Half * (((c109Q b).2*(c109Q b).2)*(𝟙 + 𝟙)) = (c109Q b).2*(c109Q b).2 := by
      have hc2 : polyCheck (PE.var o*((PE.var (s o)*PE.var (s o))*(PE.one + PE.one)))
          ((PE.var (s o)*PE.var (s o))*(PE.var o + PE.var o)) = true := by decide +kernel
      have e : c109Half * (((c109Q b).2*(c109Q b).2)*(𝟙 + 𝟙)) =
          ((c109Q b).2*(c109Q b).2)*(c109Half + c109Half) :=
        polyCheck_sound (ρ := lookup [c109Half, (c109Q b).2]) hc2
      rw [e, c109_half_double, mul_one]
    rw [hh, mul_comm] at h1
    exact h1
  refine ⟨hit, hEL, ?_, ?_, ?_⟩
  · apply c109_le_of_sub_nonneg
    have hER : E (ffFoilFeederAnchor g) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
        (ffDRPRegisterCut g true) (c109State g b f m c (r240Powers (c109Q b) (s k)).1
          (r240Powers (c109Q b) (s k)).2)) = 𝟙 + -E (ffFoilFeederAnchor g)
        (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
        (ffDRPRegisterCut g false) (c109State g b f m c (r240Powers (c109Q b) (s k)).1
          (r240Powers (c109Q b) (s k)).2)) := by
      have h2 := c109_add_neg_cancel_left
        (E (ffFoilFeederAnchor g) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
          (ffDRPRegisterCut g false) (c109State g b f m c (r240Powers (c109Q b) (s k)).1
            (r240Powers (c109Q b) (s k)).2)))
        (E (ffFoilFeederAnchor g) (omegaHaarCompletion_reminimize (ffFoilFeederAnchor g)
          (ffDRPRegisterCut g true) (c109State g b f m c (r240Powers (c109Q b) (s k)).1
            (r240Powers (c109Q b) (s k)).2)))
      rw [hcomp] at h2
      exact h2.symm
    rw [hER, ofQ_add, ofQ_one, ofQ_neg]
    have hc3 : ∀ u v : F, (𝟙 + -u) + -(𝟙 + -v) = v + -u := by
      intro u v
      have hc4 : polyCheck ((PE.one + -PE.var o) + -(PE.one + -PE.var (s o))) (PE.var (s o) + -PE.var o) = true := by
        decide +kernel
      exact polyCheck_sound (ρ := lookup [u,v]) hc4
    rw [hc3]
    exact c109_sub_nonneg_of_le hEL
  · have hit0 := ff_foil_adjacent_actual_iterate (ffFoilFeederAnchor g) b c (c109Dbl k) 𝟙 𝟘
    dsimp only at hit0
    rw [show ((𝟙 : F),(𝟘 : F)) = r173RotationOne from rfl, r173Rotation_mul_one] at hit0
    exact hit0
  · rw [c109_dbl_powers]
    intro ⟨n1, n2⟩
    obtain ⟨hl0, _⟩ := c109_feeder_register_energies g h b f m c
      (r240Powers (c109Q b) k).1 (r240Powers (c109Q b) k).2
    rw [hl0] at n1
    rw [hl] at n2
    have hI := c109_inv_all (c109Q b) hc hσ hu (c109Uncrossed b) (fun n => (c109_test_sign b c n).1) k hA
    have hd := c109_inv_open (c109Q b) (c109Uncrossed b) (fun n => (c109_test_sign b c n).1) k hI
      (c109_all_last _ k hA)
    have hun := c109_powers_unit _ hu k
    change (r240Powers (c109Q b) k).1*(r240Powers (c109Q b) k).1 +
      (r240Powers (c109Q b) k).2*(r240Powers (c109Q b) k).2 = 𝟙 at hun
    have hcs : (c109Q b).1*(c109Q b).1 + (c109Q b).2*(c109Q b).2 = 𝟙 := hu
    -- threshold conversion: (1+1)·H = 1 − C
    have hHC : ofQ ((𝟙 + 𝟙)*c109H b) = 𝟙 + -(c109Q b).1 := by
      rw [hQ1, ← ofQ_one, ← ofQ_neg, ← ofQ_add]
      congr 1
      unfold c109H c109C c109FirstCoord
      have hc5 : polyCheck ((PE.one + PE.one)*(((PE.one + PE.one)*(PE.one + PE.one))*(PE.var o*(PE.one + -PE.var o))))
          (PE.one + -((((PE.one + PE.one)*PE.var o + -PE.one) + ((PE.one + PE.one)*PE.var o + -PE.one))*
            ((PE.one + PE.one)*PE.var o + -PE.one) + -PE.one)) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [ffGapAdjacent b]) hc5
    have hm : (𝟘 : F) < 𝟙 + -(c109Q b).1 := by
      rw [← hHC, ← ofQ_zero]
      apply ofQ_lt_ofQ
      have hlam := p3cy_adjacent_angle_strict b c
      change (𝟘 : QStar) < ffGapAdjacent b ∧ ffGapAdjacent b < 𝟙 at hlam
      have h1l : (𝟘 : QStar) < 𝟙 + -ffGapAdjacent b := by
        have h3 := TOField.add_lt_add_right (-ffGapAdjacent b) hlam.2
        rwa [add_neg_cancel] at h3
      unfold c109H
      exact TOField.mul_pos c109_two_pos (TOField.mul_pos (TOField.mul_pos c109_two_pos c109_two_pos)
        (TOField.mul_pos hlam.1 h1l))
    have hconv : ∀ u : F, ofQ (c109H b) < u * c109Half → 𝟙 + -(c109Q b).1 < u := by
      intro u hu'
      have h3 := TreeR.mul_lt_mul_of_pos_left (TreeR.lt_trans TreeR.zero_lt_one
        (TreeR.lt_of_le_of_lt (TreeR.le_refl _) (by
          have h4 := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
          rwa [zero_add] at h4))) hu'
      have e1 : (𝟙 + 𝟙 : F) * ofQ (c109H b) = ofQ ((𝟙 + 𝟙)*c109H b) := by
        rw [ofQ_mul, ofQ_add, ofQ_one]
      have e2 : (𝟙 + 𝟙 : F) * (u * c109Half) = u * (c109Half + c109Half) := by
        have hc6 : polyCheck ((PE.one + PE.one)*(PE.var o*PE.var (s o))) (PE.var o*(PE.var (s o) + PE.var (s o))) = true := by
          decide +kernel
        exact polyCheck_sound (ρ := lookup [u, c109Half]) hc6
      rw [e1, e2, c109_half_double, mul_one, hHC] at h3
      exact h3
    exact c109_nearest_generic (c109Q b).1 (c109Q b).2 _ _ hcs hun hd hdn hm ⟨hconv _ n1, hconv _ n2⟩

end LocalStar.Rootless
