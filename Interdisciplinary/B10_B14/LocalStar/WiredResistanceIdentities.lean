module

public import LocalStar.Census
public import LocalStar.WiredLimit
public import LocalStar.WiredScope

@[expose] public section

/-!
# Regression instances for the wired-tree theory (Lean-checked)

Concrete instances at `b = 1, 2, 4` and depths `n = 0, 1, 2`, the `b = 4` limits
`R_∞ = 1/3`, `g_∞ = 3`, two-port matrices `Λ_1`, the unshorted ray-prefix resistance, and an
independent consistency check between the network recurrence and the closed form.  Every
statement is a theorem checked by the Lean kernel.
-/

open CSR CRing TField TOField FinSum TreeR
open TreeN (PathLT PathLE succ)

namespace LocalStar.WiredResistanceIdentities

open LocalStar.Wired

/-- Intrinsic counts used below. -/
def five : TreeN := succ four
def sixteen : TreeN := four * four

theorem h01 : PathLT TreeN.zero TreeN.one := TreeN.zero_lt_succ TreeN.zero
theorem h02 : PathLT TreeN.zero TreeN.two := TreeN.zero_lt_succ TreeN.one
theorem h12 : PathLT TreeN.one TreeN.two := TreeN.lt_succ_self TreeN.one
theorem h04 : PathLT TreeN.zero four := TreeN.zero_lt_succ three
theorem h14 : PathLT TreeN.one four :=
  TreeN.PathLT.succ_lt UnitChild.only UnitChild.only (TreeN.zero_lt_succ TreeN.two)

/-! ## Depth zero and terminal distinctness -/

theorem test_R0 (b : TreeN) : wiredR b TreeN.zero = 𝟘 := wiredR_zero

theorem test_depth0_one_terminal : wire (b := four) TreeN.zero Word.root = Node.counter :=
  wire_root_zero

theorem test_depth1_two_terminals : wire (b := four) TreeN.one Word.root ≠ Node.counter :=
  wire_root_ne_counter h01

/-! ## `b = 1` -/

theorem test_b1_n1 : wiredR TreeN.one TreeN.one = 𝟙 := by
  rw [wiredR_one, natCast_one]

theorem test_b1_n2 : wiredR TreeN.one TreeN.two = 𝟙 + 𝟙 := by
  rw [wiredR_one]
  show 𝟙 + (𝟙 + 𝟘) = 𝟙 + 𝟙
  rw [add_zero]

theorem test_b1_unbounded : ∀ M : QStar, ∃ n : TreeN, M < wiredR TreeN.one n :=
  wiredR_one_unbounded

/-- At `b = 1`, depth `1`: `Λ_1 = 1 · [[1,−1],[−1,1]]`. -/
theorem test_b1_dtn : Wired.dtnMat TreeN.one TreeN.zero Port.root Port.wired = -𝟙 := by
  rw [Wired.dtnMat_eq h01]
  show -inv (wiredR TreeN.one TreeN.one) = -𝟙
  rw [test_b1_n1, inv_one]

/-! ## `b = 2` -/

theorem test_b2_n1 : wiredR TreeN.two TreeN.one * natCast TreeN.two = 𝟙 := by
  rw [show TreeN.one = succ TreeN.zero from rfl, wiredR_succ h02 TreeN.zero, wiredR_zero, add_zero, one_mul,
    binv_mul_natCast h02]

theorem test_b2_n2 : wiredR TreeN.two TreeN.two * natCast four = natCast three := by
  rw [wiredR_succ h02 TreeN.one, show TreeN.one = succ TreeN.zero from rfl,
    wiredR_succ h02 TreeN.zero, wiredR_zero, add_zero, one_mul]
  show (𝟙 + binv TreeN.two) * binv TreeN.two * natCast (TreeN.two * TreeN.two) = _
  rw [natCast_mul, mul_assoc, ← mul_assoc (binv TreeN.two), binv_mul_natCast h02, one_mul,
    right_distrib, one_mul, binv_mul_natCast h02]
  show _ = 𝟙 + natCast TreeN.two
  rw [add_comm]

theorem test_b2_Rinf : Rinf TreeN.two = 𝟙 := by
  unfold Rinf bm1
  show inv (𝟙 + natCast TreeN.one + -𝟙) = 𝟙
  rw [add_comm, ← add_assoc, neg_add_cancel, zero_add, natCast_one, inv_one]

/-! ## `b = 4` -/

theorem test_b4_n1 : wiredR four TreeN.one * natCast four = 𝟙 := by
  rw [show TreeN.one = succ TreeN.zero from rfl, wiredR_succ h04 TreeN.zero, wiredR_zero, add_zero, one_mul,
    binv_mul_natCast h04]

theorem test_b4_n2 : wiredR four TreeN.two * natCast sixteen = natCast five := by
  rw [wiredR_succ h04 TreeN.one, show TreeN.one = succ TreeN.zero from rfl,
    wiredR_succ h04 TreeN.zero, wiredR_zero, add_zero, one_mul]
  unfold sixteen
  rw [natCast_mul, mul_assoc, ← mul_assoc (binv four), binv_mul_natCast h04, one_mul,
    right_distrib, one_mul, binv_mul_natCast h04]
  show _ = 𝟙 + natCast four
  rw [add_comm]

theorem bm1_four : bm1 four = natCast three := by
  unfold bm1
  show 𝟙 + natCast three + -𝟙 = natCast three
  rw [add_comm, ← add_assoc, neg_add_cancel, zero_add]

/-- **`R_∞ = 1/3` at `b = 4`.** -/
theorem test_b4_Rinf : Rinf four = inv (natCast three) := by
  unfold Rinf
  rw [bm1_four]

theorem test_b4_Rinf_mul : Rinf four * natCast three = 𝟙 := by
  rw [test_b4_Rinf]
  exact inv_mul_cancel' (natCast_ne_zero_of_pos (TreeN.zero_lt_succ TreeN.two))

/-- **`g_∞ = 3` at `b = 4`.** -/
theorem test_b4_Ginf : Ginf four = natCast three := bm1_four

/-- The real limits at `b = 4`, in `TreeRStar`. -/
theorem test_b4_R_limit : (mkR (wiredRSeq h14) : TreeRStar) = ofQ (inv (natCast three)) := by
  rw [wiredR_class h14, test_b4_Rinf]

theorem test_b4_G_limit : (mkR (wiredGSeq h14) : TreeRStar) = ofQ (natCast three) := by
  rw [wiredG_class h14, test_b4_Ginf]

theorem test_b4_dtnInf : dtnInf four = twoPort (natCast three) := by
  unfold dtnInf
  rw [test_b4_Ginf]

theorem test_b4_dtn_converges :
    MatConvergesTo (fun n p q => ofQ (Wired.dtnMat four n p q))
      (fun p q => ofQ (twoPort (natCast three) p q)) := by
  rw [← test_b4_dtnInf]
  exact dtnMat_converges h14

/-- `g_1 = 4` at `b = 4`, so `Λ_1 = 4 [[1,−1],[−1,1]]`. -/
theorem test_b4_g1 : wiredG four TreeN.zero = natCast four := by
  unfold wiredG
  rw [wiredR_succ h04 TreeN.zero, wiredR_zero, add_zero, one_mul]
  unfold binv
  exact inv_inv' (natCast_ne_zero_of_pos h04)

theorem test_b4_dtn1 : Wired.dtnMat four TreeN.zero Port.root Port.root = natCast four ∧
    Wired.dtnMat four TreeN.zero Port.root Port.wired = -natCast four := by
  rw [Wired.dtnMat_eq h04, Wired.dtnMat_eq h04, test_b4_g1]
  exact ⟨rfl, rfl⟩

/-- Independent consistency check at `b = 4`, `n = 2`: the network recurrence value
`R_2 = 5/16` agrees with the closed form `(1 − 1/16)/3`: `R_2 · 3 · 16 = 15`. -/
theorem test_b4_consistency :
    wiredR four TreeN.two * natCast three * natCast sixteen = natCast (five * three) := by
  rw [mul_right_comm, test_b4_n2, natCast_mul]

theorem test_b4_closed_form_value :
    (𝟙 + -pw (binv four) TreeN.two) * natCast sixteen = natCast (five * three) := by
  rw [← wiredR_mul_bm1 h04, bm1_four]
  exact test_b4_consistency

/-! ## Unshorted ray prefix -/

theorem test_path_b2_n2 :
    pathPot (α := Child TreeN.two) TreeN.two Word.root = 𝟙 + 𝟙 := by
  rw [path_resistance (pathPot_exp (firstRay h02) TreeN.two)]
  show 𝟙 + (𝟙 + 𝟘) = 𝟙 + 𝟙
  rw [add_zero]

theorem test_ray_distinct_b4 :
    Ray.prefixAt (firstRay h04) TreeN.one ≠ Ray.prefixAt (firstRay h04) TreeN.two :=
  firstRay_prefix_ne h04 (fun e => nomatch e)

theorem test_wired_vs_path_b4 :
    ∃ n : TreeN, ∀ U : Word (Child four) → QStar, IsPathExperiment (firstRay h04) n 𝟙 U →
      ∀ m : TreeN, wiredR four m < U Word.root :=
  wired_ne_unshorted h14 (firstRay h04)

end LocalStar.WiredResistanceIdentities
end
