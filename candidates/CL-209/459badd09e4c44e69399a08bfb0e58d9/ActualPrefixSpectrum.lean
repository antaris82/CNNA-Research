import GGlobalClockDraft
import Phase3_0204.FoilO6EnergyGaps

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ActualPrefixSpectrum
open Energy FTree Ground PolyId PaperG.Dynamics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "Q" => QStar
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair

def curvature (r : Q) (m : TreeN) : Q := inv (natCast m) * (r+r)

def quadratic (a c x : Q) : Q := a*x + -(c*(x*x))

def relativeLevel (r : Q) (m j : TreeN) : Q := quadratic (r+r) (curvature r m) (natCast j)

def residual (r ω : Q) (m j : TreeN) : Q := relativeLevel r m j + -(ω * natCast j)

def bandFits (x ε : Q) : Prop := -ε ≤ x ∧ x ≤ ε

private theorem next_count (j : TreeN) : ffO6LadderCount (s j) = 𝟙 + ffO6LadderCount j := by
  change ofQ ((𝟙 : Q) + natCast j) = _
  rw [ofQ_add, ofQ_one]
  rfl

private theorem factor_gap (i r j : Q) :
    i * (((𝟙+j)+(𝟙+j))+(j+j)) * r = i*(r+r)*(𝟙+(j+j)) := by
  let I := PE.var o
  let R := PE.var TreeN.one
  let J := PE.var (s TreeN.one)
  let U := PE.one
  exact polyCheck_sound (ρ := lookup [i,r,j])
    (e₁ := I * (((U+J)+(U+J))+(J+J)) * R)
    (e₂ := I*(R+R)*(U+(J+J))) (by decide +kernel)

theorem gap_closed (r : Q) (m j : TreeN) (hm : TreeN.PathLT o m) :
    ffO6TaperGap (ofQ r) m j =
      ofQ ((r+r) + -(curvature r m * (𝟙 + (natCast j + natCast j)))) := by
  rw [ff_o6_taper_gap_formula _ _ _ hm, next_count]
  unfold ffO6WindowReciprocal ffO6LadderCount curvature
  simp only [← ofQ_one, ← ofQ_add, ← ofQ_mul, ← ofQ_neg]
  rw [factor_gap]

private theorem quadratic_step (a c x : Q) :
    quadratic a c (𝟙+x) = quadratic a c x + (a + -(c*(𝟙+(x+x)))) := by
  let A := PE.var o
  let C := PE.var TreeN.one
  let X := PE.var (s TreeN.one)
  let U := PE.one
  exact polyCheck_sound (ρ := lookup [a,c,x])
    (e₁ := A*(U+X) + PE.neg (C*((U+X)*(U+X))))
    (e₂ := (A*X + PE.neg (C*(X*X))) + (A+PE.neg (C*(U+(X+X))))) (by decide +kernel)

theorem level_closed (r : Q) (m j : TreeN) (hm : TreeN.PathLT o m) :
    ffO6TaperLevel (ofQ r) m j = ofQ (r + relativeLevel r m j) := by
  induction j with
  | nil =>
      change ffO6TaperGain (ofQ r) m o = _
      rw [ff_o6_taper_gain_first _ _ hm]
      change ofQ r = ofQ (r + quadratic (r+r) (curvature r m) 𝟘)
      rw [quadratic, mul_zero, mul_zero, mul_zero, neg_zero, add_zero, add_zero]
  | cons c j ih =>
      cases c
      have hnext : ffO6TaperLevel (ofQ r) m (s j) =
          ffO6TaperLevel (ofQ r) m j + ffO6TaperGap (ofQ r) m j := by
        unfold ffO6TaperGap
        rw [← add_assoc, add_comm (ffO6TaperLevel (ofQ r) m j), add_assoc, add_neg_cancel, add_zero]
      change ffO6TaperLevel (ofQ r) m (s j) = ofQ (r + relativeLevel r m (s j))
      rw [hnext, ih, gap_closed r m j hm, ← ofQ_add]
      unfold relativeLevel
      change ofQ ((r + quadratic (r+r) (curvature r m) (natCast j)) +
          ((r+r) + -(curvature r m * (𝟙 + (natCast j + natCast j))))) =
          ofQ (r + quadratic (r+r) (curvature r m) (𝟙 + natCast j))
      rw [quadratic_step, add_assoc]

private theorem next_difference (a c x y : Q) :
    quadratic a c (x+y) + -quadratic a c x = a*y + -(c*(y*((x+x)+y))) := by
  let A := PE.var o
  let C := PE.var TreeN.one
  let X := PE.var (s TreeN.one)
  let Y := PE.var (s (s TreeN.one))
  exact polyCheck_sound (ρ := lookup [a,c,x,y])
    (e₁ := (A*(X+Y)+PE.neg (C*((X+Y)*(X+Y)))) +
      PE.neg (A*X+PE.neg (C*(X*X))))
    (e₂ := A*Y+PE.neg (C*(Y*((X+X)+Y)))) (by decide +kernel)

theorem offset_defect_formula (r : Q) (m j k : TreeN) :
    relativeLevel r m (j+k) + -relativeLevel r m j =
      (r+r)*natCast k + -(curvature r m*(natCast k*((natCast j+natCast j)+natCast k))) := by
  unfold relativeLevel
  rw [natCast_add, next_difference]

private theorem cancellation_two (a c ω x : Q) :
    ((quadratic a c x + -(ω*x)) + (quadratic a c x + -(ω*x))) +
      -(quadratic a c (x+x) + -(ω*(x+x))) = (c+c)*(x*x) := by
  let A := PE.var o
  let C := PE.var TreeN.one
  let W := PE.var (s TreeN.one)
  let X := PE.var (s (s TreeN.one))
  let p := A*X+PE.neg (C*(X*X))+PE.neg (W*X)
  let q := A*(X+X)+PE.neg (C*((X+X)*(X+X)))+PE.neg (W*(X+X))
  exact polyCheck_sound (ρ := lookup [a,c,ω,x])
    (e₁ := (p+p)+PE.neg q) (e₂ := (C+C)*(X*X)) (by decide +kernel)

theorem two_mode_error_floor (r ω ε : Q) (m j : TreeN)
    (hmid : bandFits (residual r ω m j) ε)
    (hend : bandFits (residual r ω m (j+j)) ε) :
    (curvature r m + curvature r m) * (natCast j * natCast j) ≤ (ε+ε)+ε := by
  have hn := TOField.neg_le_neg hend.1
  rw [neg_neg] at hn
  have ht := TOField.add_le_add (TOField.add_le_add hmid.2 hmid.2) hn
  unfold residual relativeLevel at ht
  rw [natCast_add, cancellation_two] at ht
  exact ht

private def four : Q := (𝟙+𝟙)+(𝟙+𝟙)

private theorem four_pos : 𝟘 < four := by
  have ht : (𝟘 : Q) < 𝟙+𝟙 := TOField.lt_of_lt_of_le TOField.zero_lt_one
    (TOField.le_add_of_nonneg_right TOField.zero_le_one)
  exact TOField.lt_of_lt_of_le ht (TOField.le_add_of_nonneg_right (TOField.le_of_lt ht))

private theorem square_nonneg (x : Q) : 𝟘 ≤ x*x := by
  rcases TOField.nonneg_total x with h | h
  · have h₀ := TOField.zero_le_of_nonneg h
    exact TOField.mul_nonneg h₀ h₀
  · have h₀ := TOField.zero_le_of_nonneg h
    have hh := TOField.mul_nonneg h₀ h₀
    rwa [neg_mul_neg] at hh

private theorem square_identity (k j : Q) :
    k*k + -(four*(j*(k+-j))) = (k + -(j+j))*(k + -(j+j)) := by
  let K := PE.var o
  let J := PE.var TreeN.one
  let U := PE.one+PE.one
  exact polyCheck_sound (ρ := lookup [k,j])
    (e₁ := K*K + PE.neg ((U+U)*(J*(K+PE.neg J))))
    (e₂ := (K+PE.neg (J+J))*(K+PE.neg (J+J))) (by decide +kernel)

private theorem parabola_bound (k j : Q) : j*(k+-j) ≤ (k*k)*inv four := by
  have h : four*(j*(k+-j)) ≤ k*k := by
    change TOField.Nonneg (k*k + -(four*(j*(k+-j))))
    rw [square_identity]
    exact TOField.nonneg_of_zero_le (square_nonneg _)
  have hh := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt (TOField.inv_pos four_pos)) h
  rw [← mul_assoc, inv_mul_cancel' (TOField.ne_of_lt four_pos).symm, one_mul, mul_comm (inv four)] at hh
  exact hh

def endpointRate (r : Q) (m k : TreeN) : Q := (r+r) + -(curvature r m * natCast k)

def prefixTolerance (r : Q) (m k : TreeN) : Q :=
    curvature r m * ((natCast k*natCast k)*inv four)

private theorem endpoint_residual (a c k j : Q) :
    quadratic a c j + -((a+ -(c*k))*j) = c*(j*(k+-j)) := by
  let A := PE.var o
  let C := PE.var TreeN.one
  let K := PE.var (s TreeN.one)
  let J := PE.var (s (s TreeN.one))
  exact polyCheck_sound (ρ := lookup [a,c,k,j])
    (e₁ := (A*J+PE.neg (C*(J*J))) + PE.neg ((A+PE.neg (C*K))*J))
    (e₂ := C*(J*(K+PE.neg J))) (by decide +kernel)

private theorem curvature_nonneg (r : Q) (m : TreeN) (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) :
    𝟘 ≤ curvature r m := by
  have h := TOField.add_le_add hr hr
  rw [zero_add] at h
  exact TOField.mul_nonneg (TOField.le_of_lt (TOField.inv_pos (TOField.natCast_pos hm))) h

theorem endpoint_rate_nonneg (r : Q) (m k : TreeN) (hr : 𝟘 ≤ r)
    (hm : TreeN.PathLT o m) (hk : TreeN.PathLE k m) : 𝟘 ≤ endpointRate r m k := by
  have hr₂ := TOField.add_le_add hr hr
  rw [zero_add] at hr₂
  have hc := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt
    (TOField.inv_pos (TOField.natCast_pos (K := Q) hm))) (TOField.natCast_le hk)
  rw [inv_mul_cancel' (TOField.ne_of_lt (TOField.natCast_pos hm)).symm] at hc
  have hd := TOField.mul_le_mul_of_nonneg_right hr₂ hc
  rw [one_mul, mul_right_comm (inv (natCast m)) (natCast k) (r+r)] at hd
  exact TOField.zero_le_of_nonneg hd

theorem endpoint_rate_window (r : Q) (m k j : TreeN) (hr : 𝟘 ≤ r)
    (hm : TreeN.PathLT o m) (hj : TreeN.PathLE j k) :
    bandFits (residual r (endpointRate r m k) m j) (prefixTolerance r m k) := by
  have hc := curvature_nonneg r m hr hm
  let j₀ : Q := natCast j
  let k₀ : Q := natCast k
  have hdiff : 𝟘 ≤ k₀ + -j₀ := TOField.zero_le_of_nonneg (TOField.natCast_le hj)
  have hpos := TOField.mul_nonneg hc (TOField.mul_nonneg (TOField.natCast_nonneg j) hdiff)
  have hle := TOField.mul_le_mul_of_nonneg_left hc (parabola_bound k₀ j₀)
  unfold residual relativeLevel endpointRate prefixTolerance
  rw [endpoint_residual]
  change -(curvature r m * (k₀*k₀*inv four)) ≤ _ ∧ _ ≤ _
  refine ⟨?_,hle⟩
  have he := TOField.le_trans hpos hle
  have hn := TOField.neg_le_neg he
  rw [neg_zero] at hn
  exact TOField.le_trans hn hpos

theorem offset_defect_bound (r : Q) (m j k K : TreeN) (hr : 𝟘 ≤ r)
    (hm : TreeN.PathLT o m) (hK : TreeN.PathLE (j+k) K) :
    (r+r)*natCast k + -(relativeLevel r m (j+k) + -relativeLevel r m j) ≤
      curvature r m * (natCast k * (natCast K + natCast K)) := by
  rw [offset_defect_formula, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
  have h := TOField.natCast_le (K := Q) hK
  rw [natCast_add] at h
  have hj := TOField.natCast_le (K := Q) (TreeN.le_trans (TreeN.le_add j k) hK)
  have he := TOField.add_le_add hj h
  rw [← add_assoc] at he
  exact TOField.mul_le_mul_of_nonneg_left (curvature_nonneg r m hr hm)
    (TOField.mul_le_mul_of_nonneg_left (TOField.natCast_nonneg k) he)

def actualTaperRead (p : N) (g : FFLateralSite) (r : Q) (m j : TreeN) : F :=
    B p (ffLateralOut p g j) (ffO6SymmetricEnergy p g (ffO6TaperWeight (ofQ r) m) m (ffLateralOut p g j))

def actualCountRead (p : N) (g : FFLateralSite) (ω : Q) (n j : TreeN) : F :=
    B p (ffLateralOut p g j) (r181AlgebraRep p
      (r181AlgebraScale p (ofQ ω) (clockCut p g n)) (ffLateralOut p g j))

private theorem actual_taper (p : N) (g : FFLateralSite) (r : Q) (m j : TreeN) (hr : 𝟘 ≤ r)
    (hm : TreeN.PathLT o m) (hj : TreeN.PathLE j m) :
    actualTaperRead p g r m j = ofQ (r + relativeLevel r m j) := by
  unfold actualTaperRead
  rw [ff_o6_taper_energy_level p g _ (ofQ_le_ofQ hr) m j hj,
    omegaHaarCompletion_pair_scale_right, ff_o6_lateral_unit, mul_one, level_closed r m j hm]

private theorem actual_count (p : N) (g : FFLateralSite) (ω : Q) (n j : TreeN)
    (hj : TreeN.PathLT j n) :
    actualCountRead p g ω n j = ofQ (ω*natCast j) := by
  unfold actualCountRead
  rw [r181AlgebraScale_rep, (clockCut_mode p g n j).2 hj, omegaHaarCompletion_scale_mul,
    omegaHaarCompletion_pair_scale_right, ff_o6_lateral_unit, mul_one, ffO6LadderCount, ofQ_mul]

def actualResidual (p : N) (g : FFLateralSite) (r ω : Q) (m n j : TreeN) : F :=
  (actualTaperRead p g r m j + -actualTaperRead p g r m o) + -actualCountRead p g ω n j

theorem actual_residual (p : N) (g : FFLateralSite) (r ω : Q) (m n j : TreeN) (hr : 𝟘 ≤ r)
    (hm : TreeN.PathLT o m) (hj : TreeN.PathLE j m) (hn : TreeN.PathLT j n) :
    actualResidual p g r ω m n j = ofQ (residual r ω m j) := by
  unfold actualResidual
  rw [actual_taper p g r m j hr hm hj, actual_taper p g r m o hr hm (TreeN.zero_le m),
    actual_count p g ω n j hn, ← ofQ_neg, ← ofQ_add, ← ofQ_neg, ← ofQ_add]
  unfold residual
  have hz : relativeLevel r m o = 𝟘 := by
    change quadratic (r+r) (curvature r m) 𝟘 = _
    rw [quadratic, mul_zero, mul_zero, mul_zero, neg_zero, add_zero]
  rw [hz, add_zero, add_comm r (relativeLevel r m j), add_sub_cancel_right]

theorem actual_even_prefix_error_floor (p : N) (g : FFLateralSite) (r ω ε : Q) (m n j : TreeN)
    (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) (hM : TreeN.PathLE (j+j) m) (hN : TreeN.PathLT (j+j) n)
    (hmid : ofQ (-ε) ≤ actualResidual p g r ω m n j ∧ actualResidual p g r ω m n j ≤ ofQ ε)
    (hend : ofQ (-ε) ≤ actualResidual p g r ω m n (j+j) ∧ actualResidual p g r ω m n (j+j) ≤ ofQ ε) :
    (curvature r m + curvature r m) * (natCast j * natCast j) ≤ (ε+ε)+ε := by
  have hjM := TreeN.le_trans (TreeN.le_add j j) hM
  have hjN := TreeN.lt_of_le_of_lt (TreeN.le_add j j) hN
  rw [actual_residual p g r ω m n j hr hm hjM hjN] at hmid
  rw [actual_residual p g r ω m n (j+j) hr hm hM hN] at hend
  exact two_mode_error_floor r ω ε m j ⟨le_of_ofQ_le hmid.1,le_of_ofQ_le hmid.2⟩
    ⟨le_of_ofQ_le hend.1,le_of_ofQ_le hend.2⟩

theorem actual_window_upper (p : N) (g : FFLateralSite) (r : Q) (m n K j : TreeN)
    (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) (hM : TreeN.PathLE K m) (hN : TreeN.PathLT K n)
    (hj : TreeN.PathLE j K) :
    ofQ (-prefixTolerance r m K) ≤ actualResidual p g r (endpointRate r m K) m n j ∧
      actualResidual p g r (endpointRate r m K) m n j ≤ ofQ (prefixTolerance r m K) := by
  rw [actual_residual p g r _ m n j hr hm (TreeN.le_trans hj hM) (TreeN.lt_of_le_of_lt hj hN)]
  have he := endpoint_rate_window r m K j hr hm hj
  exact ⟨ofQ_le_ofQ he.1,ofQ_le_ofQ he.2⟩
private theorem double_width_id (iv r j : Q) :
    (iv*(r+r)+iv*(r+r))*(j*j) = (iv*r)*((j+j)*(j+j)) := by
  let I := PE.var o
  let R := PE.var TreeN.one
  let J := PE.var (s TreeN.one)
  exact polyCheck_sound (ρ := lookup [iv,r,j])
    (e₁ := (I*(R+R)+I*(R+R))*(J*J))
    (e₂ := (I*R)*((J+J)*(J+J))) (by decide +kernel)

theorem actual_even_width_tolerance (p : N) (g : FFLateralSite) (r ω ε : Q) (m n j : TreeN)
    (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) (hM : TreeN.PathLE (j+j) m) (hN : TreeN.PathLT (j+j) n)
    (hmid : ofQ (-ε) ≤ actualResidual p g r ω m n j ∧ actualResidual p g r ω m n j ≤ ofQ ε)
    (hend : ofQ (-ε) ≤ actualResidual p g r ω m n (j+j) ∧ actualResidual p g r ω m n (j+j) ≤ ofQ ε) :
    (inv (natCast m)*r) * (natCast (j+j) * natCast (j+j)) ≤ (ε+ε)+ε := by
  rw [natCast_add, ← double_width_id]
  exact actual_even_prefix_error_floor p g r ω ε m n j hr hm hM hN hmid hend

theorem actual_prefix_endpoints (r : Q) (m : TreeN) (hm : TreeN.PathLT o m) :
    relativeLevel r m o = 𝟘 ∧ relativeLevel r m m = 𝟘 := by
  constructor
  · change quadratic (r+r) (curvature r m) 𝟘 = _
    rw [quadratic, mul_zero, mul_zero, mul_zero, neg_zero, add_zero]
  · unfold relativeLevel quadratic curvature
    rw [mul_right_comm (inv (natCast m)) (r+r) (natCast m * natCast m),
      ← mul_assoc (inv (natCast m)) (natCast m),
      inv_mul_cancel' (TOField.ne_of_lt (TOField.natCast_pos hm)).symm,
      one_mul, mul_comm (natCast m), add_neg_cancel]
theorem equal_endpoint_energy_distinct_lowering (p : N) (g : FFLateralSite) (r : Q)
    (j : TreeN) (hr : 𝟘 ≤ r) :
    let m := s j
    let w := ffO6TaperWeight (ofQ r) m
    let U := ffO6WeightedWindow p g w true m
    actualTaperRead p g r m o = ofQ r ∧ actualTaperRead p g r m m = ofQ r ∧
    B p (ffLateralOut p g o) (ffLateralOut p g m) = 𝟘 ∧
    U (ffLateralOut p g o) = omegaHaarCompletion_zero p ∧
    omegaHaarCompletion_energy p (U (ffLateralOut p g m)) = ofQ r := by
  dsimp only
  let m := s j
  let w := ffO6TaperWeight (ofQ r) m
  have hm := TreeN.zero_lt_succ j
  have hj := TreeN.lt_succ_self j
  have hu : ffO6WeightedWindow p g w true m (ffLateralOut p g m) =
      omegaHaarCompletion_scale p (w j) (ffLateralOut p g j) :=
    ff_o6_window_inside p g w true m j hj
  have hw : w j * w j = ofQ r :=
    (ff_o6_taper_weight_square (ofQ r) (ofQ_le_ofQ hr) m j hj).trans (ff_o6_taper_gain_last _ j)
  have he : omegaHaarCompletion_energy p (ffLateralOut p g j) = 𝟙 := by
    rw [← omegaHaarCompletion_pair_self, ff_o6_lateral_unit]
  obtain ⟨hl,hh⟩ := actual_prefix_endpoints r m hm
  refine ⟨?_,?_,?_,ff_o6_window_lower_first p g _ m,?_⟩
  · rw [actual_taper p g r m o hr hm (TreeN.zero_le m), hl, add_zero]
  · rw [actual_taper p g r m m hr hm (TreeN.le_refl m), hh, add_zero]
  · exact (ff_buffer_arm_gram p g.node g.arity g.out).2 o m (TreeN.ne_of_lt hm)
  · change omegaHaarCompletion_energy p (ffO6WeightedWindow p g w true m (ffLateralOut p g m)) = _
    rw [hu, omegaHaarCompletion_energy_scale, hw, he, mul_one]
theorem relative_level_nonneg (r : Q) (m j : TreeN) (hr : 𝟘 ≤ r)
    (hm : TreeN.PathLT o m) (hj : TreeN.PathLE j m) :
    𝟘 ≤ relativeLevel r m j := by
  let c := curvature r m
  have hc : c * natCast m = r+r := by
    unfold c curvature
    rw [mul_right_comm (inv (natCast m)), inv_mul_cancel' (TOField.ne_of_lt
      (TOField.natCast_pos hm)).symm, one_mul]
  have hform : relativeLevel r m j = c*(natCast j*(natCast m + -natCast j)) := by
    unfold relativeLevel quadratic
    rw [← hc]
    let C := PE.var o
    let M := PE.var TreeN.one
    let J := PE.var (s TreeN.one)
    exact polyCheck_sound (ρ := lookup [c,natCast m,natCast j])
      (e₁ := (C*M)*J+PE.neg (C*(J*J))) (e₂ := C*(J*(M+PE.neg J))) (by decide +kernel)
  rw [hform]
  exact TOField.mul_nonneg (curvature_nonneg r m hr hm)
    (TOField.mul_nonneg (TOField.natCast_nonneg j) (TOField.zero_le_of_nonneg (TOField.natCast_le hj)))

theorem actual_window_level_at_least_vacuum (p : N) (g : FFLateralSite) (r : Q) (m j : TreeN)
    (hr : 𝟘 ≤ r) (hm : TreeN.PathLT o m) (hj : TreeN.PathLE j m) :
    ofQ r ≤ actualTaperRead p g r m j := by
  rw [actual_taper p g r m j hr hm hj]
  exact ofQ_le_ofQ (TOField.le_add_of_nonneg_right (relative_level_nonneg r m j hr hm hj))
end LocalStar.Rootless.ActualPrefixSpectrum
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.gap_closed
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.level_closed
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.offset_defect_formula
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.two_mode_error_floor
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.endpoint_rate_nonneg
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.endpoint_rate_window
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.offset_defect_bound
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.actual_residual
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.actual_even_prefix_error_floor
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.actual_window_upper
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.actual_even_width_tolerance
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.actual_prefix_endpoints
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.equal_endpoint_energy_distinct_lowering
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.relative_level_nonneg
#print axioms LocalStar.Rootless.ActualPrefixSpectrum.actual_window_level_at_least_vacuum
