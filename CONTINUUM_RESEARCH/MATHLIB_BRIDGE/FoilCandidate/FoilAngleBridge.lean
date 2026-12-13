import Phase3_0199.GenesisFoilExactComparison
import Bridge.RealEvaluation
import FoilCandidate.FoilClassicalBoundary

open CSR CRing TField TreeR LocalStar.Rootless CNNAComparison
namespace CNNA.FoilClassical

noncomputable section

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Z" => integerValue

private theorem int_zero : Z (𝟘 : TreeZ) = 0 := by
  rw [← TreeZ.ofN_zero,integer_ofN]; change ((0:ℕ):ℝ) = 0; norm_num
private theorem int_one : Z (𝟙 : TreeZ) = 1 := by
  rw [← TreeZ.ofN_one,integer_ofN]
  norm_num [show count TreeN.one = 1 from rfl]

private theorem ei (z : TreeZ) : realValue (r235Embed z) = Z z := by
  change realValue (TreeR.ofQ (TreeQ.ofZ z)) = Z z
  rw [real_ofQ]
  change rationalValue (TreeQ.ofF ⟨z,TreeN.one,TreeN.zero_lt_succ o⟩) = Z z
  rw [rational_ofF]
  simp [fractionValue,show count TreeN.one = 1 from rfl]

private theorem count_succ (n : TreeN) : count (s n) = count n+1 := rfl

private theorem path_succ (n : ℕ) : path (n+1) = s (path n) := rfl

private theorem int_sturm_neg (z : TreeZ) : ffFoilSturmNeg z = true ↔ Z z < 0 := by
  unfold ffFoilSturmNeg
  cases TreeZ.sign z with
  | zero h => change false = true ↔ Z z < 0; rw [h,int_zero]; simp
  | pos n h =>
    change false = true ↔ Z z < 0
    rw [h,integer_ofN,count_succ]
    have hn' : 0 ≤ (count n:ℝ) := by positivity
    simp
    linarith
  | neg n h =>
    change true = true ↔ Z z < 0
    rw [h,integer_neg,integer_ofN,count_succ]
    have hn' : 0 ≤ (count n:ℝ) := by positivity
    simp
    linarith

private theorem eval_pair (A B : TreeZ) (n : ℕ) :
    (Z (ffFoilSturmPair A (B*B) (path n)).1, Z (ffFoilSturmPair A (B*B) (path n)).2) =
      sturmPair (Z A) (Z B) n := by
  induction n with
  | zero => change (Z (𝟙 : TreeZ),Z A) = (1,Z A); rw [int_one]
  | succ n ih =>
    rw [sturmPair]
    apply Prod.ext
    · exact congrArg Prod.snd ih
    · change Z (A*(ffFoilSturmPair A (B*B) (path n)).2 + -((B*B)*(ffFoilSturmPair A (B*B) (path n)).1)) = _
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      dsimp only at h1 h2
      rw [integer_add,integer_neg,integer_mul,integer_mul,integer_mul,h1,h2]
      simp only [pow_two,sub_eq_add_neg]

private theorem int_sturm_pair_succ (A B : TreeZ) (n : TreeN) :
    (ffFoilSturmPair A B (s n)).1 = (ffFoilSturmPair A B n).2 := rfl

private theorem change_equiv (x y : TreeZ) (hx : x ≠ 𝟘) (hy : y ≠ 𝟘) :
    (if ffFoilSturmNeg x = ffFoilSturmNeg y then 0 else 1 : ℕ) =
    (if Z x * Z y < 0 then 1 else 0 : ℕ) := by
  have hxz : Z x ≠ 0 := fun h => hx (integer_injective (h.trans int_zero.symm))
  have hyz : Z y ≠ 0 := fun h => hy (integer_injective (h.trans int_zero.symm))
  by_cases h1 : Z x < 0 <;> by_cases h2 : Z y < 0
  · rw [(int_sturm_neg x).mpr h1,(int_sturm_neg y).mpr h2]
    simp [not_lt_of_ge (mul_pos_of_neg_of_neg h1 h2).le]
  · have hb : ffFoilSturmNeg y = false := Bool.eq_false_iff.mpr (fun h => h2 ((int_sturm_neg y).mp h))
    rw [(int_sturm_neg x).mpr h1,hb]
    simp [mul_neg_of_neg_of_pos h1 (lt_of_le_of_ne (le_of_not_gt h2) (Ne.symm hyz))]
  · have hb : ffFoilSturmNeg x = false := Bool.eq_false_iff.mpr (fun h => h1 ((int_sturm_neg x).mp h))
    rw [hb,(int_sturm_neg y).mpr h2]
    simp [mul_neg_of_pos_of_neg (lt_of_le_of_ne (le_of_not_gt h1) (Ne.symm hxz)) h2]
  · have hb₁ : ffFoilSturmNeg x = false := Bool.eq_false_iff.mpr (fun h => h1 ((int_sturm_neg x).mp h))
    have hb₂ : ffFoilSturmNeg y = false := Bool.eq_false_iff.mpr (fun h => h2 ((int_sturm_neg y).mp h))
    rw [hb₁,hb₂]
    simp [not_lt_of_ge (mul_nonneg (le_of_not_gt h1) (le_of_not_gt h2))]

private theorem eval_variations (A B : TreeZ)
    (hn : ∀ n, (ffFoilSturmPair A (B*B) n).1 ≠ 𝟘 ∧ (ffFoilSturmPair A (B*B) n).2 ≠ 𝟘)
    (n : ℕ) :
    count (ffFoilSturmVariations A (B*B) (path n)) =
      variations (fun j => (sturmPair (Z A) (Z B) j).1) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [variations]
    unfold ffFoilSturmVariations at ih ⊢
    let V := ffFoilSturmCount A (B*B) (path n)
    have hV := ff_foil_sturm_count_pair A (B*B) (path n)
    change count (if ffFoilSturmNeg V.1.1 = ffFoilSturmNeg V.1.2 then V.2 else s V.2) = _
    have ha := congrArg Prod.fst (eval_pair A B n)
    have hb := congrArg Prod.fst (eval_pair A B (n+1))
    change Z (ffFoilSturmPair A (B*B) (path n)).1 = _ at ha
    change Z (ffFoilSturmPair A (B*B) (s (path n))).1 = _ at hb
    rw [int_sturm_pair_succ] at hb
    change V.1 = _ at hV
    rw [← hV] at ha hb
    rw [← ha,← hb,← change_equiv V.1.1 V.1.2
      (by rw [hV]; exact (hn _).1) (by rw [hV]; exact (hn _).2)]
    change count V.2 = _ at ih
    rw [← ih]
    split <;> simp only [count_succ, Nat.add_zero]

private def traceA (m : TreeN) := (r235TracePair (s m)).1
private def traceB (m : TreeN) := TreeZ.ofN (twoPow (s m))

private theorem trace_link (m : TreeN) :
    Z (traceA m) = (2 * Z (traceB m)) * realValue (r235Powers (s m)).1 := by
  have h := congrArg realValue (r235_trace_embedding (s m)).1
  unfold r235Den at h
  rw [real_mul,ei,ei,twoPow_succ,TreeZ.ofN_add,integer_add] at h
  unfold traceA traceB
  linarith

private theorem pow_norm (n : TreeN) : r173RotationUnit (r235Powers n) := by
  induction n with
  | nil => exact r173Rotation_one_unit
  | cons u n ih =>
    cases u
    exact r173Rotation_mul_unit _ _ r234_rotation_unit ih

private theorem cosine_not_minus_one (m : TreeN) : (r235Powers (s m)).1 ≠ -𝟙 := by
  intro hc
  have h := (r235_trace_embedding (s m)).1
  rw [hc,CRing.mul_neg,CSR.mul_one] at h
  unfold r235Den at h
  rw [← r235_embed_neg] at h
  have hz := TreeR.ofZRα_injective h
  obtain ⟨k,hk⟩ := r235_den_even (s m)
  obtain ⟨j,hj⟩ := r235_trace_odd m
  rw [hk,CRing.neg_add] at hz
  exact LocalStar.FiveSq.z_even_ne_odd (-k) j (hz.symm.trans hj)

private theorem traceB_pos (m : TreeN) : 0 < Z (traceB m) := by
  unfold traceB
  rw [integer_ofN]
  exact_mod_cast (show 0 < count (twoPow (s m)) from by
    have hh := (count_le (twoPow (s m)) o)
    by_contra! h
    exact TreeN.lt_irrefl _ (TreeN.lt_of_lt_of_le (twoPow_pos (s m)) (hh.mpr h)))

private theorem angle_inside (m : TreeN) :
    -1 < realValue (r235Powers (s m)).1 ∧ realValue (r235Powers (s m)).1 < 1 := by
  have hn := congrArg realValue (pow_norm (s m))
  unfold r173RotationNorm at hn
  rw [real_add,real_mul,real_mul,real_one] at hn
  have h₁ : realValue (r235Powers (s m)).1 ≠ 1 :=
    fun h => r235_positive_power_cos_ne_one m (real_injective (h.trans real_one.symm))
  have hn₁ : realValue (r235Powers (s m)).1 ≠ -1 :=
    fun h => cosine_not_minus_one m (real_injective (h.trans (by rw [real_neg,real_one])))
  constructor
  · apply lt_of_le_of_ne _ (Ne.symm hn₁)
    nlinarith [sq_nonneg (realValue (r235Powers (s m)).2)]
  · apply lt_of_le_of_ne _ h₁
    nlinarith [sq_nonneg (realValue (r235Powers (s m)).2)]

private theorem count_lt (a b : TreeN) : TreeN.PathLT a b ↔ count a < count b := by
  constructor
  · intro h
    have hh : ¬ TreeN.PathLE b a := fun h' => TreeN.lt_irrefl a (TreeN.lt_of_lt_of_le h h')
    exact Nat.lt_of_not_ge (fun h' => hh ((count_le b a).mpr h'))
  · intro h
    rcases TreeN.le_or_lt b a with hh | hh
    · exact False.elim (Nat.not_le_of_lt h ((count_le b a).mp hh))
    · exact hh

theorem native_winkel_equivalence (m numerator denPred : TreeN) :
    ffFoilSturmBelow m numerator denPred = true ↔
      Real.arccos (realValue (r235Powers (s m)).1) / Real.pi <
        count numerator / ((count denPred : ℝ)+1) := by
  let c := realValue (r235Powers (s m)).1
  let φ := Real.arccos c
  have hi := angle_inside m
  have hc : Real.cos φ = c := Real.cos_arccos (le_of_lt hi.1) (le_of_lt hi.2)
  have hφ : 0 < φ := Real.arccos_pos.mpr hi.2
  have hπ : φ < Real.pi := Real.arccos_lt_pi.mpr hi.1
  have hl : Z (traceA m) = 2*Z (traceB m)*Real.cos φ := by rw [hc,trace_link]
  have hn (n : TreeN) : (ffFoilSturmPair (traceA m) (traceB m*traceB m) n).1 ≠ 𝟘 ∧
      (ffFoilSturmPair (traceA m) (traceB m*traceB m) n).2 ≠ 𝟘 :=
    ff_foil_sturm_native_nonzero m n
  have hnon (n : ℕ) : (sturmPair (2 * Z (traceB m) * Real.cos φ) (Z (traceB m)) n).1 ≠ 0 := by
    rw [← hl,← eval_pair]
    intro hz
    exact (hn _).1 (integer_injective (hz.trans int_zero.symm))
  have hcount := eval_variations (traceA m) (traceB m) hn (count denPred)
  rw [path_count,hl] at hcount
  unfold ffFoilSturmBelow
  rw [decide_eq_true_eq,count_lt]
  change count (ffFoilSturmVariations (traceA m) (traceB m*traceB m) denPred) < count numerator ↔ _
  rw [hcount]
  exact angle_variations_iff φ (Z (traceB m)) hφ hπ (traceB_pos m) hnon _ _

theorem native_winkel_equivalence_read (p : OmegaNode o) (m numerator denPred : TreeN) :
    ffFoilSturmBelow m numerator denPred = true ↔
      Real.arccos (realValue (r229MiddleCoefficient p
        (r235Iter p (s m) (r230Plane p 𝟙 𝟘)))) / Real.pi <
        count numerator / ((count denPred : ℝ)+1) := by
  rw [r235_iter_plane_witness]
  have h := (r230_plane_injective p _ _ _ _
    (r230_support_on_plane p (r235Powers (s m)).1 (r235Powers (s m)).2)).1
  rw [h]
  exact native_winkel_equivalence m numerator denPred

end
end CNNA.FoilClassical

#print axioms CNNA.FoilClassical.native_winkel_equivalence
#print axioms CNNA.FoilClassical.native_winkel_equivalence_read
