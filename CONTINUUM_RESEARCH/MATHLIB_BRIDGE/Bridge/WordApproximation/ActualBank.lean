import Bridge.WordApproximation.AmbientIsometry
-- CL-72 (claim 19284977f6fd498fa0103264a2d2f65a): accepted candidate file candidates/CL-72/18203a69f65f41708fa208fa6ab8cdc8/ActualBank.lean, body verbatim; integrated as comparison module Bridge.WordApproximation.ActualBank.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open CSR CRing TField TreeR LocalStar.Rootless

namespace CNNAComparison.CL72
noncomputable section

local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "o" => TreeN.zero

def overlap (a b e f : Sc) : ℝ := realValue (a*e+b*f)

def productOverlap (a b e f : Sc) (ts : List Bool) : ℝ :=
    realValue (ffWordPairGain (a*e+b*f) 𝟙 ts)

def optimalSquare (s t : ℝ) : ℝ := (1-s)/(1-t)

def optimalAmp (s t : ℝ) : Sc := realInput (Real.sqrt (optimalSquare s t))

private theorem product_gain_bounds (s : Sc) (ts : List Bool) (hs : 0 ≤ realValue s)
    (hu : realValue s ≤ 1) :
    0 ≤ realValue (ffWordPairGain s 𝟙 ts) ∧ realValue (ffWordPairGain s 𝟙 ts) ≤ 1 := by
    induction ts with
    | nil =>
        change 0 ≤ realValue (𝟙 : Sc) ∧ realValue (𝟙 : Sc) ≤ 1
        rw [real_one]
        exact ⟨by norm_num,le_rfl⟩
    | cons h ts ih =>
        cases h
        · change 0 ≤ realValue ((𝟙 : Sc) * ffWordPairGain s 𝟙 ts) ∧
              realValue ((𝟙 : Sc) * ffWordPairGain s 𝟙 ts) ≤ 1
          rwa [CSR.one_mul]
        · change 0 ≤ realValue (s * ffWordPairGain s 𝟙 ts) ∧ realValue (s * ffWordPairGain s 𝟙 ts) ≤ 1
          rw [real_mul]
          exact ⟨_root_.mul_nonneg hs ih.1, (mul_le_mul_of_nonneg_left ih.2 hs).trans (by simpa only [_root_.mul_one] using hu)⟩

theorem product_overlap_bounds (a b e f : Sc) (ts : List Bool)
    (hs : 0 ≤ overlap a b e f) (hu : overlap a b e f ≤ 1) (hm : true ∈ ts) :
    0 ≤ productOverlap a b e f ts ∧ productOverlap a b e f ts ≤ overlap a b e f := by
    let s := a*e+b*f
    change 0 ≤ realValue (ffWordPairGain s 𝟙 ts) ∧ realValue (ffWordPairGain s 𝟙 ts) ≤ realValue s
    induction ts with
    | nil => exact False.elim (List.not_mem_nil hm)
    | cons h ts ih =>
        cases h
        · change 0 ≤ realValue ((𝟙 : Sc) * ffWordPairGain s 𝟙 ts) ∧
              realValue ((𝟙 : Sc) * ffWordPairGain s 𝟙 ts) ≤ realValue s
          rw [CSR.one_mul]
          exact ih ((List.mem_cons.1 hm).resolve_left Bool.noConfusion)
        · change 0 ≤ realValue (s * ffWordPairGain s 𝟙 ts) ∧ realValue (s * ffWordPairGain s 𝟙 ts) ≤ realValue s
          rw [real_mul]
          obtain ⟨h0,h1⟩ := product_gain_bounds s ts hs hu
          exact ⟨_root_.mul_nonneg hs h0,mul_le_of_le_one_right hs h1⟩

theorem optimal_bounds (s t : ℝ) (hst : t ≤ s) (hs : s < 1) :
    0 < optimalSquare s t ∧ optimalSquare s t ≤ 1 ∧ optimalSquare s t * (1-t) = 1-s := by
    have ht : 0 < 1-t := by linarith
    refine ⟨div_pos (by linarith) ht,?_ ,?_⟩
    · exact (div_le_iff₀ ht).2 (by linarith)
    · exact (eq_div_iff ht.ne').1 rfl

private theorem target_local (p v : Node) (n : TreeN) (z : Child (r248Arity n)) (a b c d : Sc) (ts : List Bool) :
    P p (ffBufferRead v n z) (ffWordNativeProduct p v n z a b c d ts) = ffWordNativeProduct p v n z a b c d ts :=
    ff_wb_local p v n z o _

theorem ready_read (p v : Node) (n : TreeN) (l r z : Child (r248Arity n))
    (hlz : l ≠ z) (hrz : r ≠ z) (a b c d : Sc) :
    P p (ffBufferRead v n z) (ffWordReadyInput p v n l r z a b c d) = ffWordBank p v n z o [𝟙] := by
    have hzL : z.idx ≠ l.idx := fun h => hlz (by cases z; cases l; cases h; rfl)
    have hzR : z.idx ≠ r.idx := fun h => hrz (by cases z; cases r; cases h; rfl)
    unfold ffWordReadyInput ffFoilRaceCell
    simp only [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,ff_buffer_read_cross _ _ _ _ _ hzL,
        ff_buffer_read_cross _ _ _ _ _ hzR,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add,ff_wb_local]

private theorem pair_output (p : Node) (u v flag : Vec p) (lam : Sc)
    (hu : B p flag u = 𝟘) (hv : B p flag v = 𝟘) :
    pair p (A p (S p lam u) flag) (A p (S p lam v) flag) =
        (realValue lam)^2 * pair p u v + pair p flag flag := by
    have hz := (omegaHaarCompletion_pair_comm p u flag).trans hu
    unfold pair
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right,hz,hv]
    simp only [CSR.mul_zero,CSR.add_zero,CSR.zero_add,real_add,real_mul]
    ring

theorem input_gram (p v : Node) (n : TreeN) (l r z : Child (r248Arity n))
    (hlr : l ≠ r) (hlz : l ≠ z) (hrz : r ≠ z)
    (a b c d e f : Sc) (hu : a*a+b*b = 𝟙) (hv : e*e+f*f = 𝟙) (hw : c*c+d*d = 𝟙) :
    let x := ffWordReadyInput p v n l r z a b c d
    let y := ffWordReadyInput p v n l r z e f c d
    pair p x x = 3 ∧ pair p y y = 3 ∧ pair p x y = 2+overlap a b e f := by
    dsimp only
    unfold pair
    refine ⟨?_,?_,?_⟩
    · rw [ff_wd_ready_input_pair p v n l r z hlr hlz hrz a b c d a b c d,hu,hw]
      norm_num [real_add,real_one]
    · rw [ff_wd_ready_input_pair p v n l r z hlr hlz hrz e f c d e f c d,hv,hw]
      norm_num [real_add,real_one]
    · rw [ff_wd_ready_input_pair p v n l r z hlr hlz hrz a b c d e f c d,hw]
      rw [real_add,real_add,real_one]
      unfold overlap
      ring

theorem actual_flag_attainment (p v : Node) (n : TreeN) (l r z : Child (r248Arity n))
    (hlr : l ≠ r) (hlz : l ≠ z) (hrz : r ≠ z)
    (a b c d e f : Sc) (hu : a*a+b*b = 𝟙) (hv : e*e+f*f = 𝟙) (hw : c*c+d*d = 𝟙)
    (ts : List Bool) (hm : true ∈ ts) (hs : 0 ≤ overlap a b e f) (htop : overlap a b e f < 1) :
    let x := ffWordReadyInput p v n l r z a b c d
    let y := ffWordReadyInput p v n l r z e f c d
    let u := ffWordNativeProduct p v n z a b c d ts
    let w := ffWordNativeProduct p v n z e f c d ts
    let s := overlap a b e f
    let t := productOverlap a b e f ts
    let lam := optimalAmp s t
    ∃ U : Vec p → Vec p, ∃ flag : Vec p,
      isometry p U ∧ U x = A p (S p lam u) flag ∧ U y = A p (S p lam w) flag ∧
      P p (ffBufferRead v n l) flag = flag ∧ P p (ffBufferRead v n z) flag = Z p ∧
      P p (ffBufferRead v n z) (U x) = S p lam u ∧ P p (ffBufferRead v n z) (U y) = S p lam w ∧
      pair p flag flag = 3-optimalSquare s t := by
    dsimp only
    let x := ffWordReadyInput p v n l r z a b c d
    let y := ffWordReadyInput p v n l r z e f c d
    let u := ffWordNativeProduct p v n z a b c d ts
    let w := ffWordNativeProduct p v n z e f c d ts
    let s := overlap a b e f
    let t := productOverlap a b e f ts
    let lam := optimalAmp s t
    let q := optimalSquare s t
    obtain ⟨ht0,ht⟩ := product_overlap_bounds a b e f ts hs htop.le hm
    obtain ⟨hq0,hq1,hqeq⟩ := optimal_bounds s t ht htop
    have hfpos : 0 ≤ 3-q := by linarith
    let k := realInput (Real.sqrt (3-q))
    let g := ffWordBankMode p v n l o
    let flag := S p k g
    have hflag : pair p flag flag = 3-q := by
        change pair p (S p k g) (S p k g) = 3-q
        unfold pair
        have hh : B p g g = 𝟙 := (ff_buffer_arm_gram p v n l).1 o
        rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,hh,
            CSR.mul_one,real_mul,realInput_spec,← pow_two,Real.sq_sqrt hfpos]
    have hL : B p flag u = 𝟘 := by
        unfold flag u ffWordNativeProduct
        rw [omegaHaarCompletion_pair_scale_left,ff_wb_other_arm_zero p v n l z hlz,CSR.mul_zero]
    have hR : B p flag w = 𝟘 := by
        unfold flag w ffWordNativeProduct
        rw [omegaHaarCompletion_pair_scale_left,ff_wb_other_arm_zero p v n l z hlz,CSR.mul_zero]
    have hsq : (realValue lam)^2 = q := by
        change (realValue (realInput (Real.sqrt q)))^2 = q
        rw [realInput_spec,Real.sq_sqrt hq0.le]
    have huu : pair p u u = 1 := by
        unfold pair
        rw [omegaHaarCompletion_pair_self]
        exact (congrArg realValue (ff_wb_native_product_energy p v n z a b c d hu hw ts)).trans real_one
    have hww : pair p w w = 1 := by
        unfold pair
        rw [omegaHaarCompletion_pair_self]
        exact (congrArg realValue (ff_wb_native_product_energy p v n z e f c d hv hw ts)).trans real_one
    have huw : pair p u w = t := by
        unfold pair u w t productOverlap
        rw [ff_wd_native_pair,hw]
    obtain ⟨hxx,hyy,hxy⟩ := input_gram p v n l r z hlr hlz hrz a b c d e f hu hv hw
    have OutX : pair p (A p (S p lam u) flag) (A p (S p lam u) flag) = 3 := by
        rw [pair_output p u u flag lam hL hL,hsq,huu,hflag]
        ring
    have OutY : pair p (A p (S p lam w) flag) (A p (S p lam w) flag) = 3 := by
        rw [pair_output p w w flag lam hR hR,hsq,hww,hflag]
        ring
    have OutPair : pair p (A p (S p lam u) flag) (A p (S p lam w) flag) = 2+s := by
        rw [pair_output p u w flag lam hL hR,hsq,huw,hflag]
        linarith [hqeq]
    obtain ⟨U,hU,hUx,hUy⟩ := match_pair p x y _ _ (hxx.trans OutX.symm)
        (hyy.trans OutY.symm) (hxy.trans OutPair.symm)
    have hfl : P p (ffBufferRead v n l) flag = flag := by
        unfold flag g ffWordBankMode
        rw [omegaHaarCompletion_reminimize_scale,ff_buffer_read_same]
    have hne : z.idx ≠ l.idx := fun h => hlz (by cases z; cases l; cases h; rfl)
    have hfd : P p (ffBufferRead v n z) flag = Z p := by
        unfold flag g ffWordBankMode
        rw [omegaHaarCompletion_reminimize_scale,ff_buffer_read_cross p v n z l hne,omegaHaarCompletion_scale_zeroVector]
    refine ⟨U,flag,hU,hUx,hUy,hfl,hfd,?_,?_,hflag⟩
    · change P p (ffBufferRead v n z) (U x) = S p lam u
      rw [hUx,omegaHaarCompletion_reminimize_add,hfd,omegaHaarCompletion_reminimize_scale,
          target_local p v n z a b c d ts,omegaHaarCompletion_add_zero]
    · change P p (ffBufferRead v n z) (U y) = S p lam w
      rw [hUy,omegaHaarCompletion_reminimize_add,hfd,omegaHaarCompletion_reminimize_scale,
          target_local p v n z e f c d ts,omegaHaarCompletion_add_zero]

end
end CNNAComparison.CL72

#print axioms CNNAComparison.CL72.product_overlap_bounds
#print axioms CNNAComparison.CL72.ready_read
#print axioms CNNAComparison.CL72.actual_flag_attainment
#print axioms CNNAComparison.CL72.optimal_bounds
#print axioms CNNAComparison.CL72.input_gram
