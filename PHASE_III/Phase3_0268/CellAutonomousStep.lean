import Phase3_0268.CellLayerInverse

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN CNNA.CellLayerLimit CNNA.CellNamedLayer CNNA.CellLayerInverse
namespace CNNA.CellAutonomousStep

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "G" => r173RotationUnit
local notation "I" => r173RotationInv
local notation "M" => r173RotationMul
local notation "B" => omegaHaarCompletion_pair
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Name" => OmegaHaarNamedEnergyCauchy
local notation "J" => omegaHaarNamedEnergy_class
local notation "N" => OmegaNode TreeN.zero
local notation "D" => r73HaarSqDist
local notation "E" => omegaHaarCompletion_energy
local notation "conv" => OmegaHaarCompletionConverges
local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "rad" => TreeZ.absN
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
variable (p : N) (c : Site)

theorem layer_rep (r : Bool) (a b a' b' : CSeq QStar) (hz : G (coord a b)) (hv : G (coord a' b'))
    (h : coord a b = coord a' b') (x : H p) :
    limitLayer p c r a b hz x = limitLayer p c r a' b' hv x := by
    have ha := layer_limit p c r a b hz x
    rw [h] at ha
    exact omegaHaarCompletion_limit_unique p _ _ _ ha (layer_limit p c r a' b' hv x)

theorem inverse_other (r : Bool) (a b : CSeq QStar) (hz : G (coord a b)) (x : H p) :
    limitLayer p c r a b hz (limitLayer p c r a (negSeq b) (inverse_unit a b hz) x) = x := by
    have h := limit_inverse p c r a (negSeq b) (inverse_unit a b hz) x
    have he : coord a (negSeq (negSeq b)) = coord a b := by
        apply Prod.ext
        · rfl
        · change -(-mkR b) = mkR b
          rw [neg_neg]
    rw [layer_rep p c r a (negSeq (negSeq b)) a b _ hz he] at h
    exact h

theorem layer_read (r : Bool) (a b : CSeq QStar) (hz : G (coord a b)) (x : H p) (j : TreeZ) :
    probe p c (offset r) (limitLayer p c r a b hz x) j =
        M (coord a b) (probe p c (offset r) x j) := by
    have hc := layer_limit p c r a b hz x
    have hr (w : TreeN) (hw : rad j ≤ₚ w) := layer_on p c (offset r) (coord a b) hz (window w) (nodup w) x j (member hw)
    apply Prod.ext
    · change B p (limitLayer p c r a b hz x) (right p c j) = _
      rw [omegaHaarCompletion_pair_comm]
      apply p3g_pair_eventually_constant p _ _ _ hc _ (rad j)
      intro w hw
      rw [omegaHaarCompletion_pair_comm]
      exact congrArg Prod.fst (hr w hw)
    · change B p (limitLayer p c r a b hz x) (left p c (j+offset r)) = _
      rw [omegaHaarCompletion_pair_comm]
      apply p3g_pair_eventually_constant p _ _ _ hc _ (rad j)
      intro w hw
      rw [omegaHaarCompletion_pair_comm]
      exact congrArg Prod.snd (hr w hw)

theorem first_coord (a b : CSeq QStar) : coord (negSeq b) a = firstTurn (coord a b) := by
    unfold coord firstTurn quarter
    apply Prod.ext
    · change -mkR b = 𝟘*mkR a + -(𝟙*mkR b)
      rw [zero_mul,one_mul,zero_add]
    · change mkR a = 𝟙*mkR a+𝟘*mkR b
      rw [one_mul,zero_mul,add_zero]

theorem last_coord (a b : CSeq QStar) : coord b (negSeq a) = lastTurn (coord a b) := by
    unfold coord lastTurn quarter
    apply Prod.ext
    · change mkR b = mkR a*𝟘 + -(mkR b*(-𝟙))
      rw [mul_zero,mul_neg,mul_one,neg_neg,zero_add]
    · change -mkR a = mkR b*𝟘+mkR a*(-𝟙)
      rw [mul_zero,mul_neg,mul_one,zero_add]

theorem first_ok (a b : CSeq QStar) (hz : G (coord a b)) : G (coord (negSeq b) a) := by
    rw [first_coord]
    exact first_unit hz

theorem last_ok (a b : CSeq QStar) (hz : G (coord a b)) : G (coord b (negSeq a)) := by
    rw [last_coord]
    exact last_unit hz

variable (a b u v : CSeq QStar) (hz : G (coord a b)) (hv : G (coord u v))

def first : H p → H p := limitLayer p c false (negSeq b) a (first_ok a b hz)
def last : H p → H p := limitLayer p c true v (negSeq u) (last_ok u v hv)

def step (x : H p) : H p := last p c u v hv (first p c a b hz x)

def back (x : H p) : H p :=
    limitLayer p c false (negSeq b) (negSeq a) (inverse_unit _ _ (first_ok a b hz))
        (limitLayer p c true v (negSeq (negSeq u)) (inverse_unit _ _ (last_ok u v hv)) x)

theorem inverse (x : H p) : back p c a b u v hz hv (step p c a b u v hz hv x) = x ∧
    step p c a b u v hz hv (back p c a b u v hz hv x) = x := by
    unfold step back first last
    constructor
    · rw [limit_inverse,limit_inverse]
    · rw [inverse_other,inverse_other]

theorem isometry (x y : H p) : D p (step p c a b u v hz hv x) (step p c a b u v hz hv y) = D p x y := by
    unfold step first last
    rw [limit_distance,limit_distance]

theorem first_limit (x : H p) :
    conv p (fun w => firstLayer p c w (coord a b) x) (first p c a b hz x) := by
    unfold first firstLayer
    rw [← first_coord]
    exact layer_limit p c false _ _ (first_ok a b hz) x

theorem last_limit (x : H p) :
    conv p (fun w => layer p c (-𝟙) (lastTurn (coord u v)) (window w) x) (last p c u v hv x) := by
    unfold last
    rw [← last_coord]
    exact layer_limit p c true _ _ (last_ok u v hv) x

theorem word_limit (x : H p) :
    conv p (fun w => word p c w (coord a b) (coord u v) x) (step p c a b u v hz hv x) := by
    apply (r73_haarConverges_iff_sqDist p _ _).2
    intro k
    let y := first p c a b hz x
    obtain ⟨m,hm⟩ := (r73_haarConverges_iff_sqDist p _ _).1 (first_limit p c a b hz x) (s (s k))
    obtain ⟨n,hn⟩ := (r73_haarConverges_iff_sqDist p _ _).1 (last_limit p c u v hv y) (s (s k))
    refine ⟨TreeN.maxN m n,fun w hw => ?_⟩
    let W := layer p c (-𝟙) (lastTurn (coord u v)) (window w)
    change D p (last p c u v hv y) (W (firstLayer p c w (coord a b) x)) ≤ _
    apply TreeR.le_trans (p3j_sqdist_triangle_bound p _ (W y) _)
    rw [show D p (W y) (W (firstLayer p c w (coord a b) x)) = D p y (firstLayer p c w (coord a b) x) from
        layer_distance p c _ _ (last_unit hv) w _ _,← omegaRealFourEps_shift k]
    exact TreeR.add_le_add
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hn w (TreeN.le_trans (TreeN.le_maxN_right _ _) hw)))
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg (hm w (TreeN.le_trans (TreeN.le_maxN_left _ _) hw)))

theorem word_error (w : TreeN) (x : H p) :
    let y := first p c a b hz x
    let e := E p (tail p c w x)
    let f := E p (tail p c w y)
    D p (step p c a b u v hz hv x) (word p c w (coord a b) (coord u v) x) ≤
        omegaRealTwo * (omegaRealTwo*f+omegaRealTwo*f) + omegaRealTwo * (omegaRealTwo*e+omegaRealTwo*e) := by
    let y := first p c a b hz x
    let W := layer p c (-𝟙) (lastTurn (coord u v)) (window w)
    change D p (last p c u v hv y) (W (firstLayer p c w (coord a b) x)) ≤ _
    apply TreeR.le_trans (p3j_sqdist_triangle_bound p _ (W y) _)
    rw [show D p (W y) (W (firstLayer p c w (coord a b) x)) = D p y (firstLayer p c w (coord a b) x) from
        layer_distance p c _ _ (last_unit hv) w _ _]
    have hf := limit_error p c true v (negSeq u) (last_ok u v hv) w y
    have he := limit_error p c false (negSeq b) a (first_ok a b hz) w x
    rw [last_coord] at hf
    rw [first_coord] at he
    exact TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hf)
        (TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg he)

theorem step_read (x : H p) (j : TreeZ) :
    cell p c (step p c a b u v hz hv x) j = evolve (coord a b) (coord u v) (cell p c x) j := by
    let V := fun w => word p c w (coord a b) (coord u v) x
    let L := step p c a b u v hz hv x
    have h := word_limit p c a b u v hz hv x
    have he (w : TreeN) (hw : s (rad j) ≤ₚ w) :=
        interior p c w _ _ hz hv x j (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) hw)
    apply Prod.ext
    · change B p L (right p c j) = _
      rw [omegaHaarCompletion_pair_comm]
      apply p3g_pair_eventually_constant p V L _ h _ (s (rad j))
      intro w hw
      rw [omegaHaarCompletion_pair_comm]
      exact congrArg Prod.fst (he w hw)
    · change B p L (left p c (j+𝟘)) = _
      rw [omegaHaarCompletion_pair_comm]
      apply p3g_pair_eventually_constant p V L _ h _ (s (rad j))
      intro w hw
      rw [omegaHaarCompletion_pair_comm]
      exact congrArg Prod.snd (he w hw)

theorem full_representations (a' b' u' v' : CSeq QStar) (hz' : G (coord a' b')) (hv' : G (coord u' v'))
    (h : coord a b = coord a' b') (h' : coord u v = coord u' v') (x : H p) :
    step p c a b u v hz hv x = step p c a' b' u' v' hz' hv' x := by
    have ha := word_limit p c a b u v hz hv x
    rw [h,h'] at ha
    exact omegaHaarCompletion_limit_unique p _ _ _ ha (word_limit p c a' b' u' v' hz' hv' x)

end CNNA.CellAutonomousStep
