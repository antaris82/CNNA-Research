import ChordDriverIsometry
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordDataControl
open ChordDriverIsometry ChordFiveCycle PolyId

local notation "O" => TreeN.zero
local notation "F" => TreeR QStar
local notation "N" => OmegaNode O
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "G" => omegaHaarCompletion_neg
local notation "B" => omegaHaarCompletion_pair
local notation "L" => r86C_haarDist
local notation "P" => omegaHaarNamedEnergyCompletion_pinned
local notation "X" => PE.var O
local notation "Y" => PE.var (TreeN.succ O)
local notation "Z" => PE.var (TreeN.succ (TreeN.succ O))
local notation "W" => PE.var (TreeN.succ (TreeN.succ (TreeN.succ O)))
local notation "Two" => (𝟙+𝟙 : F)
local notation "pTwo" => (PE.one+PE.one)
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem common_cert :
    polyCheck ((X+Y)+ -(X+Z)) (Y+ -Z) = true := by decide +kernel

theorem difference_common_add (p : N) (x y z : H p) :
    D p (A p x y) (A p x z) = D p y z := by
  apply r87C_ext_pinned
  intro t
  simp only [omegaHaarCompletion_difference_pinned,omegaHaarCompletion_add_pinned]
  exact polyCheck_sound (lookup [(P p x).potential t,(P p y).potential t,(P p z).potential t]) common_cert

theorem difference_is_add_neg (p : N) (x y : H p) :
    D p x y = A p x (G p y) := by
  apply r87C_ext_pinned
  intro t
  simp only [omegaHaarCompletion_difference_pinned,omegaHaarCompletion_add_pinned,
    omegaHaarCompletion_neg_pinned]
  rfl

theorem signed_data_independent (p : N) (T : H p → H p)
    (hT : ∀ x y, T (A p x y) = A p (T x) (T y)) (b c y : H p) :
    D p (T (A p b y)) (T (A p b (G p y))) =
    D p (T (A p c y)) (T (A p c (G p y))) := by
  rw [hT,hT,hT,hT,difference_common_add,difference_common_add]

private theorem split_cert :
    polyCheck ((X+ -Y)+ -(Z+ -W)) ((X+ -Z)+(W+ -Y)) = true := by decide +kernel

theorem difference_lipschitz (p : N) (x y u v : H p) :
    L p (D p x y) (D p u v) ≤ L p x u + L p y v := by
  have he : D p (D p x y) (D p u v) = A p (D p x u) (D p v y) := by
    apply r87C_ext_pinned
    intro t
    simp only [omegaHaarCompletion_difference_pinned,omegaHaarCompletion_add_pinned,omegaPinnedRealAdd]
    exact polyCheck_sound (lookup [(P p x).potential t,(P p y).potential t,
      (P p u).potential t,(P p v).potential t]) split_cert
  rw [r87C_haarDist_comm p y v]
  unfold r86C_haarDist
  rw [he]
  exact r85D_energyNorm_triangle p _ _

private theorem signed_cert :
    polyCheck ((X+ -(-X))+ -(Y+ -(-Y))) (pTwo*(X+ -Y)) = true := by decide +kernel

theorem signed_distance_double (p : N) (x y : H p) :
    L p (D p x (G p x)) (D p y (G p y)) = L p x y + L p x y := by
  have he : D p (D p x (G p x)) (D p y (G p y)) =
      omegaHaarCompletion_scale p Two (D p x y) := by
    apply r87C_ext_pinned
    intro t
    simp only [omegaHaarCompletion_difference_pinned,omegaHaarCompletion_neg_pinned,
      omegaHaarCompletion_scale_pinned,omegaPinnedRealScale,omegaRealScale]
    exact polyCheck_sound (lookup [(P p x).potential t,(P p y).potential t]) signed_cert
  have ht : (𝟘 : F) ≤ Two := TreeR.add_le_add (TreeR.le_of_lt TreeR.zero_lt_one)
    (TreeR.le_of_lt TreeR.zero_lt_one)
  unfold r86C_haarDist
  rw [he,r85D_energyNorm_scale,SComplex.absR_of_nonneg ht,right_distrib,one_mul]

private theorem double_mono_cancel {x y : F} (h : x+x ≤ y+y) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hl
  have h₁ := TreeR.add_lt_add_right y hl
  have h₂ := TreeR.add_lt_add_right x hl
  rw [add_comm y x] at h₂
  exact TreeR.not_lt_of_le h (TreeR.lt_trans h₁ h₂)

theorem signed_uniform_bound (p : N) (T : H p → H p)
    (hT : ∀ x y, T (A p x y) = A p (T x) (T y)) (b c y u v : H p) (e : F)
    (hb : L p (T (A p b y)) u ≤ e)
    (hbn : L p (T (A p b (G p y))) (G p u) ≤ e)
    (hc : L p (T (A p c y)) v ≤ e)
    (hcn : L p (T (A p c (G p y))) (G p v) ≤ e) :
    L p u v ≤ e+e := by
  let d := D p (T (A p b y)) (T (A p b (G p y)))
  have hb' : L p d (D p u (G p u)) ≤ e+e :=
    TreeR.le_trans (difference_lipschitz p _ _ _ _) (TreeR.add_le_add hb hbn)
  have hc' : L p d (D p v (G p v)) ≤ e+e := by
    unfold d
    rw [signed_data_independent p T hT b c y]
    exact TreeR.le_trans (difference_lipschitz p _ _ _ _) (TreeR.add_le_add hc hcn)
  apply double_mono_cancel
  rw [← signed_distance_double]
  exact TreeR.le_trans (r87C_haarDist_triangle p _ d _)
    (TreeR.add_le_add (by rw [r87C_haarDist_comm]; exact hb') hc')

theorem half_add_half : half+half = (𝟙 : QStar) := by
  change inv twice + inv twice = 𝟙
  have hh := inv_mul_cancel' (TOField.ne_of_lt twice_pos).symm
  change inv twice * (𝟙+𝟙) = 𝟙 at hh
  rw [left_distrib,mul_one] at hh
  exact hh

private theorem gap_cert :
    polyCheck (pTwo + -((PE.one + -(X*Y))+(PE.one + -(X*Y)))) ((X+X)*Y) = true := by decide +kernel

private theorem square_overlap (r : r173RotationCoord) (hu : r173RotationUnit r) :
    r.1*(r173RotationMul r r).1+r.2*(r173RotationMul r r).2 = r.1 := by
  have h := r173Rotation_dot_identity r.1 r.2 𝟙 𝟘 r.1 r.2
  simp only [mul_one,mul_zero,neg_zero,add_zero,one_mul] at h
  change r.1*r.1+r.2*r.2 = 𝟙 at hu
  rw [hu,one_mul,zero_mul,add_zero] at h
  exact h

theorem target_overlap (p : N) (c : Child (r248Arity reference)) :
    B p (point p c V) (point p c V₂) = ofQ a := by
  unfold point
  rw [ff_foil_adjacent_chart_pair]
  exact (square_overlap V V_unit).trans V_first

theorem target_distance (p : N) (c : Child (r248Arity reference)) :
    L p (point p c V) (point p c V₂) = ofQ rationalTick := by
  have h₀ := point_unit p c V V_unit
  have h₁ := point_unit p c V₂ (r173Rotation_mul_unit V V V_unit V_unit)
  have h := separation_on_units p _ _ h₀ h₁
  rw [target_overlap] at h
  let k := rationalTick*rationalTick
  have hh : (𝟙+𝟙 : QStar) + -(a+a) = k := by
    change (𝟙+𝟙) + -((𝟙 + -(half*k))+(𝟙 + -(half*k))) = k
    rw [show (𝟙+𝟙) + -((𝟙 + -(half*k))+(𝟙 + -(half*k))) = (half+half)*k from
      polyCheck_sound (lookup [half,k]) gap_cert,half_add_half,one_mul]
  have hs := congrArg (ofQ (K := QStar)) hh
  rw [ofQ_add,ofQ_add,ofQ_one,ofQ_neg,ofQ_add] at hs
  rw [hs] at h
  unfold r86C_haarDist r85D_energyNorm
  symm
  apply r84C_sqrtR_unique
  · exact omegaHaarCompletion_energy_nonneg p _
  · exact TreeR.le_of_lt (ofQ_lt_ofQ tick_pos)
  · rw [← ofQ_mul]
    exact h.symm

def floorError : QStar := half*rationalTick

theorem floorError_double : (ofQ floorError : F)+ofQ floorError = ofQ rationalTick := by
  rw [← ofQ_add]
  unfold floorError
  rw [← right_distrib,half_add_half,one_mul]

theorem actual_data_floor (p : N) (c : Child (r248Arity reference)) (T : H p → H p)
    (hT : ∀ x y, T (A p x y) = A p (T x) (T y)) (b₀ b₁ : H p) (e : F)
    (hb₀ : L p (T (A p b₀ (point p c r173RotationOne))) (point p c V) ≤ e)
    (hbn₀ : L p (T (A p b₀ (G p (point p c r173RotationOne)))) (G p (point p c V)) ≤ e)
    (hb₁ : L p (T (A p b₁ (point p c r173RotationOne))) (point p c V₂) ≤ e)
    (hbn₁ : L p (T (A p b₁ (G p (point p c r173RotationOne)))) (G p (point p c V₂)) ≤ e) :
    ofQ floorError ≤ e := by
  have h := signed_uniform_bound p T hT b₀ b₁ _ _ _ e hb₀ hbn₀ hb₁ hbn₁
  rw [target_distance,← floorError_double] at h
  exact double_mono_cancel h

def dataRound (p : N) (c : Child (r248Arity reference)) (x : H p) : H p :=
  localResponse p c (localResponse p c x)

theorem local_response_neg (p : N) (c : Child (r248Arity reference)) (x : H p) :
    localResponse p c (G p x) = G p (localResponse p c x) := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  let a := r249Base p reference
  let d := r249Deep p reference (TreeN.succ reference) [c]
  let S := omegaHaarCompletion_responseStep p a d
  change B p z (S (G p x)) = B p z (G p (S x))
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_comm p z (S (G p x)),
    omegaHaarCompletion_pair_comm p z (S x)]
  unfold S
  rw [omegaHaarCompletion_responseStep_reverseAdjoint,omegaHaarCompletion_responseStep_reverseAdjoint,
    omegaHaarCompletion_pair_neg_left]

theorem data_round_neg (p : N) (c : Child (r248Arity reference)) (x : H p) :
    dataRound p c (G p x) = G p (dataRound p c x) := by
  unfold dataRound
  rw [local_response_neg,local_response_neg]

theorem data_branches (p : N) (c : Child (r248Arity reference)) :
    let y := point p c r173RotationOne
    dataRound p c y = point p c V ∧ dataRound p c (dataRound p c y) = point p c V₂ := by
  dsimp only
  have hh : dataRound p c (point p c r173RotationOne) = point p c V := by
    unfold dataRound
    rw [actual_double,r173Rotation_mul_one]
  exact ⟨hh,by rw [hh]; exact actual_double p c V⟩

theorem data_signed_branches (p : N) (c : Child (r248Arity reference)) :
    let y := G p (point p c r173RotationOne)
    dataRound p c y = G p (point p c V) ∧
      dataRound p c (dataRound p c y) = G p (point p c V₂) := by
  dsimp only
  obtain ⟨hl,hr⟩ := data_branches p c
  constructor
  · rw [data_round_neg,hl]
  · rw [data_round_neg,data_round_neg,hr]

theorem floor_positive : (𝟘 : F) < ofQ floorError :=
  ofQ_lt_ofQ (TOField.mul_pos half_pos tick_pos)

theorem actual_data_no_exact (p : N) (c : Child (r248Arity reference)) (T : H p → H p)
    (hT : ∀ x y, T (A p x y) = A p (T x) (T y)) (b₀ b₁ : H p)
    (hb₀ : T (A p b₀ (point p c r173RotationOne)) = point p c V)
    (hbn₀ : T (A p b₀ (G p (point p c r173RotationOne))) = G p (point p c V))
    (hb₁ : T (A p b₁ (point p c r173RotationOne)) = point p c V₂)
    (hbn₁ : T (A p b₁ (G p (point p c r173RotationOne))) = G p (point p c V₂)) :
    False := by
  have eqLe {x y : H p} (h : x = y) : L p x y ≤ 𝟘 := by
    rw [(r86C_haarDist_zero_iff p x y).mpr h]
    exact TreeR.le_refl _
  exact TreeR.not_lt_of_le
    (actual_data_floor p c T hT b₀ b₁ 𝟘 (eqLe hb₀) (eqLe hbn₀) (eqLe hb₁) (eqLe hbn₁))
    floor_positive

theorem word_read_add (p : N) (cuts : List OmegaHaarAnchorIndex) (read : H p → H p)
    (hr : ∀ x y, read (A p x y) = A p (read x) (read y)) (x y : H p) :
    read (p3psWord p cuts (A p x y)) = A p (read (p3psWord p cuts x)) (read (p3psWord p cuts y)) := by
  rw [p3ps_word_existing p cuts (A p x y),p3ps_word_existing p cuts x,
    p3ps_word_existing p cuts y,r181ResponseEval_add,hr]

end LocalStar.Rootless.ChordDataControl
