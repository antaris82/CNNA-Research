import ChordDataControl

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordDataSharpness
open ChordFiveCycle ChordDriverIsometry ChordDataControl PolyId

local notation "O" => TreeN.zero
local notation "F" => TreeR QStar
local notation "N" => OmegaNode O
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "G" => omegaHaarCompletion_neg
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "L" => r86C_haarDist
local notation "P" => omegaHaarNamedEnergyCompletion_pinned
local notation "X" => PE.var O
local notation "Y" => PE.var (TreeN.succ O)
local notation "Z" => PE.var (TreeN.succ (TreeN.succ O))

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def h : F := ofQ half

theorem h_add : h+h = 𝟙 := by
  unfold h
  rw [← ofQ_add,half_add_half,ofQ_one]

def midpoint (p : N) (u v : H p) : H p := S p h (A p u v)

private theorem mid_cert : polyCheck
    (X*(Y+Z) + -((X+X)*Y)) (X*(Z + -Y)) = true := by decide +kernel

theorem midpoint_difference (p : N) (u v : H p) :
    D p (midpoint p u v) u = S p h (D p v u) := by
  apply r87C_ext_pinned
  intro t
  unfold midpoint
  simp only [omegaHaarCompletion_difference_pinned,omegaHaarCompletion_scale_pinned,
    omegaHaarCompletion_add_pinned,omegaPinnedRealScale,omegaRealScale,omegaPinnedRealAdd]
  have hc : h*((P p u).potential t+(P p v).potential t) + -((h+h)*(P p u).potential t) =
      h*((P p v).potential t + -(P p u).potential t) :=
    polyCheck_sound (lookup [h,(P p u).potential t,(P p v).potential t]) mid_cert
  rw [h_add,one_mul] at hc
  exact hc

theorem midpoint_comm (p : N) (u v : H p) : midpoint p u v = midpoint p v u := by
  unfold midpoint
  rw [omegaHaarCompletion_add_comm]

theorem midpoint_distance_left (p : N) (u v : H p) :
    L p (midpoint p u v) u = h*L p u v := by
  rw [r87C_haarDist_comm p u v]
  unfold r86C_haarDist
  rw [midpoint_difference,r85D_energyNorm_scale,SComplex.absR_of_nonneg (show (𝟘 : F) ≤ h from
    (TreeR.le_of_lt (ofQ_lt_ofQ half_pos)))]

theorem midpoint_distance_right (p : N) (u v : H p) :
    L p (midpoint p u v) v = h*L p u v := by
  rw [midpoint_comm,midpoint_distance_left,r87C_haarDist_comm p v u]

private theorem negdiff_cert :
    polyCheck ((-X)+ -(-Y)) (-(X+ -Y)) = true := by decide +kernel

theorem signed_distance (p : N) (u v : H p) : L p (G p u) (G p v) = L p u v := by
  have he : D p (G p u) (G p v) = G p (D p u v) := by
    apply r87C_ext_pinned
    intro t
    simp only [omegaHaarCompletion_difference_pinned,omegaHaarCompletion_neg_pinned,omegaPinnedRealNeg]
    exact polyCheck_sound (lookup [(P p u).potential t,(P p v).potential t]) negdiff_cert
  unfold r86C_haarDist r85D_energyNorm
  rw [he,r87C_energy_neg]

def probeMap (p : N) (y m x : H p) : H p := S p (B p y x) m

theorem probe_add (p : N) (y m x z : H p) :
    probeMap p y m (A p x z) = A p (probeMap p y m x) (probeMap p y m z) := by
  unfold probeMap
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_scale_add_scalar]

theorem probe_plus (p : N) (b y m : H p) (hb : B p y b = 𝟘) (hy : B p y y = 𝟙) :
    probeMap p y m (A p b y) = m := by
  unfold probeMap
  rw [omegaHaarCompletion_pair_add_right,hb,hy,zero_add,omegaHaarCompletion_scale_one]

theorem probe_minus (p : N) (b y m : H p) (hb : B p y b = 𝟘) (hy : B p y y = 𝟙) :
    probeMap p y m (A p b (G p y)) = G p m := by
  unfold probeMap
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_neg_right,hb,hy,zero_add]
  apply r87C_ext_pinned
  intro t
  simp only [omegaHaarCompletion_scale_pinned,omegaHaarCompletion_neg_pinned,
    omegaPinnedRealScale,omegaRealScale,omegaPinnedRealNeg,neg_mul,one_mul]

def dataProbe (p : N) (c : Child (r248Arity reference)) : H p → H p :=
  probeMap p (point p c r173RotationOne) (midpoint p (point p c V) (point p c V₂))

theorem dataProbe_add (p : N) (c : Child (r248Arity reference)) (x z : H p) :
    dataProbe p c (A p x z) = A p (dataProbe p c x) (dataProbe p c z) :=
  probe_add p _ _ x z

theorem actual_data_attains_floor (p : N) (c : Child (r248Arity reference)) (b₀ b₁ : H p)
    (h₀ : B p (point p c r173RotationOne) b₀ = 𝟘)
    (h₁ : B p (point p c r173RotationOne) b₁ = 𝟘) :
    let y := point p c r173RotationOne
    let u := point p c V
    let v := point p c V₂
    L p (dataProbe p c (A p b₀ y)) u = ofQ floorError ∧
    L p (dataProbe p c (A p b₀ (G p y))) (G p u) = ofQ floorError ∧
    L p (dataProbe p c (A p b₁ y)) v = ofQ floorError ∧
    L p (dataProbe p c (A p b₁ (G p y))) (G p v) = ofQ floorError := by
  dsimp only
  unfold dataProbe
  have hy := point_unit p c r173RotationOne r173Rotation_one_unit
  rw [probe_plus p _ _ _ h₀ hy,probe_plus p _ _ _ h₁ hy,
    probe_minus p _ _ _ h₀ hy,probe_minus p _ _ _ h₁ hy,
    signed_distance,signed_distance,midpoint_distance_left,midpoint_distance_right,target_distance]
  unfold h floorError
  rw [ofQ_mul]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem disjoint_driver_invisible (p : N) (d b : ParallelClockWord.Block)
    (hd : ParallelClockWord.apart d b) (x y : H p)
    (hx : ParallelClockWord.inBlock p d x) (hy : ParallelClockWord.inBlock p b y) :
    B p y x = 𝟘 := by
  rw [omegaHaarCompletion_pair_comm]
  exact ParallelClockWord.orthogonal_blocks p d b hd x y hx hy

end LocalStar.Rootless.ChordDataSharpness
