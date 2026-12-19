import NativeClosedReturnDraft

/- ChatGPT draft for CL-180. Both transition probes use the same return,
   the same two observation times and the outgoing arm of the second site. -/
open CSR CRing TField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling CNNA.ClosedReturn
namespace CNNA.O6TwoGapReturn

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale

set_option maxHeartbeats 600000
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g
local notation "Y" => ffLateralOut p h
local notation "U" => cl104U p g c.k
local notation "a" => cl104A b
local notation "q" => cl104Beta b
local notation "T" => round p c b

theorem gaps (r : F) :
    ffO6ArmLevel r (s o) = ffO6ArmLevel r o + (r+r) ∧
    ffO6ArmLevel r (s (s o)) = ffO6ArmLevel r o + ((r+r)+(r+r)) := by
  exact ⟨ff_o6_vac_arm_step r o, by
    rw [ff_o6_vac_arm_step,ff_o6_vac_arm_step,add_assoc]⟩

def window (w z : V p) : F :=
    B p w (T z)*B p w (T z) + B p w (T (T z))*B p w (T (T z))

def up (k : TreeN) : F := window p c b (Y k) (Y o)
def down (k : TreeN) : F := window p c b (Y o) (Y k)

theorem reverse_zero (j : TreeN) : down p c b j = 𝟘 := by
    have h₁ := right_slot p c b (Y j)
    have h₂ := right_slot p c b (T (Y j))
    rw [cl104_gWV] at h₁
    rw [right_inlet,cl104_gWV] at h₂
    change slot p c (T (Y j))*slot p c (T (Y j)) +
      slot p c (T (T (Y j)))*slot p c (T (T (Y j))) = 𝟘
    rw [h₁,h₂,mul_zero,add_zero]

theorem right_age (z : V p) (j : TreeN) :
    B p (Y (s (s j))) (T z) = B p (Y (s j)) z := by
    have hf := ff_lateral_other_cut_fixed p g true c.g.secondOut (Ne.symm c.g.outOut)
        (Ne.symm c.g.inOut) (Y (s j))
    rw [show omegaHaarCompletion_reminimize p (ffBufferRead c.g.first.node c.g.first.arity
        c.g.secondOut) (Y (s j)) = Y (s j) from ff_buffer_read_same p c.g.first.node
        c.g.first.arity c.g.secondOut (s j)] at hf
    have ht := ff_lateral_limit_pair p g true (Y (s j)) z
    rw [hf] at ht
    exact (retained p c b (ffLateralLimit p g true z) j).2.trans ht

theorem slot_reads :
    fresh p c (T (Y o)) = a ∧ fresh p c (T (T (Y o))) = q*(a*(-q)) := by
    have hb : bank p c (Y o) = 𝟘 := cl104_gUV p h c.k c.lo o
    have hr : record p c (Y o) = 𝟘 :=
      ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut
        (fun e => c.g.outOut (congrArg Child.idx e)) (s o) o
    have hs : slot p c (Y o) = 𝟙 := cl104_gVV p h o
    have h₁ := round_reads p c b (Y o)
    have h₂ := (round_reads p c b (T (Y o))).2.1
    unfold drive at h₁ h₂
    rw [hb,hr,hs] at h₁
    rw [h₁.2.2,h₁.1,right_slot,cl104_gWV] at h₂
    simp only [mul_zero,mul_one,neg_zero,add_zero,zero_add] at h₁ h₂
    exact ⟨h₁.2.1,h₂⟩

theorem forward_weights :
    up p c b (s o) = a*a + (q*(a*(-q)))*(q*(a*(-q))) ∧
    up p c b (s (s o)) = a*a := by
    obtain ⟨h₁,h₂⟩ := slot_reads p c b
    unfold ClosedReturn.fresh at h₁ h₂
    unfold up window
    rw [right_age,right_age,cl104_gVVne p h (s o) o (by decide +kernel),
        h₁,h₂,mul_zero,zero_add]
    exact ⟨rfl,rfl⟩

theorem test :
    𝟘 < up p c b (s o) ∧ 𝟘 < up p c b (s (s o)) ∧
    down p c b (s o) = 𝟘 ∧ down p c b (s (s o)) = 𝟘 ∧
    ∀ t : F, up p c b (s o) ≠ down p c b (s o)*t ∧
      up p c b (s (s o)) ≠ down p c b (s (s o))*(t*t) := by
    obtain ⟨h₁,h₂⟩ := forward_weights p c b
    have ha := native_outlet_amplitude_pos b
    have hp := TreeR.mul_pos ha ha
    have hl := TreeR.add_le_add_left (a*a) (omegaReal_square_nonneg (q*(a*(-q))))
    rw [add_zero] at hl
    have hx := TreeR.lt_of_lt_of_le hp hl
    rw [h₁,h₂,reverse_zero,reverse_zero]
    refine ⟨hx,hp,rfl,rfl,?_⟩
    intro t
    rw [zero_mul,zero_mul]
    exact ⟨fun e => TreeR.lt_irrefl _ (e ▸ hx), fun e => TreeR.lt_irrefl _ (e ▸ hp)⟩

def mixed (x y : F) : V p := A p (S p x U) (S p y (Y o))

theorem mixed_fresh (x y : F) :
    fresh p c (T (mixed p c x y)) = q*(a*x)+a*y := by
    have hr : B p (X (s o)) (Y o) = 𝟘 :=
      ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondOut
        (fun e => c.g.outOut (congrArg Child.idx e)) (s o) o
    have hu : B p U (Y o) = 𝟘 := cl104_gUV p h c.k c.lo o
    have hv : B p (Y o) U = 𝟘 := cl104_gVU p h c.k c.lo o
    rw [(round_reads p c b _).2.1]
    unfold drive bank record slot mixed
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
      cl104_gUU,cl104_gVV,cl104_gVU p g c.k c.ko,hr,hu,hv,
      mul_zero,mul_one,neg_zero,add_zero,zero_add]

def mixedSquare (x y : F) : F :=
    B p (Y (s (s o))) (T (T (mixed p c x y))) *
    B p (Y (s (s o))) (T (T (mixed p c x y)))

theorem mixed_square (x y : F) :
    mixedSquare p c b x y = (q*(a*x)+a*y)*(q*(a*x)+a*y) := by
    unfold mixedSquare
    rw [right_age]
    change fresh p c (T (mixed p c x y)) * fresh p c (T (mixed p c x y)) = _
    rw [mixed_fresh]

theorem sign_contrast (x y : F) :
    mixedSquare p c b x y + -(mixedSquare p c b x (-y)) =
      ((𝟙+𝟙)*(𝟙+𝟙))*(a*a*q*x*y) := by
    rw [mixed_square,mixed_square]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let l := PE.var (s (s (s o)))
    let m := j*(i*k)+i*l
    let n := j*(i*k)+i*(-l)
    have hh : polyCheck (m*m + -(n*n))
        (((PE.one+PE.one)*(PE.one+PE.one))*(i*i*j*k*l)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,q,x,y]) hh

theorem opposite_signs :
    (-q)*(-q) = q*q ∧ mixedSquare p c b 𝟙 (-q) = 𝟘 ∧
    mixedSquare p c b 𝟙 q ≠ 𝟘 := by
    rw [mixed_square,mixed_square,mul_one,mul_comm q a,mul_neg a q,add_neg_cancel,mul_zero]
    have ha := native_outlet_amplitude_pos b
    have hu : a ≠ 𝟘 := fun e => TreeR.lt_irrefl _ (e ▸ ha)
    have ht : (𝟙 : F) + 𝟙 ≠ 𝟘 := by
      have hh := TreeR.add_lt_add_right (𝟙 : F) (TreeR.zero_lt_one (K := QStar))
      rw [zero_add] at hh
      have hx := TreeR.lt_trans TreeR.zero_lt_one hh
      exact fun e => TreeR.lt_irrefl _ (e ▸ hx)
    have hm := TreeR.mul_ne_zero' ht (TreeR.mul_ne_zero' hu (cl104_beta_ne_zero b))
    rw [right_distrib,one_mul] at hm
    exact ⟨by rw [neg_mul,mul_neg,neg_neg],rfl,TreeR.mul_ne_zero' hm hm⟩

end CNNA.O6TwoGapReturn
