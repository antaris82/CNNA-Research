import Phase3_0251.CR270e0dabSwitchArea
import Phase3_0213.CL100Selection
import Phase3_0171.GenesisJointGateLaws
import Phase3_0190.GenesisFoilSelectionNoGo

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PairedRadiation

namespace CNNA.IntrinsicOrder

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
set_option maxHeartbeats 140000
set_option maxRecDepth 8192
variable (p : N) (c : Ports) (b : TreeN)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "X" => ffLateralOut p g (s o)
local notation "Y" => ffLateralOut p h (s o)
local notation "U" => cl104U p g c.k
local notation "T" => run p c b
local notation "R" => run p (swap c) b
local notation "a" => cl104A b
local notation "q" => cl104Beta b

def reflect : V p → V p := ffJointSwap p (D p X Y)

local notation "J" => reflect p c

theorem isometry (x y : V p) : B p (J x) (J y) = B p x y := by
    apply ff_joint_swap_pair
    simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        cl104_gVV,cross,rev_cross,neg_zero,add_zero,zero_add,neg_neg]

theorem selfAdjoint (x y : V p) : B p x (J y) = B p (J x) y :=
    ff_joint_swap_selfAdjoint p _ _ _

theorem twice (z : V p) : J (J z) = z := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [selfAdjoint,isometry]

theorem axis_left : J X = Y :=
    ff_joint_swap_left p X Y (cl104_gVV p g _) (rev_cross p c _ _)

theorem axis_right : J Y = X := by
    have hh := twice p c X
    rw [axis_left] at hh
    exact hh

theorem bank : J U = U :=
    ff_joint_swap_pass p X Y U (cl104_gVU p g c.k c.ko _) (cl104_gVU p h c.k c.lo _)

theorem exchange (z : V p) :
    atOut p c (J z) o = ((atOut p c z o).2,(atOut p c z o).1) := by
    unfold atOut
    rw [selfAdjoint,selfAdjoint,axis_left,axis_right]

theorem initial_state :
    T U = A p (S p a (A p (S p a U) (S p q Y))) (S p q X) := by
    have hx : ewBridgeOutletStep p h c.k b X = X := by
        apply RetentionFeedback.unit_on_axis p _ _ (cl104_gVV p g _)
        · rw [cl104_step_pair p h c.k c.lo,cl104_gVV]
        · exact (cross_read p h c.k c.lo b X c.g.first.out c.g.outOut c.g.outIn c.ko (s o)).trans
            (cl104_gVV p g _)
    have hu : ewBridgeOutletStep p h c.k b U = A p (S p a U) (S p q Y) :=
        cl104_step_u p h c.k c.lo c.li b
    rw [run,cl104_step_u p g c.k c.ko c.ki,cl104_step_add p h c.k,cl104_step_scale p h c.k,
        cl104_step_scale p h c.k,hu,hx]

theorem reverse_state :
    R U = A p (S p a (A p (S p a U) (S p q X))) (S p q Y) :=
    initial_state p (swap c) b

theorem exchange_whole : J (T U) = R U := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    rw [initial_state,reverse_state,selfAdjoint]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        ← selfAdjoint,bank,axis_left,axis_right]

theorem first_distinct : T U ≠ R U := by
    intro he
    have hf := (forward p c b U (bank_empty p c)).1
    have hr := (backward p c b U (bank_empty p c)).1
    rw [cl104_gUU,mul_one] at hf hr
    have hxy : (q,a*q) = (a*q,q) :=
        hf.symm.trans ((congrArg (fun z => atOut p c z o) he).trans hr)
    have hw := cross_formula b q q
    rw [← hxy] at hw
    unfold PairedRadiation.wedge at hw
    dsimp only at hw
    rw [mul_comm q,add_neg_cancel] at hw
    have hq := TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b)
    exact TreeR.mul_ne_zero' hq hq hw.symm

theorem no_total_order (choose : V p → Bool) :
    choose (J U) ≠ Bool.not (choose U) :=
    fun he => c100_no_fixed_selector J choose U (bank p c) he

theorem no_symmetric_step (f : V p → V p) (hc : J (f U) = f (J U)) :
    f U ≠ T U ∧ f U ≠ R U := by
    rw [bank] at hc
    constructor
    · intro he
      rw [he,exchange_whole] at hc
      exact first_distinct p c b hc.symm
    · intro he
      rw [he,← exchange_whole,twice,exchange_whole] at hc
      exact first_distinct p c b hc

theorem no_delayed_choice (f : V p → V p) (hc : ∀ z, J (f z) = f (J z)) (n : TreeN) :
    let z := UnaryPath.iterate f n U
    J z = z ∧ (atOut p c z o).1 = (atOut p c z o).2 ∧
        ∀ choose : V p → Bool, choose (J z) ≠ Bool.not (choose z) := by
    intro z
    have hz : J z = z := ff_foil_fixed_symmetry_orbit f J U hc (bank p c) n
    refine ⟨hz,?_,fun choose hflip => c100_no_fixed_selector J choose z hz hflip⟩
    have hh := exchange p c z
    rw [hz] at hh
    exact congrArg Prod.fst hh

theorem unequal_components (x : F) (hx : x ≠ 𝟘) : x ≠ a*x := by
    intro he
    have hh : (x,a*x) = (a*x,x) := Prod.ext he he.symm
    have hw := cross_formula b x x
    rw [← hh] at hw
    unfold PairedRadiation.wedge at hw
    dsimp only at hw
    rw [mul_comm x,add_neg_cancel] at hw
    have hq := TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b)
    exact TreeR.mul_ne_zero' hq (TreeR.mul_ne_zero' hx hx) hw.symm

theorem fixed_read (z : V p) (hz : J z = z) :
    (atOut p c z o).1 = (atOut p c z o).2 := by
    have hh := exchange p c z
    rw [hz] at hh
    exact congrArg Prod.fst hh

theorem asymmetric_outputs (z : V p) (he : emptySlots p c z) (hu : B p U z ≠ 𝟘) :
    J (T z) ≠ T z ∧ J (R z) ≠ R z := by
    have hn := unequal_components b (q*B p U z) (TreeR.mul_ne_zero' (cl104_beta_ne_zero b) hu)
    constructor
    · intro hfix
      have hh := fixed_read p c _ hfix
      rw [(forward p c b z he).1] at hh
      exact hn hh
    · intro hfix
      have hh := fixed_read p c _ hfix
      rw [(backward p c b z he).1] at hh
      exact hn hh.symm

theorem no_first_contact (f : V p → V p) (hc : ∀ z, J (f z) = f (J z)) (n : TreeN) :
    let z := UnaryPath.iterate f n U
    emptySlots p c z → B p U z ≠ 𝟘 → f z ≠ T z ∧ f z ≠ R z := by
    intro z he hu
    have hz : J z = z := ff_foil_fixed_symmetry_orbit f J U hc (bank p c) n
    have hnext : J (f z) = f z := (hc z).trans (congrArg f hz)
    have hboth := asymmetric_outputs p c b z he hu
    constructor
    · intro ha
      rw [ha] at hnext
      exact hboth.1 hnext
    · intro ha
      rw [ha] at hnext
      exact hboth.2 hnext

theorem scaled_bank (u : F) (hu : u ≠ 𝟘) :
    let z := S p u U
    J z = z ∧ J (T z) ≠ T z ∧ J (R z) ≠ R z := by
    intro z
    have hx (j : TreeN) : B p (ffLateralOut p g j) z = 𝟘 := by
        rw [show z = S p u U from rfl,omegaHaarCompletion_pair_scale_right,
            cl104_gVU p g c.k c.ko,mul_zero]
    have hy (j : TreeN) : B p (ffLateralOut p h j) z = 𝟘 := by
        have h0 : B p (ffLateralOut p h j) U = 𝟘 := cl104_gVU p h c.k c.lo _
        rw [show z = S p u U from rfl,omegaHaarCompletion_pair_scale_right,h0,mul_zero]
    refine ⟨ff_joint_swap_pass p X Y z (hx _) (hy _),asymmetric_outputs p c b z ⟨hx o,hy o⟩ ?_⟩
    rw [show z = S p u U from rfl,omegaHaarCompletion_pair_scale_right,cl104_gUU,mul_one]
    exact hu

end CNNA.IntrinsicOrder
