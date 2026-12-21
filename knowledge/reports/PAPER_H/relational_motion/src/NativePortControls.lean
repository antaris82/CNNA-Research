import FirstEventTreeN
import OmegaCellTreeN

open CSR CRing TreeN CNNA.FirstEventTreeN CNNA.TreeCellCoordinates

namespace CNNA.NativePortControls

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "d" => TreeN.two
local notation "t" => s d
local notation "f" => s t
local notation "Zₙ" => TreeZ.ofN
local infix:50 " ≤ₚ " => TreeN.PathLE

theorem address_origin : address (𝟘 : TreeZ)=o := rfl
theorem address_plus_one : address (Zₙ u)=d := rfl
theorem address_minus_one : address (-Zₙ u)=u := rfl
theorem address_plus_two : address (Zₙ d)=f := rfl
theorem address_minus_two : address (-Zₙ d)=t := rfl
theorem step_origin_forward : nextAddress o=d := rfl
theorem step_origin_backward : prevAddress o=u := rfl
theorem step_from_minus_one : nextAddress u=o := rfl
theorem step_from_plus_one : prevAddress d=o := rfl
theorem step_from_minus_two : nextAddress t=u := rfl
theorem step_from_plus_two : prevAddress f=d := rfl
theorem radius_origin : radiusPath o=o := rfl
theorem radius_first_pair : radiusPath d=u ∧ radiusPath u=u := ⟨rfl,rfl⟩
theorem window_origin : windowPaths o=[o] := rfl
theorem window_first : windowPaths u=[d,o,u] := rfl
theorem window_second : windowPaths d=[f,d,o,u,t] := rfl

theorem robust_positive : Locked f u d := by decide +kernel
theorem robust_equal_boundary_fails : ¬ Locked t u d := by decide +kernel
theorem robust_symmetric_fails : ¬ Locked d d o := by decide +kernel
theorem exclusive_single_unit_left : Exclusive u u u o := by unfold Exclusive; decide +kernel
theorem exclusive_double_hit_fails : ¬ Exclusive u u u u := by unfold Exclusive; decide +kernel
theorem odd_budget_first_unit : ∀ l r : TreeN, l+r=u → Exclusive u u l r :=
    (universal_read_iff (zero_lt_succ o) (zero_lt_succ o)).mpr rfl

theorem prefix_no_hit : hitPrefix (fun _ => false) t=o := rfl
theorem prefix_hit : hitPrefix (fun _ => true) u=u := rfl
theorem pulse_first_stage : (pulse (fun _ => true)).scan d=u := rfl
theorem pulse_no_event : ¬ Fires (pulse (fun _ => false)) := by
    intro h
    obtain ⟨_,e⟩ := (pulse_iff _).mp h
    cases e

end CNNA.NativePortControls
