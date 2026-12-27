import Phase3_0269.ExteriorChoice

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.JointStep
namespace CNNA.ExteriorChoice
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "D" => r173RotationNorm
variable (b : TreeN)

theorem input_eq (v w : State) (hx : D v.x = D w.x)
        (hn : D (step b (rotor b) v).x = D (step b (rotor b) w).x)
        (ho : D ((step b (rotor b) v).stored o) = D ((step b (rotor b) w).stored o)) :
        D (v.inlet o) = D (w.inlet o) := by
    have ha := one_tick_balance b _ (rotor_unit b) v
    rw [hn,ho,one_tick_balance b _ (rotor_unit b),hx] at ha
    have hh := congrArg (fun t => (t + -D w.x)) ha
    rw [c109_add_neg_cancel_left,c109_add_neg_cancel_left] at hh
    exact hh.symm

def atTick (d : Bool) := run b (rotor b) (start b d)

theorem input_at (k : TreeN) (hx : D (atTick b false k).x = D (atTick b true k).x)
        (hn : D (atTick b false (s k)).x = D (atTick b true (s k)).x)
        (ho : D (pulse b (rotor b) (start b false) k) = D (pulse b (rotor b) (start b true) k)) :
        D ((atTick b false k).inlet o) = D ((atTick b true k).inlet o) :=
    input_eq b _ _ hx hn ho

theorem t1 (d : Bool) : atTick b d (s o) = step b (rotor b) (start b d) := rfl
theorem t2 (d : Bool) : atTick b d (s (s o)) = step b (rotor b) (step b (rotor b) (start b d)) := rfl

theorem same_incoming :
        D ((start b false).inlet o) = D ((start b true).inlet o) ∧
        D ((start b false).inlet (s o)) = D ((start b true).inlet (s o)) ∧
        D ((start b false).inlet (s (s o))) = D ((start b true).inlet (s (s o))) := by
    have hx : D (atTick b false o).x = D (atTick b true o).x := by
        change D (start b false).x = D (start b true).x
        rw [same_source,same_source]
    have hn : D (atTick b false (s (s (s o)))).x = D (atTick b true (s (s (s o)))).x := by
        unfold atTick
        rw [terminal,terminal]
        rfl
    obtain ⟨h₁,h₂⟩ := identical_active b
    obtain ⟨hf,hm,hl⟩ := identical_output b
    obtain ⟨fl,fm,ff⟩ := delivered b false
    obtain ⟨tr,tm,tf⟩ := delivered b true
    have e₁ : D (atTick b false (s o)).x = D (atTick b true (s o)).x := by
        rw [t1,t1]
        exact h₁
    have e₂ : D (atTick b false (s (s o))).x = D (atTick b true (s (s o))).x := by
        rw [t2,t2]
        exact h₂
    have u₀ := input_at b o hx e₁ (by rw [fl,tr,hf])
    have u₁ := input_at b (s o) e₁ e₂ (by rw [fm,tm,hm])
    have u₂ := input_at b (s (s o)) e₂ hn (by rw [ff,tf,hl])
    rw [t1,t1,approaching,approaching] at u₁
    rw [t2,t2,approaching,approaching,approaching,approaching] at u₂
    exact ⟨u₀,u₁,u₂⟩

end CNNA.ExteriorChoice
