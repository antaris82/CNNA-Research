import NativeFutureComplementDraft
import NativeOutletLimitDraft

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless LocalStar.SComplex PolyId
open CNNA.FutureComplement CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
namespace CNNA.CancellationTime
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "R" => nativeOutletSurvival

theorem pow_square (r : F) (n : TreeN) :
    cl104Pow r n * cl104Pow r n = cl104Pow (r*r) n := by
    induction n with
    | nil => change (𝟙 : F)*𝟙 = 𝟙; exact mul_one _
    | cons h n ih =>
        cases h
        change (r*cl104Pow r n)*(r*cl104Pow r n) = (r*r)*cl104Pow (r*r) n
        rw [mul_mul_mul_comm,ih]


variable (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
variable (ho : k.idx ≠ g.out.idx) (hi : k.idx ≠ g.inlet.idx)

def cost (b n : TreeN) : F :=
    B p (seen p g k b (cl104U p g k) n) (seen p g k b (cl104U p g k) n)

include ho hi in
theorem cost_mass (b n : TreeN) :
    cost p g k b n = sumRL (omegaChildPrefix n) (outletMass (R b)) := by
    unfold cost
    rw [bank_cost p g k b ho hi,pow_square,outlet_mass_prefix,native_outlet_survival_value,ofQ_mul,← cl104_a_rational]

include ho hi in
theorem fast_cost :
    ConvergesTo (fun b => cost p g k b (r248Arity b)) 𝟘 := by
    rw [show (fun b => cost p g k b (r248Arity b)) =
        (fun b => sumRL (omegaChildPrefix (r248Arity b)) (outletMass (R b))) from
            funext (fun b => cost_mass p g k ho hi b _)]
    exact fast_window_mass_limit

include ho hi in
theorem critical_cost :
    ∃ m, ∀ b, TreeN.PathLE m b → 𝟙 + -ofQ (inv sixteenQ) ≤
        cost p g k b (r248Arity b * r248Arity b) := by
    obtain ⟨m,hm⟩ := critical_window_lower
    exact ⟨m,fun b hb => by rw [cost_mass p g k ho hi]; exact hm b hb⟩

include ho hi in
theorem fixed_arity_cost (b : TreeN) :
    ConvergesTo (fun n => cost p g k b n) 𝟙 := by
    rw [show (fun n => cost p g k b n) = (fun n => sumRL (omegaChildPrefix n)
        (outletMass (R b))) from funext (fun n => cost_mass p g k ho hi b n)]
    exact fixed_arity_mass_limit b

end CNNA.CancellationTime
