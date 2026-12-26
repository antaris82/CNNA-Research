import Phase3_0264.FullReturn
import Phase3_0264.TailLedger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (Ports)
open CNNA.ClosedReturn
open CNNA.TailLedger (balance incoming one_step)

namespace CNNA.FullReturn

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
variable (p : N) (c : Ports) (b : TreeN)
local notation "T" => round p c b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c
local notation "I" => slot p c
local notation "Y" => fresh p c
local notation "J" => emitted p c b

theorem net_limit (z : V p) :
    ConvergesTo (fun n => J z n + -incoming p c b z n) (X z) := by
    have h (n : TreeN) : J z n + -incoming p c b z n = X z + -X (U n z) := by
        have h₁ := congrArg (fun q => q + -incoming p c b z n) (balance p c b z n)
        rw [add_assoc,add_assoc,add_neg_cancel,add_zero] at h₁
        rw [← h₁,c109_add_neg_cancel_left]
    have he := TreeR.converges_add (omegaRealConverges_constant (X z))
        (TreeR.converges_neg (full_decay p c b z))
    rw [neg_zero,add_zero] at he
    simp only [h]
    exact he

theorem no_dark_stock (z : V p) (hz : ∀ i, Y (U (s i) z) = 𝟘) : X z = 𝟘 := by
    have lower (n : TreeN) : X z ≤ X (U n z) := by
        induction n with
        | nil => exact TreeR.le_refl _
        | cons j n ih =>
            cases j
            have he := one_step p c b (U n z)
            have hy : Y (T (U n z)) = 𝟘 := hz n
            rw [hy,zero_mul,add_zero] at he
            have hh := TreeR.add_le_add_left (X (U n z)) (c109_mul_self_nonneg (I (U n z)))
            rw [add_zero,← he] at hh
            exact TreeR.le_trans ih hh
    refine TreeR.le_antisymm (TreeR.le_of_forall_le_add_eps ?_) (active_nonnegative p c z)
    intro k
    obtain ⟨n,hn⟩ := full_decay p c b z k
    exact TreeR.le_trans (lower n) (hn n (TreeN.le_refl _)).1

theorem dark_stock_later (z : V p) (hz : ∀ i, Y (U (s i) z) = 𝟘) (n : TreeN) :
    X (U n z) = 𝟘 ∧ I (U n z) * I (U n z) = 𝟘 := by
    have hf (m : TreeN) : X (U m z) = 𝟘 := by
        apply no_dark_stock p c b
        intro i
        rw [← orbit_time,TreeN.add_succ,hz]
    have he := one_step p c b (U n z)
    have hy : Y (T (U n z)) = 𝟘 := hz n
    have hx : X (T (U n z)) = 𝟘 := hf (s n)
    rw [hf n,hx,hy,zero_mul,zero_add,zero_add] at he
    exact ⟨hf n,he.symm⟩

end CNNA.FullReturn
