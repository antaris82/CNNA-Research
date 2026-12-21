import Phase3_0250.CL160ReturnForm
import Phase3_0250.CL160NativeOutletLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
namespace CNNA.ClosedReturn

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion

variable (p : N) (c : Ports) (b : TreeN)
local notation "a" => cl104A b
local notation "T" => round p c b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c
local notation "G" => gauge p c b
local notation "Y" => fresh p c

def outputEnergy (z : V p) (n : TreeN) : F := Y (U (s n) z) * Y (U (s n) z)

theorem active_nonnegative (z : V p) : 𝟘 ≤ X z :=
    c109_add_nonneg (c109_mul_self_nonneg _) (c109_mul_self_nonneg _)

theorem debit (z : V p) (hz : clean p c z) (n : TreeN) :
    X (U (s n) z) + outputEnergy p c b z n = X (U n z) :=
    active_ledger p c b _ (clean_orbit p c b z hz n).1

theorem active_next (z : V p) (hz : clean p c z) (n : TreeN) :
    X (U (s n) z) ≤ X (U n z) := by
    have e : 𝟘 ≤ outputEnergy p c b z n := c109_mul_self_nonneg _
    have h := TreeR.add_le_add_left (X (U (s n) z)) e
    rw [add_zero,debit p c b z hz n] at h
    exact h

theorem signal_bound (z : V p) (hz : clean p c z) (n : TreeN) :
    outputEnergy p c b z n ≤ X (U n z) := by
    have h := TreeR.add_le_add_right (outputEnergy p c b z n) (active_nonnegative p c (U (s n) z))
    rw [zero_add,debit p c b z hz n] at h
    exact h

theorem active_later (z : V p) (hz : clean p c z) {m n : TreeN} (h : TreeN.PathLE m n) :
    X (U n z) ≤ X (U m z) := by
    have drop (j : TreeN) : X (U (m+j) z) ≤ X (U m z) := by
        induction j with
        | nil =>
            change X (U (m+o) z) ≤ _
            rw [TreeN.add_zero]
            exact TreeR.le_refl _
        | cons d j ih =>
            cases d
            change X (U (m+s j) z) ≤ _
            rw [TreeN.add_succ]
            exact TreeR.le_trans (active_next p c b z hz _) ih
    have e := drop (TreeN.diff m n)
    rw [TreeN.add_diff h] at e
    exact e

theorem even_envelope (z : V p) (hz : clean p c z) (n : TreeN) :
    a * X (U (n+n) z) ≤ cl104Pow (nativeOutletSurvival b) n * (G z + G z) := by
    have e := gauge_bound p c b (U (n+n) z)
    rw [gauge_orbit p c b z hz,doubled_power,← left_distrib] at e
    exact e

theorem drains (z : V p) (hz : clean p c z) :
    ConvergesTo (fun n => X (U n z)) 𝟘 := by
    have ha := native_outlet_amplitude_pos b
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x := a) (Or.inr ha)
    have hlim := TreeR.converges_mul (fixed_tail_limit b) (omegaRealConverges_constant ((G z + G z)*i))
    rw [zero_mul] at hlim
    intro k
    obtain ⟨m,hm⟩ := hlim k
    refine ⟨m+m,?_⟩
    intro n hn
    have e := even_envelope p c b z hz m
    have e' : X (U (m+m) z) ≤ cl104Pow (nativeOutletSurvival b) m * ((G z + G z)*i) := by
        apply TreeR.le_of_not_lt
        intro h
        have h' := TreeR.mul_lt_mul_of_pos_left ha h
        rw [← mul_assoc (cl104Pow _ _) _ i,mul_comm _ i,← mul_assoc a i,hi,one_mul] at h'
        exact TreeR.not_lt_of_le e h'
    have hq := ofQ_le_ofQ (eps_nonneg (K := QStar) k)
    rw [ofQ_zero] at hq
    exact ⟨TreeR.le_trans (active_later p c b z hz hn) (TreeR.le_trans e' (hm m (TreeN.le_refl _)).1),
        c109_add_nonneg (active_nonnegative p c _) hq⟩

theorem total_emitted (z : V p) (hz : clean p c z) :
    ConvergesTo (emitted p c b z) (X z) := by
    have h : emitted p c b z = fun n => X z + -(X (U n z)) := by
        funext n
        have q := congrArg (fun w => w + -(X (U n z))) (orbit_ledger p c b z hz n)
        rw [c109_add_neg_cancel_left] at q
        exact q
    have ht := TreeR.converges_add (omegaRealConverges_constant (X z)) (TreeR.converges_neg (drains p c b z hz))
    rw [neg_zero,add_zero] at ht
    rw [h]
    exact ht

theorem below_threshold (z : V p) (hz : clean p c z) (t : F) (ht : 𝟘 < t) :
    ∃ m, ∀ n, TreeN.PathLE m n → outputEnergy p c b z n < t := by
    obtain ⟨w,hw,hw'⟩ := TreeR.exists_rat_between ht
    rw [← ofQ_zero] at hw
    obtain ⟨k,hk⟩ := TOField.exists_eps_lt (TreeR.lt_of_ofQ_lt hw)
    obtain ⟨m,hm⟩ := drains p c b z hz k
    refine ⟨m,?_⟩
    intro n hn
    have he := (hm n hn).1
    rw [zero_add] at he
    exact TreeR.lt_of_le_of_lt (TreeR.le_trans (signal_bound p c b z hz n) he)
        (TreeR.lt_trans (ofQ_lt_ofQ hk) hw')

end CNNA.ClosedReturn
