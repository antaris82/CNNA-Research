import Phase3_0265.Res17Uniform

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (pilot loaded)
open CNNA.ContactTreeN (turn)
open CNNA.DurationBound (gap)
open CNNA.Radiative

namespace CNNA.RadiativeBound

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "H" => bank p c.toPorts
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "O" => orbit p c b
local notation "P" => contact p c
local notation "G" => step p c b
local notation "R" => fresh p c.toPorts
local notation "J" => occupation p c
local notation "Y" => record p c.toPorts
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "Z" => TailLedger.incoming p c.toPorts b
local notation "q" => cl104Beta b
local notation "a" => cl104A b
local notation "f" => DurationBound.four
local notation "w" => q*q

local notation "Q" => loaded p c
local notation "W" => ffLateralOut p c.g.second

theorem at_rest (r u : F) :
    H (Q r u) = 𝟘 ∧ Y (Q r u) = 𝟘 ∧ I (Q r u) = 𝟘 := by
    have hh := at_slot p c r u 𝟘
    dsimp only [arrived] at hh
    rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero] at hh
    exact ⟨hh.2.2.2.1,hh.2.2.2.2.1,hh.2.2.1⟩

theorem no_feed (r u : F) (z : V p) (n : TreeN) :
    Z (A p (Q r u) z) n = Z z n := by
    have hf (k : TreeN) : U k (Q r u) = Q r u := by
        induction k with
        | nil => rfl
        | cons h j ih =>
            change T (U j _) = _
            rw [ih,LoadedContact.round_fixes]
    induction n with
    | nil => rfl
    | cons h j ih =>
        cases h
        have ha : I (U j (A p (Q r u) z)) = I (U j z) := by
            rw [TailLedger.orbit_add,hf]
            change B p (W o) (A p (Q r u) (U j z)) = _
            rw [omegaHaarCompletion_pair_add_right,show B p (W o) (Q r u) = 𝟘 from
                (at_rest p c r u).2.2,zero_add]
            rfl
        rw [TailLedger.incoming,TailLedger.incoming,ih,ha]

theorem inlet_budget (z : V p) (n : TreeN) : Z z n ≤ E p z + E p z := by
    have hn := omegaHaarCompletion_energy_nonneg p z
    cases n with
    | nil => exact plus_nn hn hn
    | cons h n =>
        cases h
        change Z z (s n) ≤ _
        have hf : r170OrthonormalFrame p (W o) (W (s o)) :=
            ⟨cl104_gVV _ _ _,cl104_gVV _ _ _,cl104_gVVne _ _ _ _ (by decide +kernel)⟩
        have hs : I z * I z ≤ E p z :=
            TreeR.le_trans (add_bound (omegaReal_square_nonneg (B p (W (s o)) z))) (frame_bound p z _ _ hf)
        rw [ClockInlet.supply]
        obtain ⟨ha,hb⟩ := ClockCharge.release_budget p (ClockInlet.inlet c.g.second) z n
        exact TreeR.add_le_add hs (TreeR.le_trans ha hb)

def cap (m : F) := (f*w+(w+w))+(f*f+f*w)*(f*m*m)
def envelope (m : F) := (f*w+w*w)+(cap b m + cap b m)

theorem capped (x : V p) (m : F) (hm : E p x ≤ m) : price p c b x ≤ cap b m := by
    let l := mode p c.g.first c.l (s (s o))
    have hf : r170OrthonormalFrame p l L :=
        ⟨LoadedContact.same _ _ _,LoadedContact.same _ _ _,LoadedContact.apart p c (by decide +kernel)⟩
    have hu : pilot p c x * pilot p c x ≤ m :=
        TreeR.le_trans (add_bound (omegaReal_square_nonneg (B p L x))) (TreeR.le_trans (frame_bound p x _ _ hf) hm)
    have h₁ := TreeR.mul_le_mul_of_nonneg_left (omegaHaarCompletion_energy_nonneg p x)
        (TreeR.mul_le_mul_of_nonneg_left four_nn hu)
    rw [mul_comm (E p x),mul_comm (E p x)] at h₁
    have h₂ := TreeR.mul_le_mul_of_nonneg_left
        (times_nn four_nn (TreeR.le_trans (omegaHaarCompletion_energy_nonneg p x) hm)) hm
    exact TreeR.add_le_add_left _ (TreeR.mul_le_mul_of_nonneg_left
        (plus_nn (omegaReal_square_nonneg f) (times_nn four_nn (omegaReal_square_nonneg q))) (TreeR.le_trans h₁ h₂))

theorem initial (r u : F) (z : V p) :
    lyap p c b (A p (Q r u) z) ≤ (f*w+w*w)*E p z := by
    obtain ⟨hh,hy,_⟩ := at_rest p c r u
    have hs : H (A p (Q r u) z) = H z := by
        unfold bank at hh ⊢
        rw [omegaHaarCompletion_pair_add_right,hh,zero_add]
    have ht : Y (A p (Q r u) z) = Y z := by
        unfold record at hy ⊢
        rw [omegaHaarCompletion_pair_add_right,hy,zero_add]
    have hx := FullReturn.active_bound p c.toPorts z
    have he : H z * H z ≤ E p z := TreeR.le_trans (add_bound (omegaReal_square_nonneg (Y z))) hx
    unfold lyap activeEnergy
    rw [hs,ht,right_distrib]
    exact TreeR.add_le_add
        (TreeR.mul_le_mul_of_nonneg_left (times_nn four_nn (omegaReal_square_nonneg q)) hx)
        (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (q*q)) he)

theorem combined (r u : F) (z : V p) (m : F) (hm : E p (A p (Q r u) z) ≤ m) (n : TreeN) :
    let x := A p (Q r u) z
    lyap p c b x + price p c b x * Z x n ≤ envelope b m * E p z := by
    let x := A p (Q r u) z
    have ht := TreeR.mul_le_mul_of_nonneg_left (price_nn p c b x) (inlet_budget p c b z n)
    have hu := TreeR.mul_le_mul_of_nonneg_left (plus_nn (omegaHaarCompletion_energy_nonneg p z)
        (omegaHaarCompletion_energy_nonneg p z)) (capped p c b x m hm)
    rw [mul_comm (E p z + _),mul_comm (E p z + _)] at hu
    dsimp only
    rw [no_feed,envelope,right_distrib,right_distrib (cap b m),← left_distrib (cap b m)]
    exact TreeR.add_le_add (initial p c b r u z) (TreeR.le_trans ht hu)

theorem all_times (m r u : F) (z : V p) (hm : E p (A p (Q r u) z) ≤ m) (n : TreeN) :
    let x := A p (Q r u) z
    (w+w)*(X (O x n)+J (O x n) n) ≤ envelope b m * E p z ∧
    (w+w)*(B p L x * B p L x) ≤ (w+w)*(B p L (O x n)*B p L (O x n)) + envelope b m * E p z := by
    have he := combined p c b r u z m hm n
    exact ⟨TreeR.le_trans (amplified p c b _ n) he,TreeR.le_trans (remains p c b _ n)
        (TreeR.add_le_add_left _ he)⟩

end CNNA.RadiativeBound
