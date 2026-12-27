import ActiveLaw

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.Rootless.JoinedStar LocalStar.Rootless.SharedTicks
open LocalStar.Rootless.JoinedMean LocalStar.Rootless.ContrastMemory
open CNNA.CriticalHistory

namespace CNNA.ActiveResponse

local notation "o" => TreeN.zero
local notation "k" => TreeN.one
local notation "F" => TreeR QStar
local notation "I" => Child (r248Arity o)
variable (p : OmegaNode o) (i : I)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "Z" => omegaHaarCompletion_zero p
local notation "B" => omegaHaarCompletion_pair p
local notation "D" => omegaHaarCompletion_difference p
local notation "G" => omegaHaarCompletion_neg p
local notation "A" => omegaHaarCompletion_add p
local notation "L" => omegaHaarCompletion_scale p
local notation "E" => omegaHaarCompletion_energy p
local notation "U" => W0 p
local notation "V" => W1 p i
local notation "T" => first p
local notation "S" => second p i
local notation "M" => keep p i
local notation "J" => ConflictDynamics.cost p i
local notation "run" => Alternate.execute p i
local notation "R" => Interleave.lost p i
local notation "Q" => ReverseRead.lost p i
local notation "dark" => Alternate.Dark p i
set_option maxHeartbeats 520000
set_option maxRecDepth 4096

open CNNA.PreferenceMargin

theorem delayed_read (a b c : F) (ha : 𝟘 ≤ a) (hb : 𝟘 ≤ b) (hc : 𝟘 ≤ c)
    (hu : b < a) (hv : c < a) (hne : b ≠ c) :
    let x := prepare p i a b
    let y := prepare p i a c
    valid p i x 𝟘 [false] ∧ valid p i y 𝟘 [false] ∧ M x = M y ∧
        M (U x) = M (U y) ∧ M (V (U x)) ≠ M (V (U y)) := by
    intro x y
    have e : M x = M y := (sector p i a b).2.trans (sector p i a c).2.symm
    have h : M (U x) = M (U y) := by
        unfold x y prepare
        rw [(separated_reads p i _ _).1,(separated_reads p i _ _).1]
    refine ⟨(control p i a b ha hb).2.1 hu,(control p i a c ha hc).2.1 hv,e,h,?_⟩
    intro g
    have he := (tomography p i x y (sector p i a b).1 (sector p i a c).1 []).mp
        (Or.inl ⟨e,h,g⟩)
    have m := congrArg (rightPower p i) he
    unfold x y at m
    rw [(distribution p i a b ha hb).2,(distribution p i a c ha hc).2] at m
    have hn : gain p i ≠ 𝟘 := by
        intro f
        have t := gain_pos p i
        rw [f] at t
        exact TreeR.lt_irrefl _ t
    exact hne (TreeR.mul_left_cancel_of_ne hn m)

theorem switch_witness :
    ∃ x y : H, observable p i x ∧ observable p i y ∧
        valid p i x 𝟘 [false] ∧ valid p i y 𝟘 [false] ∧ M x = M y ∧
        M (U x) = M (U y) ∧ M (V (U x)) ≠ M (V (U y)) := by
    have h : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
    have ht := TreeR.add_lt_add_right 𝟙 h
    rw [zero_add] at ht
    have hu := TreeR.lt_trans h ht
    have hn : (𝟘 : F) ≠ 𝟙 := by
        intro e
        rw [e] at h
        exact TreeR.lt_irrefl _ h
    exact ⟨_,_,(sector p i (𝟙+𝟙) 𝟘).1,(sector p i (𝟙+𝟙) 𝟙).1,
        delayed_read p i _ _ _ (TreeR.le_of_lt hu) (TreeR.le_refl _) (TreeR.le_of_lt h) hu ht hn⟩

end CNNA.ActiveResponse
