import Phase3_0265.Res17Retention
import Phase3_0265.Res17Sensitivity

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (feed)

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "M" => omegaHaarCompletion_reminimize
local notation "Y" => ffLateralOut
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 320000
variable (p : N) (c : Site) (b : TreeN)
local notation "O" => orbit p c b
local notation "G" => step p c b
local notation "I" => slot p c.toPorts
local notation "R" => fresh p c.toPorts
local notation "J" => occupation p c
local notation "Q" => LoadedContact.pulse p c
local notation "D" => FullReturn.inletCut c.toPorts

theorem prefix_fresh_read (x y : V p) (h n : TreeN) (he : equalPrefix p c x y h)
    (hn : n <ₚ h) : R (O x (s n)) = R (O y (s n)) := by
    obtain ⟨hc,hp,hf⟩ := he
    have he' : equalPrefix p c x y n := ⟨hc,hp,fun j hj => hf j (TreeN.lt_trans hj hn)⟩
    have hh := (prefix_agreement p c b x y n he').1
    have hi : I (O x n) = I (O y n) := by rw [arrival,arrival,hf n hn]
    obtain ⟨_,hr⟩ := same_contact p c b hh (by rw [pilot_orbit,pilot_orbit,hp]) hi
    rw [orbit_succ,orbit_succ]
    exact hr

theorem pointwise_record (x y : V p) (h n j : TreeN) (he : equalPrefix p c x y h)
    (hn : n <ₚ h) :
    B p (Y p c.g.second (s j)) (O x (s n+j)) =
        B p (Y p c.g.second (s j)) (O y (s n+j)) := by
    rw [permanent,permanent,prefix_fresh_read p c b x y h n he hn]

theorem exact_protected_budget (r u t : F) (z : V p) (d l h j : TreeN)
    (hd : d <ₚ l) (he : equalPrefix p c (extend p c (Q r u t d) z l) (Q r u t d) h) :
    let x := extend p c (Q r u t d) z l
    stock p c (O x (h+j)) + J (O x (h+j)) j + J (O (Q r u t d) h) h
        ≤ r*r+t*t+E p (M p (D l) z) := by
    intro x
    have hh := live_budget p c b r u t z d l hd (h+j)
    change stock p c (O x (h+j)) + J (O x (h+j)) (h+j) ≤ r*r+t*t+E p (M p (D l) z) at hh
    rw [protected_strip p c b x _ h he j,← add_assoc] at hh
    exact hh

end CNNA.Radiative
