import Phase3_0264.LiveLedger

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.LoadedContact (control feed stationary)
open CNNA.ContactTreeN (turn_unit)

namespace CNNA.Radiative

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
set_option maxHeartbeats 320000
set_option maxRecDepth 4096
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l o
local notation "Y" => ffLateralOut p c.g.second
local notation "T" => round p c.toPorts b
local notation "U" => UnaryPath.iterate T
local notation "X" => activeEnergy p c.toPorts
local notation "I" => slot p c.toPorts
local notation "H" => bank p c.toPorts
local notation "O" => orbit p c b
local notation "P" => contact p c
local notation "G" => step p c b
local notation "R" => fresh p c.toPorts
local notation "J" => occupation p c
local notation "C" => record p c.toPorts
local notation "Z" => LoadedContact.pilot p c

def equalCore (x y : V p) : Prop :=
    B p L x = B p L y ∧ H x = H y ∧ C x = C y

def equalPrefix (x y : V p) (n : TreeN) : Prop :=
    equalCore p c x y ∧ Z x = Z y ∧
        ∀ j, TreeN.PathLT j n → feed p c x j = feed p c y j

theorem same_contact {x y : V p} (he : equalCore p c x y) (hz : Z x = Z y) (hi : I x = I y) :
    equalCore p c (G x) (G y) ∧ R (G x) = R (G y) := by
    obtain ⟨hl,hh,hc⟩ := he
    have hu : control p c x = control p c y := by unfold LoadedContact.control; rw [hz,hi]
    have hm := read p c x
    rw [hu,hl,hh,← read p c y] at hm
    obtain ⟨ha,hb⟩ := Prod.mk.inj hm
    have hd : drive p c.toPorts b (P x) = drive p c.toPorts b (P y) := by
        rw [drive,drive,hb,(preserve p c x).1,(preserve p c y).1,hc]
    obtain ⟨hx,hfx,hbx⟩ := round_reads p c.toPorts b (P x)
    obtain ⟨hy,hfy,hby⟩ := round_reads p c.toPorts b (P y)
    have his : I (P x) = I (P y) := by rw [(preserve p c x).2.1,(preserve p c y).2.1,hi]
    unfold equalCore step
    exact ⟨⟨by rw [stationary,stationary,ha], by rw [hbx,hby,hd,his],
        by rw [hx,hy,hb,(preserve p c x).1,(preserve p c y).1,hc]⟩,by rw [hfx,hfy,hd,his]⟩

theorem prefix_agreement (x y : V p) (n : TreeN) (he : equalPrefix p c x y n) :
    equalCore p c (O x n) (O y n) ∧ J (O x n) n = J (O y n) n := by
    induction n with
    | nil => exact ⟨he.1,rfl⟩
    | cons h n ih =>
        cases h
        obtain ⟨hc,hz,hf⟩ := he
        have hn := TreeN.lt_succ_self n
        obtain ⟨ha,hj⟩ := ih ⟨hc,hz,fun j h => hf j (TreeN.lt_trans h hn)⟩
        have hi : I (O x n) = I (O y n) := by rw [arrival,arrival,hf n hn]
        obtain ⟨hk,hr⟩ := same_contact p c b ha (by rw [pilot_orbit,pilot_orbit,hz]) hi
        refine ⟨hk,?_⟩
        change J (G (O x n)) (s n) = J (G (O y n)) (s n)
        rw [write,write,hj,hr]

end CNNA.Radiative
