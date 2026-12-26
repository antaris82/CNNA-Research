import Phase3_0265.Res17Clock
import Phase3_0265.SingleWorld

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
local notation "W" => ffLateralIn p c.g.second
local notation "Q" => LoadedContact.pulse p c
local notation "A" => omegaHaarCompletion_add
local notation "M" => omegaHaarCompletion_reminimize
local notation "D" => FullReturn.inletCut c.toPorts
local notation "Z" => omegaHaarCompletion_zero
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

local notation "E" => omegaHaarCompletion_energy
local notation "Y₊" => extend p c
local notation "g" => ClockInlet.inlet c.g.second
local notation "𝓛" => ClockCharge.levelSum p g
local notation "𝓦" => ClockCharge.occupation p g

theorem infinite_discharge (r u t : F) (hu : u*t = 𝟙) (d : TreeN) :
    ∃ z : V p, ∀ k : TreeN, ∃ n : TreeN, ∀ a : TreeN, ∃ l : TreeN, d <ₚ l ∧
        let x := Y₊ (Q r u t d) z l
        let h := s (s d)+n
        E p (M p (D l) z) ≤ ofQ (eps a) ∧
        (∀ i, E p (O x i) = r*r+u*u+t*t + E p (M p (D l) z)) ∧
        equalPrefix p c x (Q r u t d) h ∧
        (∀ j, l ≤ₚ j → I (O x (s j)) = B p (W j) z) ∧
        (∀ q : F, ∃ i, ∀ m, i ≤ₚ m → q < 𝓛 m x) ∧
        ∀ j, J (O x (h+j)) j + (r*r+t*t) ≤ J (O x (h+j)) (h+j) + ofQ (eps k) := by
    obtain ⟨z,hz⟩ := InfiniteBlocks.synthesis p c
    have hg := InfiniteMoment.divergence p c z (InfiniteBlocks.limit_read p c z hz)
    refine ⟨z,?_⟩
    intro k
    obtain ⟨n,hn⟩ := full_shield p c b r u t hu d k
    refine ⟨n,?_⟩
    intro a
    obtain ⟨m,hm⟩ := ff_tail_uniform_sector p z a
    let h := s (s d)+n
    let l := h+m
    have hi : h ≤ₚ l := TreeN.le_add h m
    have hd : d <ₚ l := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self d)
        (TreeN.le_trans (TreeN.le_succ (s d)) (TreeN.le_trans (TreeN.le_add _ _) hi))
    let x := Y₊ (Q r u t d) z l
    obtain ⟨hc,hp,hf⟩ := extend_before p c (Q r u t d) z l
    have he : equalPrefix p c x (Q r u t d) h :=
        ⟨hc,hp,fun j hj => hf j
            (TreeN.lt_of_lt_of_le hj (TreeN.le_trans hi (TreeN.le_succ _)))⟩
    have hw := extend_pulse p c b r u t z d l
    refine ⟨l,hd,?_,extended_energy p c b r u t z d l hd,he,fun j => hw j hd,
        clock_transfer p c b x z l (fun j => hw j hd) hg,hn x he⟩
    apply hm
    unfold FullReturn.inletCut FFLateralSite.node
    rw [ff_tail_arm_depth]
    exact TreeN.lt_of_le_of_lt (TreeN.le_add_left _ _)
        (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self l) (TreeN.le_add _ _))

end CNNA.Radiative
