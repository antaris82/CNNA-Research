import Phase3_0265.Res17Shield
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

def extend (x z : V p) (l : TreeN) := A p x (M p (D l) z)
local notation "Y₊" => extend p c

theorem spared (x z v : V p) (l : TreeN) (hv : M p (D l) v = Z p) :
    B p v (Y₊ x z l) = B p v x := by
    rw [extend,omegaHaarCompletion_pair_add_right,← omegaHaarCompletion_reminimize_selfAdjoint,
        hv,omegaHaarCompletion_pair_zero_left,add_zero]

theorem extend_before (x z : V p) (l : TreeN) :
    equalPrefix p c (Y₊ x z l) x (s l) := by
    have hm := InfiniteBlocks.private_mode p c
    refine ⟨⟨spared p c x z _ l (hm c.l c.si o l),
        spared p c x z _ l (hm c.k c.li o l),
        spared p c x z _ l (hm c.g.first.out c.g.outIn (s o) l)⟩,
        spared p c x z _ l (hm c.l c.si (s (s o)) l),?_⟩
    intro j hj
    cases j with
    | nil => exact spared p c x z _ l (hm c.g.secondOut c.g.secondSeparate o l)
    | cons h j =>
        cases h
        have hn := TreeN.lt_of_succ_le (TreeN.le_of_lt_succ hj)
        exact spared p c x z _ l
            (ff_record_tail_before_age_dark p (ClockInlet.inlet c.g.second) l j hn)

theorem extend_after (x z : V p) (l j : TreeN) (hj : l ≤ₚ j) :
    feed p c (Y₊ x z l) (s j) = feed p c x (s j) + B p (W j) z := by
    change B p (W j) (Y₊ x z l) = B p (W j) x + B p (W j) z
    have hf : M p (D l) (W j) = W j :=
        ff_window_front_contains p c.g.second.node c.g.second.arity c.g.second.inlet l j hj
    rw [extend,omegaHaarCompletion_pair_add_right,← omegaHaarCompletion_reminimize_selfAdjoint,hf]

theorem extend_pulse (r u t : F) (z : V p) (d l j : TreeN) (hd : d <ₚ l) (hj : l ≤ₚ j) :
    I (O (Y₊ (Q r u t d) z l) (s j)) = B p (W j) z := by
    rw [arrival,extend_after p c _ z l j hj,LoadedContact.feed_read,
        cl104_gWWne p c.g.second j d (Ne.symm (TreeN.ne_of_lt (TreeN.lt_of_lt_of_le hd hj))),
        mul_zero,zero_add]

theorem extend_shield (r u t : F) (hu : u*t = 𝟙) (d k : TreeN) :
    ∃ l : TreeN, d <ₚ l ∧ ∀ z : V p, let x := Y₊ (Q r u t d) z l
        (∀ j, l ≤ₚ j → I (O x (s j)) = B p (W j) z) ∧
        ∀ j, J (O x (s l+j)) j + (r*r+t*t) ≤ J (O x (s l+j)) (s l+j) + ofQ (eps k) := by
    obtain ⟨n,hn⟩ := full_shield p c b r u t hu d k
    have hd := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self d) (TreeN.le_add (s d) n)
    refine ⟨s d+n,hd,?_⟩
    intro z x
    refine ⟨fun j hj => extend_pulse p c b r u t z d _ j hd hj,?_⟩
    have hp := extend_before p c (Q r u t d) z (s d+n)
    rw [← TreeN.succ_add] at hp
    intro j
    rw [← TreeN.succ_add]
    exact hn x hp j

end CNNA.Radiative
