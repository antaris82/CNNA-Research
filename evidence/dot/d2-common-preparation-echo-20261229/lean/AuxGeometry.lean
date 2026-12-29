import ClockCoupling

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn turn_unit)

namespace CNNA.Radiative.DonorReload.AuxEcho

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "LE" => TreeN.PathLE

variable (p : N) (c : Site) (b : TreeN)
local notation "g" => c.g.first
local notation "hsite" => c.g.second
local notation "gR" => ffDRPSiblingSideSite c.g.first.node
local notation "v" => c.g.first.node
local notation "L" => mode p g c.l
local notation "W" => ffLateralIn p hsite
local notation "Y" => ffLateralOut p hsite
local notation "R" => ffLateralOut p gR
local notation "J" => ffLateralIn p gR
local notation "U" => run p c b
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "Q" => SiblingCapture.recordCut c
local notation "X₀" => start p c b

set_option maxHeartbeats 100000
set_option maxRecDepth 4096

def auxSite : FFLateralSite := ffDRPSiblingSideSite (ffDRPSiblingSideSite c.g.first.node).node
local notation "gE" => auxSite c
local notation "X" => ffLateralOut p gE
local notation "T" => ffLateralIn p gE
local notation "M" => mode p gE

private theorem sibling_root (z : N) : (ffDRPSiblingSideSite z).node = omegaStep o (omegaParent o z) (s (omegaIncoming o z)) := by
    have hk : s (omegaIncoming o z) ≠ o := by intro he; cases he
    unfold ffDRPSiblingSideSite
    cases he : omegaParent o z with
    | spine z => simp only [FFLateralSite.node,omegaStep,dite_eq_right hk]
    | side z t ht w => rfl

theorem aux_root : (gE).node = omegaStep o (omegaParent o v) (s (s (omegaIncoming o v))) := by
    rw [auxSite,sibling_root,SiblingCapture.sibling_node c,omegaParent_step,omegaIncoming_step]

private theorem root_separated (gA gB : FFLateralSite) (parent : N) (i j : TreeN)
    (hi : gA.node = omegaStep o parent i) (hj : gB.node = omegaStep o parent j)
    (hne : i ≠ j) (u : Child (r248Arity gA.arity)) (w : Child (r248Arity gB.arity)) :
    R251EdgeDisjoint (ffBufferRead gA.node gA.arity u) (ffBufferRead gB.node gB.arity w) := by
    apply cnna111_disjoint_descendant_anchors _ _ parent i j hne
    · refine ⟨[u.idx],?_⟩
      change omegaStep o (omegaStep o parent i) u.idx = omegaStep o gA.node u.idx
      rw [hi]
    · refine ⟨[w.idx],?_⟩
      change omegaStep o (omegaStep o parent j) w.idx = omegaStep o gB.node w.idx
      rw [hj]

private theorem separated_orth (gA gB : FFLateralSite)
    (u : Child (r248Arity gA.arity)) (w : Child (r248Arity gB.arity))
    (h : R251EdgeDisjoint (ffBufferRead gA.node gA.arity u) (ffBufferRead gB.node gB.arity w))
    (i j : TreeN) : B p (mode p gA u i) (mode p gB w j) = 𝟘 := by
    have hu : P p (ffBufferRead gA.node gA.arity u) (mode p gA u i) = mode p gA u i :=
        ff_buffer_read_same p gA.node gA.arity u i
    have hw : P p (ffBufferRead gB.node gB.arity w) (mode p gB w j) = mode p gB w j :=
        ff_buffer_read_same p gB.node gB.arity w j
    have hh := omegaHaarCompletion_reminimize_disjoint_zero p _ _ (mode p gB w j) h
    rw [hw] at hh
    calc
        B p (mode p gA u i) (mode p gB w j) = B p (P p (ffBufferRead gA.node gA.arity u) (mode p gA u i)) (mode p gB w j) := by rw [hu]
        _ = 𝟘 := by rw [omegaHaarCompletion_reminimize_selfAdjoint,hh,omegaHaarCompletion_pair_zero_right]

theorem source_orth (u : Child (r248Arity (g).arity)) (w : Child (r248Arity (gE).arity)) (i j : TreeN) :
    B p (mode p g u i) (M w j) = 𝟘 := by
    apply separated_orth p g gE u w _ i j
    apply root_separated g gE (omegaParent o v) (omegaIncoming o v) (s (s (omegaIncoming o v)))
        (omegaStep_parent o v).symm (aux_root c)
    intro e
    have h := TreeN.lt_trans (TreeN.lt_succ_self (omegaIncoming o v)) (TreeN.lt_succ_self (s (omegaIncoming o v)))
    rw [← e] at h
    exact TreeN.lt_irrefl _ h

theorem record_orth (u : Child (r248Arity (gR).arity)) (w : Child (r248Arity (gE).arity)) (i j : TreeN) :
    B p (mode p gR u i) (M w j) = 𝟘 := by
    apply separated_orth p gR gE u w _ i j
    apply root_separated gR gE (omegaParent o v) (s (omegaIncoming o v)) (s (s (omegaIncoming o v)))
        (SiblingCapture.sibling_node c) (aux_root c)
    intro e
    have h := TreeN.lt_succ_self (s (omegaIncoming o v))
    rw [← e] at h
    exact TreeN.lt_irrefl _ h



end CNNA.Radiative.DonorReload.AuxEcho
