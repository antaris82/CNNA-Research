import FundedWitness

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn
open CNNA.Radiative CNNA.Radiative.DonorReload

namespace CNNA.FundedStatistics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "addV" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "A" => L o
local notation "W" => ffLateralIn p c.g.second
local notation "Y" => ffLateralOut p c.g.second
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "U" => run p c b
local notation "I" => fresh p c.toPorts
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "q" => cl104Beta b
variable (d : F)
local notation "X" => twoInput p c b d
local notation "k" => bank p c.toPorts
local notation "y" => record p c.toPorts
local notation "i" => slot p c.toPorts
local notation "u" => LoadedContact.pilot p c
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

def preStart : V p := addV p (prepared p c d q 𝟙 𝟘 𝟙) (S p (-𝟙) (W (s o)))

theorem preStart_read (z : V p) : B p z (preStart p c b d) = B p z (prepared p c d q 𝟙 𝟘 𝟙) + (-𝟙)*B p z (W (s o)) := by
    unfold preStart
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]

theorem preStart_reads :
    let x := preStart p c b d
    B p A x = d ∧ B p M x = q ∧ u x = 𝟙 ∧ i x = 𝟘 ∧ k x = 𝟘 ∧ y x = 𝟘 ∧
        B p (W o) x = 𝟙 ∧ B p (W (s o)) x = -𝟙 := by
    obtain ⟨hl,hd,hp,hi,hb,hr,hw,ht⟩ := prepared_reads p c d q 𝟙 𝟘 𝟙
    dsimp only
    have hlW (j : TreeN) : B p (L j) (W (s o)) = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans (LoadedContact.inlet_orth p c (s o) j)
    have hbW : B p (cl104U p c.g.first c.k) (W (s o)) = 𝟘 := cl104_gUW p c.g.second c.k c.li (s o)
    have hrW : B p (ffLateralOut p c.g.first (s o)) (W (s o)) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondIn
            (fun he => c.g.outIn (congrArg Child.idx he)) (s o) (s o)
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [preStart_read,hl,hlW,mul_zero,add_zero]
    · rw [preStart_read,hd,hlW,mul_zero,add_zero]
    · unfold LoadedContact.pilot
      rw [preStart_read,show B p (L (s (s o))) (prepared p c d q 𝟙 𝟘 𝟙) = 𝟙 from hp,hlW,mul_zero,add_zero]
    · unfold slot
      rw [preStart_read,show B p (Y o) (prepared p c d q 𝟙 𝟘 𝟙) = 𝟘 from hi,cl104_gVW,mul_zero,add_zero]
    · unfold bank
      rw [preStart_read,show B p (cl104U p c.g.first c.k) (prepared p c d q 𝟙 𝟘 𝟙) = 𝟘 from hb,hbW,mul_zero,add_zero]
    · unfold record
      rw [preStart_read,show B p (ffLateralOut p c.g.first (s o)) (prepared p c d q 𝟙 𝟘 𝟙) = 𝟘 from hr,hrW,mul_zero,add_zero]
    · rw [preStart_read,hw,cl104_gWWne p c.g.second o (s o) (by decide +kernel),mul_zero,add_zero]
    · rw [preStart_read,ht,cl104_gWW,mul_one,zero_add]

theorem general_prelude_contact : Radiative.contact p c (preStart p c b d) = preStart p c b d := by
    obtain ⟨_,_,_,hi,_,_,_,_⟩ := preStart_reads p c b d
    unfold Radiative.contact LoadedContact.control
    rw [hi,mul_zero,CNNA.ContactTreeN.turn_zero,r174AmbientRotation_one]

theorem general_prelude_fresh_dark : I (G (preStart p c b d)) = 𝟘 := by
    obtain ⟨_,_,_,hi,hb,hr,_,_⟩ := preStart_reads p c b d
    rw [Radiative.step,general_prelude_contact,(round_reads p c.toPorts b (preStart p c b d)).2.1,drive,hb,hr,hi]
    simp only [mul_zero,neg_zero,add_zero]

theorem general_prelude_ready : sameReady p c (H (preStart p c b d)) X := by
    obtain ⟨hl,hd,hp,hi,hb,hr,hw,ht⟩ := preStart_reads p c b d
    obtain ⟨hl',hd',_,_,hb',hr',_,_⟩ := prepared_reads p c q d 𝟙 𝟙 (-𝟙)
    change B p A X = q at hl'
    change B p M X = d at hd'
    change k X = 𝟘 at hb'
    change y X = 𝟘 at hr'
    refine ⟨⟨?_,?_,?_⟩,?_⟩
    · rw [next_reserve,hd,hl']
    · rw [next_bank,Radiative.step,general_prelude_contact,(round_reads p c.toPorts b (preStart p c b d)).2.2,drive,hb,hr,hi,hb']
      simp only [mul_zero,neg_zero,add_zero]
    · rw [next_return,Radiative.step,general_prelude_contact,(round_reads p c.toPorts b (preStart p c b d)).1,hb,hr,hr',mul_zero,mul_zero,add_zero]
    · rw [next_donor,general_prelude_contact,hl,hd']

theorem general_prelude_prefix : samePrefix p c (H (preStart p c b d)) X (s (s o)) := by
    obtain ⟨_,_,hp,_,_,_,hw,ht⟩ := preStart_reads p c b d
    obtain ⟨_,_,hp',hi',_,_,hw',_⟩ := prepared_reads p c q d 𝟙 𝟙 (-𝟙)
    change u X = 𝟙 at hp'
    change i X = 𝟙 at hi'
    change B p (W o) X = -𝟙 at hw'
    refine ⟨general_prelude_ready p c b d,?_,?_⟩
    · rw [next_pilot,hp,hp']
    · intro j hj
      cases j with
      | nil =>
          change i (H (preStart p c b d)) = i X
          rw [next_slot,hw,hi']
      | cons h j =>
          cases h
          cases j with
          | nil =>
              change B p (W o) (H (preStart p c b d)) = B p (W o) X
              rw [next_inlet,ht,hw']
          | cons h j =>
              cases h
              change TreeN.PathLT (s (s j)) (s (s o)) at hj
              have hle : TreeN.PathLE (s (s o)) (s (s j)) := TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ (TreeN.zero_le j))
              exact (TreeN.not_lt_of_le hle hj).elim


end CNNA.FundedStatistics
