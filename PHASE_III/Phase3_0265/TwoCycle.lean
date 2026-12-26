import Phase3_0265.DonorTransport

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.ClosedReturn

namespace CNNA.Radiative.DonorReload

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "addV" => omegaHaarCompletion_add
variable (p : N) (c : Site) (b : TreeN)
local notation "L" => mode p c.g.first c.l
local notation "M" => L (s (s (s o)))
local notation "A" => L o
local notation "W" => ffLateralIn p c.g.second
local notation "Y" => ffLateralOut p c.g.second
local notation "R" => ffLateralOut p (ffDRPSiblingSideSite c.g.first.node)
local notation "G" => Radiative.step p c b
local notation "H" => next p c b
local notation "U" => run p c b
local notation "I" => fresh p c.toPorts
local notation "k" => bank p c.toPorts
local notation "y" => record p c.toPorts
local notation "i" => slot p c.toPorts
local notation "u" => LoadedContact.pilot p c
local notation "a" => cl104A b
local notation "q" => cl104Beta b
set_option maxHeartbeats 320000
set_option maxRecDepth 4096

def prepared (r d v t w : F) : V p :=
    addV p (addV p (Radiative.arrived p c r v t) (S p d M)) (S p w (W o))

theorem prepared_read (r d v t w : F) (z : V p) :
    B p z (prepared p c r d v t w) = B p z (Radiative.arrived p c r v t) + d*B p z M + w*B p z (W o) := by
    unfold prepared
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_scale_right]

theorem arrived_donor_dark (r v t : F) : B p M (Radiative.arrived p c r v t) = 𝟘 := by
    have hs : B p M (Y o) = 𝟘 := (omegaHaarCompletion_pair_comm _ _ _).trans (LoadedContact.slot_orth p c _)
    simp only [Radiative.arrived,LoadedContact.loaded,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_right,LoadedContact.apart p c (show s (s (s o)) ≠ o by decide +kernel),
        LoadedContact.apart p c (show s (s (s o)) ≠ s (s o) by decide +kernel),hs,mul_zero,add_zero]

theorem prepared_reads (r d v t w : F) :
    let x := prepared p c r d v t w
    B p A x = r ∧ B p M x = d ∧ u x = v ∧ i x = t ∧ k x = 𝟘 ∧ y x = 𝟘 ∧ B p (W o) x = w ∧
        ∀ j, B p (W (s j)) x = 𝟘 := by
    obtain ⟨hl,hp,hi,hb,hr,hw⟩ := Radiative.at_slot p c r v t
    dsimp only
    have hW (j : TreeN) : B p (L j) (W o) = 𝟘 :=
        (omegaHaarCompletion_pair_comm _ _ _).trans (LoadedContact.inlet_orth p c o j)
    have hbW : B p (cl104U p c.g.first c.k) (W o) = 𝟘 := cl104_gUW p c.g.second c.k c.li o
    have hrM : B p (ffLateralOut p c.g.first (s o)) M = 𝟘 := other_arm p c c.g.first.out (s o) _ (Ne.symm c.fo)
    have hrW : B p (ffLateralOut p c.g.first (s o)) (W o) = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.g.first.out c.g.secondIn
            (fun he => c.g.outIn (congrArg Child.idx he)) (s o) o
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [prepared_read,hl,LoadedContact.apart p c (show o ≠ s (s (s o)) by decide +kernel),hW,mul_zero,mul_zero,add_zero,add_zero]
    · rw [prepared_read,arrived_donor_dark,LoadedContact.same,hW,mul_one,mul_zero,zero_add,add_zero]
    · unfold LoadedContact.pilot
      rw [prepared_read,show B p (L (s (s o))) (Radiative.arrived p c r v t) = v from hp,
        LoadedContact.apart p c (show s (s o) ≠ s (s (s o)) by decide +kernel),hW,mul_zero,mul_zero,add_zero,add_zero]
    · unfold slot
      rw [prepared_read,show B p (Y o) (Radiative.arrived p c r v t) = t from hi,
        LoadedContact.slot_orth,cl104_gVW,mul_zero,mul_zero,add_zero,add_zero]
    · unfold bank
      rw [prepared_read,show B p (cl104U p c.g.first c.k) (Radiative.arrived p c r v t) = 𝟘 from hb,
        Radiative.bank_orth,hbW,mul_zero,mul_zero,add_zero,add_zero]
    · unfold record
      rw [prepared_read,show B p (ffLateralOut p c.g.first (s o)) (Radiative.arrived p c r v t) = 𝟘 from hr,
        hrM,hrW,mul_zero,mul_zero,add_zero,add_zero]
    · rw [prepared_read,hw,LoadedContact.inlet_orth,cl104_gWW,mul_zero,mul_one,zero_add,zero_add]
    · intro j
      have hn : s j ≠ o := by intro he; cases he
      rw [prepared_read,hw,LoadedContact.inlet_orth,cl104_gWWne p c.g.second _ _ hn,mul_zero,mul_zero,add_zero,add_zero]

def twoInput (d : F) : V p := prepared p c q d 𝟙 𝟙 (-𝟙)

local notation "X" => twoInput p c b q

theorem first_match (d : F) : u (twoInput p c b d)*i (twoInput p c b d) = 𝟙 := by
    obtain ⟨_,_,hu,hi,_,_,_,_⟩ := prepared_reads p c q d 𝟙 𝟙 (-𝟙)
    rw [twoInput,hu,hi,one_mul]

theorem first_cycle (d : F) :
    B p A (H (twoInput p c b d)) = d ∧ B p M (H (twoInput p c b d)) = 𝟘 ∧
    u (H (twoInput p c b d)) = 𝟙 ∧ i (H (twoInput p c b d)) = -𝟙 ∧
    y (H (twoInput p c b d)) = q*q ∧ k (H (twoInput p c b d)) = a*(a*q)+ -q ∧
    I (G (twoInput p c b d)) = q*(a*q)+a := by
    let z := twoInput p c b d
    obtain ⟨hl,hd,hp,hi,hb,hr,hw,_⟩ := prepared_reads p c q d 𝟙 𝟙 (-𝟙)
    obtain ⟨hD,hY,hK,hI⟩ := plus_round p c b z (first_match p c b d)
    change B p A z = q at hl
    change B p M z = d at hd
    change u z = 𝟙 at hp
    change i z = 𝟙 at hi
    change k z = 𝟘 at hb
    change y z = 𝟘 at hr
    change B p (W o) z = -𝟙 at hw
    rw [hb,neg_zero] at hD
    rw [hl,hr,mul_zero,add_zero] at hY
    rw [hl,hr,hi,mul_zero,neg_zero,add_zero,mul_one] at hK hI
    exact ⟨(next_reserve p c b z).trans hd,hD,(next_pilot p c b z).trans hp,
        (next_slot p c b z).trans hw,hY,hK,hI⟩

theorem bank_after_first (d : F) : k (H (twoInput p c b d)) = -(q*(q*q)) := by
    rw [(first_cycle p c b d).2.2.2.2.2.1]
    have hb := cl104_beta_sq b
    have ha : a*a + -(𝟙 : F) = -(q*q) := by
        rw [← hb,neg_add,← add_assoc,add_comm (a*a),add_assoc,add_neg_cancel,add_zero]
    calc
        a*(a*q) + -q = (a*a + -𝟙)*q := by rw [right_distrib,neg_mul,one_mul,mul_assoc]
        _ = -(q*(q*q)) := by rw [ha,neg_mul,mul_comm]

theorem second_match (d : F) : u (H (twoInput p c b d))*i (H (twoInput p c b d)) = -𝟙 := by
    obtain ⟨_,_,hp,hi,_,_,_⟩ := first_cycle p c b d
    rw [hp,hi,one_mul]

theorem second_fresh (d : F) :
    I (G (H (twoInput p c b d))) = q*(a*(-d) + -(q*(q*q))) + a*(-𝟙) := by
    obtain ⟨hr,_,_,hi,hy,_,_⟩ := first_cycle p c b d
    have h := (minus_round p c b (H (twoInput p c b d)) (second_match p c b d)).2.2.2
    rwa [hr,hy,hi] at h

theorem second_debit (d : F) :
    B p A (H (twoInput p c b d)) * B p A (H (twoInput p c b d)) +
        -(B p A (Radiative.contact p c (H (twoInput p c b d))) * B p A (Radiative.contact p c (H (twoInput p c b d)))) =
        d*d + -(q*(q*q)*(q*(q*q))) := by
    have h := (contact_minus p c (H (twoInput p c b d)) (second_match p c b d)).1
    rw [(first_cycle p c b d).1,h,bank_after_first,neg_mul_neg]

theorem zero_donor_no_debit :
    B p A (H (twoInput p c b 𝟘)) * B p A (H (twoInput p c b 𝟘)) = 𝟘 := by
    rw [(first_cycle p c b 𝟘).1,zero_mul]

theorem first_record (d : F) (j : TreeN) :
    B p (R (s j)) (P p (SiblingCapture.recordCut c) (U (twoInput p c b d) (s o+j))) = q*(a*q)+a := by
    rw [permanent]
    exact (first_cycle p c b d).2.2.2.2.2.2

theorem second_record (d : F) (j : TreeN) :
    B p (R (s j)) (P p (SiblingCapture.recordCut c) (U (twoInput p c b d) (s (s o)+j))) =
        q*(a*(-d) + -(q*(q*q))) + a*(-𝟙) := by
    rw [permanent]
    exact second_fresh p c b d

end CNNA.Radiative.DonorReload
