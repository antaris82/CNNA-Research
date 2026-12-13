import Phase3_0154.SharedRecordStoredLabels
import Phase3_0145.RecordApply

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "e" => p3daBinaryMode
local notation "r" => p3csEmitted
local notation "lch" => p3daBinaryChild
local notation "rch" => cnnaBinaryOne

theorem ff_label_packet_shadow_orth (o : OmegaNode TreeN.zero) (d : TreeN)
    (w v : R248Word TreeN.zero) (h : w ≠ v) (x : H o) (hx : P3ppPacket o d v x) :
    B o (e o w) x = 𝟘 := by
    induction hx with
    | front n => exact p3pp_all_shadow_orth o d n w v h
    | add _ _ h₁ h₂ => rw [omegaHaarCompletion_pair_add_right,h₁,h₂,zero_add]
    | scale s _ ih => rw [omegaHaarCompletion_pair_scale_right,ih,mul_zero]

theorem ff_label_modes_no_return (z : TreeZ) (j : TreeN) (side : Bool) :
    B (oZ z) (ffSharedMode (oZ z) side) (r z j) = 𝟘 := by
    cases side
    · exact p3ra_emitted_held_orth z j
    · let w : R248Word TreeN.zero := [lch,lch]
      have hlen (k : TreeN) (v : R248Word TreeN.zero) :
          TreeN.PathLE (LocalStar.countL v) (LocalStar.countL (p3ppSpine k v)) := by
        induction k generalizing v with
        | nil => exact TreeN.le_refl _
        | cons a k ih =>
            change TreeN.PathLE (LocalStar.countL v) (LocalStar.countL (p3ppSpine k (lch::v)))
            exact TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self _)) (ih (lch::v))
      have hn : [rch] ≠ p3ppSpine j w := by
          intro h
          have hh := hlen j w
          rw [← h] at hh
          change TreeN.PathLE TreeN.two TreeN.one at hh
          exact TreeN.not_lt_of_le hh (TreeN.lt_succ_self TreeN.one)
      change B (oZ z) (e (oZ z) [rch]) (r z j) = _
      exact ff_label_packet_shadow_orth (oZ z) _ _ _ hn _ (p3pp_emission_packet (oZ z) _)

theorem ff_label_corrected_record (z : TreeZ) (n : TreeN) (side : Bool) (k : TreeR QStar) :
    let q := r249Deep (oZ z) TreeN.zero (TreeN.succ TreeN.one) [lch,lch]
    let v := omegaHaarCompletion_reminimize (oZ z) q (e (oZ z) [lch])
    p3outCorrected (oZ z) q v k (r z (ffLabelSlot side n)) = r z (ffLabelSlot side n) :=
  p3ra_concrete_corrected_emission z (ffLabelSlot side n) k

theorem ff_label_no_age_blind_classifier {A : Type} (z : TreeZ)
    (read : H (oZ z) → A) (aLeft aRight : A)
    (hl : ∀ n : TreeN, read (r z (ffLabelSlot false n)) = aLeft)
    (hr : ∀ n : TreeN, read (r z (ffLabelSlot true n)) = aRight) :
    aLeft = aRight := by
    have h := hl TreeN.zero
    have h' := hr TreeN.one
    change read (r z TreeN.one) = aLeft at h
    change read (r z TreeN.one) = aRight at h'
    exact h.symm.trans h'

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_label_modes_no_return
#print axioms LocalStar.Rootless.ff_label_corrected_record

#print axioms LocalStar.Rootless.ff_label_no_age_blind_classifier
