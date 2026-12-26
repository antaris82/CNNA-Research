import Phase3_0266.SignedControl

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.CNNA27
open CNNA.SixArm (Site)
open CNNA.PaperFO6Concurrent (mode)
open CNNA.ClosedReturn
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit denominator recip recip_spec)
open CNNA.OmegaCellTreeN (quarter)
open CNNA.LoadedContact (pilot)

namespace CNNA.IntrinsicContact

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "E" => omegaHaarCompletion_energy
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)
local notation "L" => mode p c.g.first c.l
local notation "P" => L (s (s o))
local notation "J" => ffLateralOut p c.g.second o
local notation "K" => cl104U p c.g.first c.k
local notation "I" => slot p c.toPorts
local notation "H" => ClosedReturn.bank p c.toPorts
local notation "C" => Radiative.contact p c
local notation "R" => r174AmbientRotation p (L o) K

theorem turn_opposite (t : F) : turn (-t) = r173RotationInv (turn t) := by
    have hd : denominator (-t) = denominator t := by rw [denominator,denominator,neg_mul_neg]
    have he := recip_spec (-t)
    rw [hd] at he
    have hi := TreeR.inv_unique he (recip_spec t)
    unfold turn r173RotationInv
    rw [hi,neg_mul_neg,← neg_add,neg_mul]

private theorem quarter_read (r : F) : r173RotationMul quarter (r,𝟘) = (𝟘,r) := by
    change (𝟘*r + -(𝟙*𝟘),𝟙*r+𝟘*𝟘) = _
    rw [zero_mul,one_mul,one_mul,zero_mul,neg_zero,add_zero,add_zero]

private theorem neg_quarter_read (r : F) : r173RotationMul (r173RotationInv quarter) (r,𝟘) = (𝟘,-r) := by
    change (𝟘*r + -((-𝟙)*𝟘),(-𝟙)*r+𝟘*𝟘) = _
    rw [zero_mul,mul_zero,neg_zero,add_zero,neg_mul,one_mul,zero_mul,add_zero]

theorem signed_read (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙) :
    let x := prepared p c q r u t
    let y := prepared p c q r u (-t)
    (B p (L o) (C x), H (C x)) = (𝟘,r) ∧
    (B p (L o) (C y), H (C y)) = (𝟘,-r) ∧ I (C x) = t ∧ I (C y) = -t := by
    obtain ⟨hl,hp,hi,hb⟩ := prepared_reads p c q hq r u t
    obtain ⟨hl',hp',hi',hb'⟩ := prepared_reads p c q hq r u (-t)
    have h := Radiative.read p c (prepared p c q r u t)
    have h' := Radiative.read p c (prepared p c q r u (-t))
    rw [LoadedContact.control,hp,hi,hl,hb,ht,turn_one,quarter_read] at h
    rw [LoadedContact.control,hp',hi',hl',hb',mul_neg,ht,turn_opposite,turn_one,neg_quarter_read] at h'
    exact ⟨h,h',(Radiative.preserve p c _).2.1.trans hi,(Radiative.preserve p c _).2.1.trans hi'⟩

theorem reverse_energy (x : V p) : E p (Radiative.undoContact p c x) = E p x := by
    unfold Radiative.undoContact
    rw [← omegaHaarCompletion_pair_self,r174AmbientRotation_pair p _ _ _ _ (Radiative.frame p c) _
        (r173Rotation_inv_unit _ (turn_unit _)),omegaHaarCompletion_pair_self]

theorem reverse_silent (x : V p) (h : I x = 𝟘) : Radiative.undoContact p c x = x := by
    rw [Radiative.undoContact,LoadedContact.control,h,mul_zero,turn_zero]
    have he : r173RotationInv r173RotationOne = r173RotationOne := by
        unfold r173RotationInv r173RotationOne
        rw [neg_zero]
    rw [he,r174AmbientRotation_one]

theorem reverse_read (q : V p) (hq : Exterior p c q) (r u t : F) (ht : u*t = 𝟙) :
    let x := prepared p c q r u t
    (B p (L o) (Radiative.undoContact p c x), H (Radiative.undoContact p c x)) = (𝟘,-r) := by
    obtain ⟨hl,hp,hi,hb⟩ := prepared_reads p c q hq r u t
    let x := prepared p c q r u t
    have h := r174AmbientRotation_coord p (L o) K x (Radiative.frame p c)
      (r173RotationInv (turn (LoadedContact.control p c x)))
    change (B p (L o) (Radiative.undoContact p c x), H (Radiative.undoContact p c x)) = _
    rw [Radiative.undoContact]
    change (B p (L o) (R _ x), B p K (R _ x)) = _
    rw [omegaHaarCompletion_pair_comm p (L o),omegaHaarCompletion_pair_comm p K,h]
    change r173RotationMul (r173RotationInv (turn (LoadedContact.control p c x))) (B p x (L o),B p x K) = _
    rw [omegaHaarCompletion_pair_comm p x (L o),omegaHaarCompletion_pair_comm p x K]
    change r173RotationMul (r173RotationInv (turn (LoadedContact.control p c x))) (B p (L o) x,H x) = _
    rw [LoadedContact.control,hp,hi,hl,hb,ht,turn_one,neg_quarter_read]

theorem orientation_ambiguity (q : V p) (hq : Exterior p c q) (r u t : F)
    (ht : u*t = 𝟙) (hr : 𝟘 < r) :
    C (prepared p c q r u t) ≠ Radiative.undoContact p c (prepared p c q r u t) := by
    intro eq
    have h := congrArg (H) eq
    have hp := congrArg Prod.snd (signed_read p c q hq r u t ht).1
    have hn := congrArg Prod.snd (reverse_read p c q hq r u t ht)
    dsimp only at hp hn
    rw [hp,hn] at h
    have hpos := TreeR.add_lt_add_right r hr
    have hz : r+r = 𝟘 := (congrArg (fun v => r+v) h).trans (add_neg_cancel r)
    rw [zero_add,hz] at hpos
    exact TreeR.lt_irrefl 𝟘 (TreeR.lt_trans hr hpos)

end CNNA.IntrinsicContact
