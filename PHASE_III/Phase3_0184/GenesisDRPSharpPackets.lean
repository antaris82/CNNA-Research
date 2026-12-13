import Phase3_0183.GenesisDRPTwoChannel

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut
local notation "U" => ffLateralLimit
local notation "E" => omegaHaarCompletion_energy

private theorem sharp_half_two :
    ofQ (eps (K := QStar) TreeN.one) * (𝟙 + 𝟙) = 𝟙 := by
    change ofQ (eps (K := QStar) TreeN.one) * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
    rw [← ofQ_add,← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

private theorem sharp_lt_ne {i j : TreeN} (h : TreeN.PathLT i j) : i ≠ j :=
    fun he => TreeN.lt_irrefl _ (he ▸ h)

private theorem sharp_orth (p : N) (g : FFLateralSite) {i j : TreeN} (h : i ≠ j) :
    B p (X p g i) (X p g j) = 𝟘 :=
    (ff_buffer_arm_gram p g.node g.arity g.out).2 _ _ h

private theorem sharp_unit (p : N) (g : FFLateralSite) (i : TreeN) :
    B p (X p g i) (X p g i) = 𝟙 :=
    (ff_buffer_arm_gram p g.node g.arity g.out).1 i

def ffDRPPacket (p : N) (g : FFLateralSite) (j : TreeN) (b : Bool) : H p :=
    A p (X p g (s j)) (S p (if b then -𝟙 else 𝟙) (X p g (s (s j))))

def ffDRPSharp (p : N) (g : FFLateralSite) (j : TreeN) (b : Bool) (x : H p) : H p :=
    S p (ofQ (eps (K := QStar) TreeN.one) * B p (ffDRPPacket p g j b) x) (ffDRPPacket p g j b)

theorem ff_drp_packet_gram (p : N) (g : FFLateralSite) (j : TreeN) (b d : Bool) :
    B p (ffDRPPacket p g j b) (ffDRPPacket p g j d) = if b = d then 𝟙+𝟙 else 𝟘 := by
    have hn := sharp_lt_ne (TreeN.lt_succ_self (s j))
    cases b <;> cases d <;>
      simp only [ffDRPPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        sharp_unit,sharp_orth p g hn,sharp_orth p g (Ne.symm hn),Bool.false_eq_true,Bool.true_eq_false,
        ite_true,ite_false,mul_zero,mul_one,mul_neg,neg_neg,
        add_zero,zero_add,add_neg_cancel]

theorem ff_drp_sharp_idempotent (p : N) (g : FFLateralSite) (j : TreeN) (b : Bool) (x : H p) :
    ffDRPSharp p g j b (ffDRPSharp p g j b x) = ffDRPSharp p g j b x := by
    unfold ffDRPSharp
    rw [omegaHaarCompletion_pair_scale_right,ff_drp_packet_gram,ite_eq_left rfl,
        mul_comm _ (𝟙+𝟙),← mul_assoc,sharp_half_two,one_mul]

theorem ff_drp_sharp_annihilates_other (p : N) (g : FFLateralSite) (j : TreeN)
    (b d : Bool) (h : b ≠ d) (x : H p) :
    ffDRPSharp p g j b (ffDRPSharp p g j d x) = Z p := by
    unfold ffDRPSharp
    rw [omegaHaarCompletion_pair_scale_right,ff_drp_packet_gram,ite_eq_right h,mul_zero,mul_zero,
        omegaHaarCompletion_scale_zero]

theorem ff_drp_sharp_exact (p : N) (g : FFLateralSite) (j : TreeN) (b d : Bool) (t : TreeR QStar) :
    ffDRPSharp p g j b (S p t (ffDRPPacket p g j d)) =
        if b = d then S p t (ffDRPPacket p g j d) else Z p := by
    unfold ffDRPSharp
    rw [omegaHaarCompletion_pair_scale_right,ff_drp_packet_gram]
    by_cases h : b = d
    · subst d
      rw [ite_eq_left rfl,ite_eq_left rfl,mul_comm t,← mul_assoc,sharp_half_two,one_mul]
    · rw [ite_eq_right h,ite_eq_right h,mul_zero,mul_zero,omegaHaarCompletion_scale_zero]

theorem ff_drp_packet_advances (p : N) (g : FFLateralSite) (j : TreeN) (b : Bool) :
    U p g false (ffDRPPacket p g j b) = ffDRPPacket p g (s j) b := by
    unfold ffDRPPacket
    rw [ff_lateral_limit_add,ff_lateral_limit_scale,(ff_lateral_limit_arrows p g (s j)).2.1,
        (ff_lateral_limit_arrows p g (s (s j))).2.1]

theorem ff_drp_sharp_transport (p : N) (g : FFLateralSite) (j : TreeN) (b : Bool) (x : H p) :
    U p g false (ffDRPSharp p g j b x) = ffDRPSharp p g (s j) b (U p g false x) := by
    unfold ffDRPSharp
    rw [ff_lateral_limit_scale,ff_drp_packet_advances,← ff_drp_packet_advances p g j b,
        ff_lateral_limit_pair,ff_drp_packet_advances]

theorem ff_drp_packet_passes_actual_cell (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : Bool) :
    ffRecordMixedStep p g f (ffDRPPacket p g j b) = ffDRPPacket p g (s j) b := by
    have he : ffDRPBank p g j [𝟙,if b then -𝟙 else 𝟙] = ffDRPPacket p g j b := by
        unfold ffDRPPacket
        rw [ffDRPBank,ffDRPBank,ffDRPBank,omegaHaarCompletion_add_zero,omegaHaarCompletion_scale_one]
    rw [← he,ff_drp_bank_advance p g f hf]
    unfold ffDRPPacket
    rw [ffDRPBank,ffDRPBank,ffDRPBank,omegaHaarCompletion_add_zero,omegaHaarCompletion_scale_one]

theorem ff_drp_packets_disjoint (p : N) (g : FFLateralSite) (j k : TreeN)
    (h : TreeN.PathLT (s (s j)) (s k)) (b d : Bool) :
    B p (ffDRPPacket p g j b) (ffDRPPacket p g k d) = 𝟘 := by
    have h₁ := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self (s j)) (TreeN.le_of_lt h)
    have h₂ := TreeN.lt_of_lt_of_le h (TreeN.le_of_lt (TreeN.lt_succ_self (s k)))
    have h₃ := TreeN.lt_of_lt_of_le h₁ (TreeN.le_of_lt (TreeN.lt_succ_self (s k)))
    simp only [ffDRPPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        sharp_orth p g (sharp_lt_ne h),sharp_orth p g (sharp_lt_ne h₁),
        sharp_orth p g (sharp_lt_ne h₂),sharp_orth p g (sharp_lt_ne h₃),mul_zero,add_zero]

theorem ff_drp_sharp_self_adjoint (p : N) (g : FFLateralSite) (j : TreeN) (b : Bool) (x y : H p) :
    B p (ffDRPSharp p g j b x) y = B p x (ffDRPSharp p g j b y) := by
    unfold ffDRPSharp
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p x (ffDRPPacket p g j b),mul_assoc,mul_assoc,
        mul_comm (B p (ffDRPPacket p g j b) x) (B p (ffDRPPacket p g j b) y)]

def ffDRPPacketPair (p : N) (g : FFLateralSite) (j : TreeN) (a d : TreeR QStar) : H p :=
    A p (S p a (ffDRPPacket p g j false)) (S p d (ffDRPPacket p g j true))

theorem ff_drp_sharp_two_tone (p : N) (g : FFLateralSite) (j : TreeN) (a d : TreeR QStar) :
    ffDRPSharp p g j false (ffDRPPacketPair p g j a d) = S p a (ffDRPPacket p g j false) ∧
    ffDRPSharp p g j true (ffDRPPacketPair p g j a d) = S p d (ffDRPPacket p g j true) := by
    unfold ffDRPPacketPair ffDRPSharp
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,ff_drp_packet_gram,
        ite_true,Bool.false_eq_true,Bool.true_eq_false,ite_false,mul_zero,add_zero,zero_add]
    constructor
    · rw [mul_comm a,← mul_assoc,sharp_half_two,one_mul]
    · rw [mul_comm d,← mul_assoc,sharp_half_two,one_mul]

theorem ff_drp_pair_is_actual_bank (p : N) (g : FFLateralSite) (j : TreeN) (a d : TreeR QStar) :
    ffDRPPacketPair p g j a d = ffDRPBank p g j [a+d,a + -d] := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    unfold ffDRPPacketPair ffDRPPacket
    rw [ffDRPBank,ffDRPBank,ffDRPBank,omegaHaarCompletion_add_zero]
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        Bool.false_eq_true,ite_true,ite_false,one_mul,neg_mul]
    rw [right_distrib,right_distrib,neg_mul,left_distrib,left_distrib,mul_neg,
        add_add_add_comm]

theorem ff_drp_sharp_bank_energies (p : N) (g : FFLateralSite) (j : TreeN) (a d : TreeR QStar) :
    let z := ffDRPBank p g j [a+d,a + -d]
    E p (ffDRPSharp p g j false z) = (a*a)*(𝟙+𝟙) ∧
    E p (ffDRPSharp p g j true z) = (d*d)*(𝟙+𝟙) := by
    dsimp only
    rw [← ff_drp_pair_is_actual_bank,(ff_drp_sharp_two_tone p g j a d).1,(ff_drp_sharp_two_tone p g j a d).2,
        omegaHaarCompletion_energy_scale,omegaHaarCompletion_energy_scale,
        ← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
        ff_drp_packet_gram,ff_drp_packet_gram,ite_eq_left rfl,ite_eq_left rfl]
    exact ⟨rfl,rfl⟩

local notation "D" => omegaHaarCompletion_difference

theorem ff_drp_minus_is_swap_defect (p : N) (g : FFLateralSite) (j : TreeN) (x : H p) :
    ffDRPSharp p g j true x =
        S p (ofQ (eps (K := QStar) TreeN.one))
          (D p x (ffJointSwap p (D p (X p g (s j)) (X p g (s (s j)))) x)) := by
    have hd : D p (X p g (s j)) (X p g (s (s j))) = ffDRPPacket p g j true := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        simp only [ffDRPPacket,omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,ite_true,neg_mul,one_mul]
    rw [hd]
    unfold ffDRPSharp ffJointSwap p3jrDyad
    generalize B p (ffDRPPacket p g j true) x = t
    have he (v : H p) : D p x (D p x v) = v := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
            neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    rw [he,omegaHaarCompletion_scale_mul]

theorem ff_drp_sharp_pairing_origin (p : N) (g : FFLateralSite) (j : TreeN) (a d : TreeR QStar)
    (b : Bool) :
    E p (ffDRPSharp p g j b (ffDRPBank p g j [a+d,a + -d])) =
    E p (ffDRPSharp p g (s j) b (ffDRPBank p g (s j) [a + -d,a+d])) := by
    have hd := ff_drp_sharp_bank_energies p g (s j) a (-d)
    rw [neg_neg] at hd
    cases b
    · rw [(ff_drp_sharp_bank_energies p g j a d).1, hd.1]
    · have hsq : (-d)*(-d) = d*d := by rw [mul_neg,neg_mul,neg_neg]
      rw [(ff_drp_sharp_bank_energies p g j a d).2,hd.2,hsq]

theorem ff_drp_sharp_actual_covariance (p : N) (g : FFLateralSite) (f j : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : Bool) (x : H p) :
    ffRecordMixedStep p g f (ffDRPSharp p g j b x) =
        ffDRPSharp p g (s j) b (ffRecordMixedStep p g f x) := by
    have hs (r : TreeR QStar) (y : H p) :
        ffRecordMixedStep p g f (S p r y) = S p r (ffRecordMixedStep p g f y) := by
        unfold ffRecordMixedStep
        rw [show omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) (S p r y) =
            S p r (omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) y) from
            r247_iter_scale p _ _ TreeN.one y r,ff_lateral_limit_scale]
    have hb (v y : H p) : B p (ffRecordMixedStep p g f v) (ffRecordMixedStep p g f y) = B p v y := by
        unfold ffRecordMixedStep
        rw [ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]
    unfold ffDRPSharp
    rw [hs,ff_drp_packet_passes_actual_cell p g f j hf b,
        ← ff_drp_packet_passes_actual_cell p g f j hf b,hb,ff_drp_packet_passes_actual_cell p g f j hf b]

#print axioms LocalStar.Rootless.ff_drp_packet_gram
#print axioms LocalStar.Rootless.ff_drp_sharp_idempotent
#print axioms LocalStar.Rootless.ff_drp_sharp_annihilates_other
#print axioms LocalStar.Rootless.ff_drp_sharp_exact
#print axioms LocalStar.Rootless.ff_drp_packet_advances
#print axioms LocalStar.Rootless.ff_drp_sharp_transport
#print axioms LocalStar.Rootless.ff_drp_packet_passes_actual_cell
#print axioms LocalStar.Rootless.ff_drp_packets_disjoint
#print axioms LocalStar.Rootless.ff_drp_sharp_self_adjoint
#print axioms LocalStar.Rootless.ff_drp_sharp_two_tone
#print axioms LocalStar.Rootless.ff_drp_pair_is_actual_bank
#print axioms LocalStar.Rootless.ff_drp_sharp_bank_energies
#print axioms LocalStar.Rootless.ff_drp_minus_is_swap_defect
#print axioms LocalStar.Rootless.ff_drp_sharp_pairing_origin
#print axioms LocalStar.Rootless.ff_drp_sharp_actual_covariance
end LocalStar.Rootless
