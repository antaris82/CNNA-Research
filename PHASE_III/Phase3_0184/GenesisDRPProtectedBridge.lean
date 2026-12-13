import Phase3_0184.GenesisDRPSharpPackets
import Phase3_0183.GenesisDRPStationaryPort
import Phase3_0174.GenesisPairedLateralEntry

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "i3" => s i2
local notation "i4" => s i3
local notation "i5" => s i4
local notation "R" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode o
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn

private def reg2 : Child (r248Arity i4) := ⟨i2,by decide⟩
private def reg3 : Child (r248Arity i4) := ⟨i3,by decide⟩
private def reg4 : Child (r248Arity i4) := ⟨i4,by decide⟩
private def reg5 : Child (r248Arity i4) := ⟨i5,by decide⟩

def ffDRPRegisterSite (g : FFLateralSite) : FFPairedLateralSite where
    first := ⟨g.z,g.height,g.side,g.address,i4,reg2,reg3,by decide⟩
    secondOut := reg4
    secondIn := reg5
    secondSeparate := by change i4 ≠ i5; decide
    outOut := by change i2 ≠ i4; decide
    outIn := by change i2 ≠ i5; decide
    inOut := by change i3 ≠ i4; decide
    inIn := by change i3 ≠ i5; decide

def ffDRPRegisterLane (g : FFLateralSite) (b : Bool) : FFLateralSite :=
    if b then (ffDRPRegisterSite g).second else (ffDRPRegisterSite g).first

def ffDRPRegisterMode (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) : H p :=
    X p (ffDRPRegisterLane g b) j

def ffDRPRegisterCut (g : FFLateralSite) (b : Bool) : OmegaHaarAnchorIndex :=
    ffComplexCut (ffDRPRegisterLane g b)

def ffDRPRegisterPacket (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) : H p :=
    A p (ffDRPRegisterMode p g b j) (ffDRPRegisterMode p g b (s j))

private theorem reg_mode_gram (p : N) (g : FFLateralSite) (b : Bool) :
    ffCycleGram p (ffDRPRegisterMode p g b) :=
    ff_buffer_arm_gram p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity (ffDRPRegisterLane g b).out

private theorem reg_mode_fixed (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    P p (ffDRPRegisterCut g b) (ffDRPRegisterMode p g b j) = ffDRPRegisterMode p g b j :=
    ff_buffer_read_same p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity (ffDRPRegisterLane g b).out j

private theorem reg_mode_cross (p : N) (g : FFLateralSite) (b d : Bool) (h : b ≠ d) (j : TreeN) :
    P p (ffDRPRegisterCut g b) (ffDRPRegisterMode p g d j) = Z p := by
    cases b <;> cases d
    · exact (h rfl).elim
    · exact ff_buffer_read_cross p g.node i4 reg2 reg4 (by decide) j
    · exact ff_buffer_read_cross p g.node i4 reg4 reg2 (by decide) j
    · exact (h rfl).elim

private theorem reg_binary_out_lt (g : FFLateralSite) (h : g.arity = o) : TreeN.PathLT g.out.idx i2 := by
    have hh := g.out.lt
    change TreeN.PathLT g.out.idx (s (s g.arity)) at hh
    exact (congrArg (fun k => TreeN.PathLT _ (s (s k))) h) ▸ hh

private theorem reg_binary_in_lt (g : FFLateralSite) (h : g.arity = o) : TreeN.PathLT g.inlet.idx i2 := by
    have hh := g.inlet.lt
    change TreeN.PathLT g.inlet.idx (s (s g.arity)) at hh
    exact (congrArg (fun k => TreeN.PathLT _ (s (s k))) h) ▸ hh

private theorem reg_index_ge (g : FFLateralSite) (b : Bool) :
    TreeN.PathLE i2 (ffDRPRegisterLane g b).out.idx := by
    cases b
    · exact TreeN.le_refl _
    · change TreeN.PathLE i2 i4; decide

private theorem reg_ne_out (g : FFLateralSite) (h : g.arity = o) (c : Child (r248Arity i4)) (hc : TreeN.PathLE i2 c.idx) :
    g.out.idx ≠ c.idx := by
    intro he
    have hh := TreeN.lt_of_lt_of_le (reg_binary_out_lt g h) hc
    exact TreeN.lt_irrefl _ (he ▸ hh)

private theorem reg_ne_in (g : FFLateralSite) (h : g.arity = o) (c : Child (r248Arity i4)) (hc : TreeN.PathLE i2 c.idx) :
    g.inlet.idx ≠ c.idx := by
    intro he
    have hh := TreeN.lt_of_lt_of_le (reg_binary_in_lt g h) hc
    exact TreeN.lt_irrefl _ (he ▸ hh)

private theorem reg_arm_source_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (c : Child (r248Arity i4)) (hc : TreeN.PathLE i2 c.idx) (x : H p) (hx : P p (ffBufferRead g.node i4 c) x = x) :
    P p (ffPhaseOutput g) x = Z p ∧
    P p (ffBufferRead g.node g.arity g.inlet) x = Z p := by
    have hd₁ : R251EdgeDisjoint (ffPhaseOutput g) (ffBufferRead g.node i4 c) := by
        apply r188SeparatedCones_disjoint
        exact omega_distinct_child_cones o g.node _ _ (reg_ne_out g h c hc)
    have hd₂ : R251EdgeDisjoint (ffBufferRead g.node g.arity g.inlet) (ffBufferRead g.node i4 c) := by
        apply r188SeparatedCones_disjoint
        exact omega_distinct_child_cones o g.node _ _ (reg_ne_in g h c hc)
    rw [← hx]
    exact ⟨omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd₁,
        omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd₂⟩

private theorem reg_arm_foreign_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (c : Child (r248Arity i4)) (hc : TreeN.PathLE i2 c.idx) (x : H p) (hx : P p (ffBufferRead g.node i4 c) x = x) :
    P p (ffRecordForeign g f) x = Z p := by
    rw [← hx]
    apply omegaHaarCompletion_reminimize_disjoint_zero
    apply r188SeparatedCones_disjoint
    intro v hv
    obtain ⟨t,ht⟩ := hv.1
    let c₀ : Child (r248Arity g.arity) := Child.first (TreeN.zero_lt_succ (s g.arity))
    have hh : OmegaInCone o (omegaStep o g.node g.out.idx) v := by
        refine ⟨t ++ [c₀.idx],?_⟩
        rw [← omega_descend_comp]
        exact ht
    exact omega_distinct_child_cones o g.node g.out.idx c.idx
        (reg_ne_out g h c hc) v ⟨hh,hv.2⟩

theorem ff_drp_original_step_fixes_register_arm (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (c : Child (r248Arity i4)) (hc : TreeN.PathLE i2 c.idx) (x : H p) (hx : P p (ffBufferRead g.node i4 c) x = x) :
    ffRecordMixedStep p g f x = x := by
    obtain ⟨ho,hi⟩ := reg_arm_source_dark p g h c hc x hx
    have hn : omegaHaarCompletion_neg p (Z p) = Z p := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]
    have hr : omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) x = x := by
        unfold omegaHaarCompletion_responseStep
        rw [r234_reflection_zero_mode p _ _ (reg_arm_foreign_dark p g h f c hc x hx),
            r234_reflection_zero_mode p _ _ (by rw [omegaHaarCompletion_reminimize_neg,ho,hn])]
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_right,neg_neg]
    unfold ffRecordMixedStep
    rw [hr]
    apply ff_lateral_limit_off_bank
    intro k
    constructor
    · have hp : P p (ffPhaseOutput g) (X p g k) = X p g k :=
          ff_buffer_read_same p g.node g.arity g.out k
      rw [← hp,omegaHaarCompletion_reminimize_selfAdjoint,ho,omegaHaarCompletion_pair_zero_right]
    · have hp : P p (ffBufferRead g.node g.arity g.inlet) (Y p g k) = Y p g k :=
          ff_buffer_read_same p g.node g.arity g.inlet k
      rw [← hp,omegaHaarCompletion_reminimize_selfAdjoint,hi,omegaHaarCompletion_pair_zero_right]

private theorem reg_sector_source_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b : Bool) (x : H p) (hx : P p (ffDRPRegisterCut g b) x = x) :
    P p (ffPhaseOutput g) x = Z p ∧
    P p (ffBufferRead g.node g.arity g.inlet) x = Z p := by
    cases b
    · exact reg_arm_source_dark p g h reg2 (reg_index_ge g false) x hx
    · exact reg_arm_source_dark p g h reg4 (reg_index_ge g true) x hx

theorem ff_drp_original_step_fixes_register_sector (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (x : H p) (hx : P p (ffDRPRegisterCut g b) x = x) :
    ffRecordMixedStep p g f x = x := by
    cases b
    · exact ff_drp_original_step_fixes_register_arm p g h f reg2 (reg_index_ge g false) x hx
    · exact ff_drp_original_step_fixes_register_arm p g h f reg4 (reg_index_ge g true) x hx

private theorem reg_mode_source_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b : Bool) (j : TreeN) :
    P p (ffPhaseOutput g) (ffDRPRegisterMode p g b j) = Z p ∧
    P p (ffBufferRead g.node g.arity g.inlet) (ffDRPRegisterMode p g b j) = Z p :=
    reg_sector_source_dark p g h b _ (reg_mode_fixed p g b j)

theorem ff_drp_original_step_fixes_register_mode (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (j : TreeN) :
    ffRecordMixedStep p g f (ffDRPRegisterMode p g b j) = ffDRPRegisterMode p g b j :=
    ff_drp_original_step_fixes_register_sector p g h f b _ (reg_mode_fixed p g b j)

private theorem reg_packet_norm (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    B p (ffDRPRegisterPacket p g b j) (ffDRPRegisterPacket p g b j) = 𝟙+𝟙 := by
    have hn : j ≠ s j := fun h => TreeN.lt_irrefl j (by have e := TreeN.lt_succ_self j; rwa [← h] at e)
    simp only [ffDRPRegisterPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        (reg_mode_gram p g b).1,(reg_mode_gram p g b).2 _ _ hn,
        (reg_mode_gram p g b).2 _ _ (Ne.symm hn),add_zero,zero_add]

private theorem reg_source_packet_orth (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b d : Bool) (j k : TreeN) : B p (ffDRPPacket p g j b) (ffDRPRegisterPacket p g d k) = 𝟘 := by
    have hf : P p (ffPhaseOutput g) (ffDRPPacket p g j b) = ffDRPPacket p g j b := by
        unfold ffDRPPacket
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            show P p (ffPhaseOutput g) (X p g (s j)) = X p g (s j) from
                ff_buffer_read_same p g.node g.arity g.out (s j),
            show P p (ffPhaseOutput g) (X p g (s (s j))) = X p g (s (s j)) from
                ff_buffer_read_same p g.node g.arity g.out (s (s j))]
    have hd : P p (ffPhaseOutput g) (ffDRPRegisterPacket p g d k) = Z p := by
        unfold ffDRPRegisterPacket
        rw [omegaHaarCompletion_reminimize_add,(reg_mode_source_dark p g h d k).1,
            (reg_mode_source_dark p g h d (s k)).1,omegaHaarCompletion_zero_add]
    rw [← hf,omegaHaarCompletion_reminimize_selfAdjoint,hd,omegaHaarCompletion_pair_zero_right]

private theorem reg_packet_orth (p : N) (g : FFLateralSite) (b d : Bool) (h : b ≠ d)
    (j k : TreeN) : B p (ffDRPRegisterPacket p g b j) (ffDRPRegisterPacket p g d k) = 𝟘 := by
    have hf : P p (ffDRPRegisterCut g b) (ffDRPRegisterPacket p g b j) = ffDRPRegisterPacket p g b j := by
        unfold ffDRPRegisterPacket
        rw [omegaHaarCompletion_reminimize_add,reg_mode_fixed,reg_mode_fixed]
    have hd : P p (ffDRPRegisterCut g b) (ffDRPRegisterPacket p g d k) = Z p := by
        unfold ffDRPRegisterPacket
        rw [omegaHaarCompletion_reminimize_add,reg_mode_cross p g b d h,reg_mode_cross p g b d h,
            omegaHaarCompletion_zero_add]
    rw [← hf,omegaHaarCompletion_reminimize_selfAdjoint,hd,omegaHaarCompletion_pair_zero_right]

private theorem reg_half_two :
    ofQ (eps (K := QStar) TreeN.one) * (𝟙+𝟙) = 𝟙 := by
    change ofQ (eps (K := QStar) TreeN.one) * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
    rw [← ofQ_add,← ofQ_mul]
    exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

def ffDRPNormTwoSwap (p : N) (u v x : H p) : H p :=
    D p x (S p (ofQ (eps (K := QStar) TreeN.one) * B p (D p u v) x) (D p u v))

private theorem reg_swap_left (p : N) (u v : H p) (hu : B p u u = 𝟙+𝟙)
    (hvu : B p v u = 𝟘) : ffDRPNormTwoSwap p u v u = v := by
    unfold ffDRPNormTwoSwap
    rw [omegaHaarCompletion_pair_difference_left,hu,hvu,neg_zero,add_zero,reg_half_two,
        omegaHaarCompletion_scale_one]
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

private theorem reg_swap_dark (p : N) (u v x : H p) (hu : B p u x = 𝟘) (hv : B p v x = 𝟘) :
    ffDRPNormTwoSwap p u v x = x := by
    unfold ffDRPNormTwoSwap
    rw [omegaHaarCompletion_pair_difference_left,hu,hv,neg_zero,add_zero,mul_zero,
        omegaHaarCompletion_scale_zero,p3gp_difference_zero_right]

private theorem reg_swap_add (p : N) (u v x y : H p) :
    ffDRPNormTwoSwap p u v (A p x y) = A p (ffDRPNormTwoSwap p u v x) (ffDRPNormTwoSwap p u v y) := by
    unfold ffDRPNormTwoSwap
    rw [omegaHaarCompletion_pair_add_right,left_distrib,omegaHaarCompletion_scale_add_scalar]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,neg_add]
    simp only [add_assoc,add_left_comm]

private theorem reg_swap_scale (p : N) (u v x : H p) (a : R) :
    ffDRPNormTwoSwap p u v (S p a x) = S p a (ffDRPNormTwoSwap p u v x) := by
    unfold ffDRPNormTwoSwap
    rw [omegaHaarCompletion_pair_scale_right,← mul_assoc,mul_comm (ofQ (eps (K := QStar) TreeN.one)) a,
        mul_assoc,← omegaHaarCompletion_scale_mul]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,mul_neg,left_distrib]

def ffDRPWriteRegisters (p : N) (g : FFLateralSite) (x : H p) : H p :=
    ffDRPNormTwoSwap p (ffDRPPacket p g o true) (ffDRPRegisterPacket p g true o)
      (ffDRPNormTwoSwap p (ffDRPPacket p g o false) (ffDRPRegisterPacket p g false o) x)

theorem ff_drp_exact_register_write (p : N) (g : FFLateralSite) (h : g.arity = o) (a d : R) :
    ffDRPWriteRegisters p g (ffDRPBank p g o [a+d,a + -d]) =
        A p (S p a (ffDRPRegisterPacket p g false o)) (S p d (ffDRPRegisterPacket p g true o)) := by
    have ha (b : Bool) : B p (ffDRPRegisterPacket p g b o) (ffDRPPacket p g o b) = 𝟘 := by
        rw [omegaHaarCompletion_pair_comm,reg_source_packet_orth p g h]
    rw [← ff_drp_pair_is_actual_bank]
    unfold ffDRPWriteRegisters ffDRPPacketPair
    rw [reg_swap_add,reg_swap_scale,reg_swap_scale,
        reg_swap_left p _ _ (by rw [ff_drp_packet_gram,ite_eq_left rfl]) (ha false),
        reg_swap_dark p (ffDRPPacket p g o false) (ffDRPRegisterPacket p g false o) (ffDRPPacket p g o true)
            (by rw [ff_drp_packet_gram,ite_eq_right (by decide : false ≠ true)])
            (by rw [omegaHaarCompletion_pair_comm,reg_source_packet_orth p g h]),
        reg_swap_add,reg_swap_scale,reg_swap_scale,
        reg_swap_dark p _ _ _ (reg_source_packet_orth p g h true false o o)
            (reg_packet_orth p g true false (by decide) o o),
        reg_swap_left p _ _ (by rw [ff_drp_packet_gram,ite_eq_left rfl]) (ha true)]

private theorem reg_mixed_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    ffRecordMixedStep p g f (A p x y) = A p (ffRecordMixedStep p g f x) (ffRecordMixedStep p g f y) := by
    unfold ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) (A p x y) =
        A p (omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) x)
          (omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) y) from
        r247_iter_add_vec p _ _ TreeN.one x y,ff_lateral_limit_add]

private theorem reg_mixed_scale (p : N) (g : FFLateralSite) (f : TreeN) (a : R) (x : H p) :
    ffRecordMixedStep p g f (S p a x) = S p a (ffRecordMixedStep p g f x) := by
    unfold ffRecordMixedStep
    rw [show omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) (S p a x) =
        S p a (omegaHaarCompletion_responseStep p (ffPhaseOutput g) (ffRecordForeign g f) x) from
        r247_iter_scale p _ _ TreeN.one x a,ff_lateral_limit_scale]

def ffDRPRecordAdvance (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) : H p :=
    ffPairedLateralStep p (ffDRPRegisterSite g) (ffRecordMixedStep p g f x)

private theorem reg_advance_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    ffDRPRecordAdvance p g f (A p x y) = A p (ffDRPRecordAdvance p g f x) (ffDRPRecordAdvance p g f y) := by
    unfold ffDRPRecordAdvance ffPairedLateralStep
    rw [reg_mixed_add,ff_lateral_limit_add,ff_lateral_limit_add]

private theorem reg_advance_scale (p : N) (g : FFLateralSite) (f : TreeN) (a : R) (x : H p) :
    ffDRPRecordAdvance p g f (S p a x) = S p a (ffDRPRecordAdvance p g f x) := by
    unfold ffDRPRecordAdvance ffPairedLateralStep
    rw [reg_mixed_scale,ff_lateral_limit_scale,ff_lateral_limit_scale]

theorem ff_drp_register_advance (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (j : TreeN) :
    ffDRPRecordAdvance p g f (ffDRPRegisterPacket p g b j) = ffDRPRegisterPacket p g b (s j) := by
    have hh (k : TreeN) : ffDRPRecordAdvance p g f (ffDRPRegisterMode p g b k) =
        ffDRPRegisterMode p g b (s k) := by
        unfold ffDRPRecordAdvance
        rw [ff_drp_original_step_fixes_register_mode p g h]
        cases b
        · exact (ff_paired_step_synchronous p (ffDRPRegisterSite g) k).2.2.1
        · exact (ff_paired_step_synchronous p (ffDRPRegisterSite g) k).2.2.2
    unfold ffDRPRegisterPacket
    rw [reg_advance_add,hh,hh]

def ffDRPStored (p : N) (g : FFLateralSite) (a d : R) (j : TreeN) : H p :=
    A p (S p a (ffDRPRegisterPacket p g false j)) (S p d (ffDRPRegisterPacket p g true j))

private theorem reg_stored_advance (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (a d : R) (j : TreeN) :
    ffDRPRecordAdvance p g f (ffDRPStored p g a d j) = ffDRPStored p g a d (s j) := by
    unfold ffDRPStored
    rw [reg_advance_add,reg_advance_scale,reg_advance_scale,
        ff_drp_register_advance p g h,ff_drp_register_advance p g h]

theorem ff_drp_fixed_register_reads (p : N) (g : FFLateralSite) (a d : R) (j : TreeN) :
    P p (ffDRPRegisterCut g false) (ffDRPStored p g a d j) = S p a (ffDRPRegisterPacket p g false j) ∧
    P p (ffDRPRegisterCut g true) (ffDRPStored p g a d j) = S p d (ffDRPRegisterPacket p g true j) := by
    have hv (b : Bool) : P p (ffDRPRegisterCut g b) (ffDRPRegisterPacket p g b j) =
        ffDRPRegisterPacket p g b j := by
        unfold ffDRPRegisterPacket
        rw [omegaHaarCompletion_reminimize_add,reg_mode_fixed,reg_mode_fixed]
    have hz (b e : Bool) (h : b ≠ e) : P p (ffDRPRegisterCut g b) (ffDRPRegisterPacket p g e j) = Z p := by
        unfold ffDRPRegisterPacket
        rw [omegaHaarCompletion_reminimize_add,reg_mode_cross p g b e h,reg_mode_cross p g b e h,
            omegaHaarCompletion_zero_add]
    constructor <;> unfold ffDRPStored
    · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,hv,hz false true (by decide),
          omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
    · rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
          omegaHaarCompletion_reminimize_scale,hv,hz true false (by decide),
          omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

private theorem reg_packet_delayed_orth (p : N) (g : FFLateralSite) (b d : Bool) (k : TreeN) :
    B p (ffDRPRegisterPacket p g b o) (ffDRPRegisterPacket p g d (s (s k))) = 𝟘 := by
    by_cases h : b = d
    · subst d
      have hh : TreeN.PathLT i1 (s (s k)) :=
          TreeN.lt_of_succ_le (TreeN.succ_le_of_lt (TreeN.lt_succ_of_le
            (TreeN.succ_le_of_lt (TreeN.lt_succ_of_le (TreeN.zero_le k)))))
      have h₀ := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self o) (TreeN.le_of_lt hh)
      have hd := TreeN.lt_of_lt_of_le hh (TreeN.le_of_lt (TreeN.lt_succ_self (s (s k))))
      have h₀d := TreeN.lt_of_lt_of_le h₀ (TreeN.le_of_lt (TreeN.lt_succ_self (s (s k))))
      have hn {i j : TreeN} (ht : TreeN.PathLT i j) : i ≠ j := fun he => TreeN.lt_irrefl _ (he ▸ ht)
      simp only [ffDRPRegisterPacket,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        (reg_mode_gram p g b).2 _ _ (hn hh),(reg_mode_gram p g b).2 _ _ (hn h₀),
        (reg_mode_gram p g b).2 _ _ (hn hd),(reg_mode_gram p g b).2 _ _ (hn h₀d),add_zero]
    · exact reg_packet_orth p g b d h _ _

theorem ff_drp_write_leaves_older_packets (p : N) (g : FFLateralSite) (h : g.arity = o)
    (a d : R) (j : TreeN) :
    ffDRPWriteRegisters p g (ffDRPStored p g a d (s (s j))) = ffDRPStored p g a d (s (s j)) := by
    have hh (b e : Bool) :
        ffDRPNormTwoSwap p (ffDRPPacket p g o b) (ffDRPRegisterPacket p g b o)
            (ffDRPRegisterPacket p g e (s (s j))) = ffDRPRegisterPacket p g e (s (s j)) :=
        reg_swap_dark p _ _ _ (reg_source_packet_orth p g h b e o (s (s j))) (reg_packet_delayed_orth p g b e j)
    unfold ffDRPWriteRegisters ffDRPStored
    rw [reg_swap_add,reg_swap_scale,reg_swap_scale,hh,hh,reg_swap_add,reg_swap_scale,reg_swap_scale,hh,hh]

def ffDRPProtectedRound (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) : H p :=
    ffDRPRecordAdvance p g f (ffDRPRecordAdvance p g f (ffDRPWriteRegisters p g x))

theorem ff_drp_protected_first_write (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (a d : R) :
    ffDRPProtectedRound p g f (ffDRPBank p g o [a+d,a + -d]) = ffDRPStored p g a d i2 := by
    unfold ffDRPProtectedRound
    rw [ff_drp_exact_register_write p g h]
    change ffDRPRecordAdvance p g f (ffDRPRecordAdvance p g f (ffDRPStored p g a d o)) = _
    rw [reg_stored_advance p g h,reg_stored_advance p g h]

theorem ff_drp_protected_retains (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (a d : R) (j : TreeN) :
    ffDRPProtectedRound p g f (ffDRPStored p g a d (s (s j))) = ffDRPStored p g a d (s (s (s (s j)))) := by
    unfold ffDRPProtectedRound
    rw [ff_drp_write_leaves_older_packets p g h,reg_stored_advance p g h,reg_stored_advance p g h]

theorem ff_drp_protected_round_add (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    ffDRPProtectedRound p g f (A p x y) =
        A p (ffDRPProtectedRound p g f x) (ffDRPProtectedRound p g f y) := by
    unfold ffDRPProtectedRound ffDRPWriteRegisters
    rw [reg_swap_add,reg_swap_add,reg_advance_add,reg_advance_add]

theorem ff_drp_protected_write_with_old_record (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (a d u v : R) (j : TreeN) :
    ffDRPProtectedRound p g f (A p (ffDRPBank p g o [a+d,a + -d])
        (ffDRPStored p g u v (s (s j)))) =
      A p (ffDRPStored p g a d i2) (ffDRPStored p g u v (s (s (s (s j))))) := by
    rw [ff_drp_protected_round_add,ff_drp_protected_first_write p g h,ff_drp_protected_retains p g h]

theorem ff_drp_protected_fixed_energy (p : N) (g : FFLateralSite) (a d : R) (j : TreeN) :
    omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g false) (ffDRPStored p g a d j)) = a*a*(𝟙+𝟙) ∧
    omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g true) (ffDRPStored p g a d j)) = d*d*(𝟙+𝟙) := by
    obtain ⟨hl,hr⟩ := ff_drp_fixed_register_reads p g a d j
    rw [hl,hr,omegaHaarCompletion_energy_scale,omegaHaarCompletion_energy_scale,
        ← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,reg_packet_norm,reg_packet_norm]
    exact ⟨rfl,rfl⟩

theorem ff_drp_register_advance_preserves_cut (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (x : H p) (hx : P p (ffDRPRegisterCut g b) x = x) :
    P p (ffDRPRegisterCut g b) (ffDRPRecordAdvance p g f x) = ffDRPRecordAdvance p g f x := by
    unfold ffDRPRecordAdvance
    rw [ff_drp_original_step_fixes_register_sector p g h f b x hx]
    let r := ffDRPRegisterSite g
    cases b
    · have h₁ := ff_lateral_limit_outgoing p r.first x hx
      have h₂ := ff_lateral_other_cut_fixed p r.second false r.first.out r.outOut r.outIn
          (ffLateralLimit p r.first false x)
      change ffLateralLimit p r.second false
          (P p (ffComplexCut r.first) (ffLateralLimit p r.first false x)) =
          P p (ffComplexCut r.first) (ffLateralLimit p r.first false x) at h₂
      rw [h₁] at h₂
      change P p (ffComplexCut r.first) (ffLateralLimit p r.second false (ffLateralLimit p r.first false x)) = ffLateralLimit p r.second false (ffLateralLimit p r.first false x)
      rw [h₂]
      exact h₁
    · have h₂ := ff_lateral_other_cut_fixed p r.first false r.secondOut (Ne.symm r.outOut) (Ne.symm r.inOut) x
      change ffLateralLimit p r.first false (P p (ffComplexCut r.second) x) =
          P p (ffComplexCut r.second) x at h₂
      change P p (ffComplexCut r.second) x = x at hx
      rw [hx] at h₂
      change P p (ffComplexCut r.second) (ffLateralLimit p r.second false (ffLateralLimit p r.first false x)) = ffLateralLimit p r.second false (ffLateralLimit p r.first false x)
      rw [h₂]
      exact ff_lateral_limit_outgoing p r.second x hx

def ffDRPProtectedAge : TreeN → TreeN
    | [] => o
    | _ :: k => s (s (ffDRPProtectedAge k))

theorem ff_drp_protected_iterate (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (a d : R) (n : TreeN) :
    cnnaMemory_iter p (ffDRPProtectedRound p g f) (s n) (ffDRPBank p g o [a+d,a + -d]) =
        ffDRPStored p g a d (s (s (ffDRPProtectedAge n))) := by
    induction n with
    | nil => exact ff_drp_protected_first_write p g h f a d
    | cons k n ih =>
        cases k
        change ffDRPProtectedRound p g f
            (cnnaMemory_iter p (ffDRPProtectedRound p g f) (s n) (ffDRPBank p g o [a+d,a + -d])) = _
        rw [ih,ff_drp_protected_retains p g h]
        rfl

theorem ff_drp_forever_fixed_energy (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (a d : R) (n : TreeN) :
    let y := cnnaMemory_iter p (ffDRPProtectedRound p g f) (s n) (ffDRPBank p g o [a+d,a + -d])
    omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g false) y) = a*a*(𝟙+𝟙) ∧
    omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g true) y) = d*d*(𝟙+𝟙) := by
    dsimp only
    rw [ff_drp_protected_iterate p g h]
    exact ff_drp_protected_fixed_energy p g a d _

def ffDRPRegisterInMode (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) : H p :=
    Y p (ffDRPRegisterLane g b) j

def ffDRPRegisterPrecursor (p : N) (g : FFLateralSite) (b : Bool) : H p :=
    D p (ffDRPRegisterInMode p g b i1) (ffDRPRegisterInMode p g b o)

def ffDRPRegisterContrast (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) : H p :=
    D p (ffDRPRegisterMode p g b j) (ffDRPRegisterMode p g b (s j))

private def reg_in_child (b : Bool) : Child (r248Arity i4) := if b then reg5 else reg3

private theorem reg_in_mode_fixed (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    P p (ffBufferRead g.node i4 (reg_in_child b)) (ffDRPRegisterInMode p g b j) =
        ffDRPRegisterInMode p g b j := by
    cases b
    · exact ff_buffer_read_same p g.node i4 reg3 j
    · exact ff_buffer_read_same p g.node i4 reg5 j

private theorem reg_in_ge (b : Bool) :
    TreeN.PathLE i2 (reg_in_child b).idx := by
    cases b
    · change TreeN.PathLE i2 i3; decide
    · change TreeN.PathLE i2 i5; decide

private theorem reg_in_cross (p : N) (g : FFLateralSite) (b d : Bool) (j : TreeN) :
    P p (ffDRPRegisterCut g b) (ffDRPRegisterInMode p g d j) = Z p := by
    cases b <;> cases d
    · exact ff_buffer_read_cross p g.node i4 reg2 reg3 (by decide) j
    · exact ff_buffer_read_cross p g.node i4 reg2 reg5 (by decide) j
    · exact ff_buffer_read_cross p g.node i4 reg4 reg3 (by decide) j
    · exact ff_buffer_read_cross p g.node i4 reg4 reg5 (by decide) j

theorem ff_drp_register_precursor_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b d : Bool) :
    let x := ffDRPRegisterPrecursor p g d
    P p (ffDRPRegisterCut g b) x = Z p ∧
    P p (ffPhaseOutput g) x = Z p ∧
    P p (ffBufferRead g.node g.arity g.inlet) x = Z p ∧
    P p (ffRecordForeign g f) x = Z p := by
    have hl (j : TreeN) := reg_arm_source_dark p g h (reg_in_child d) (reg_in_ge d)
        (ffDRPRegisterInMode p g d j) (reg_in_mode_fixed p g d j)
    have hf (j : TreeN) := reg_arm_foreign_dark p g h f (reg_in_child d) (reg_in_ge d)
        (ffDRPRegisterInMode p g d j) (reg_in_mode_fixed p g d j)
    dsimp only
    unfold ffDRPRegisterPrecursor
    simp only [omegaHaarCompletion_reminimize_difference,reg_in_cross,(hl i1).1,(hl o).1,
        (hl i1).2,(hl o).2,hf,p3gp_difference_zero_right,and_self]

private theorem reg_advance_in (p : N) (g : FFLateralSite) (h : g.arity = o) (f : TreeN)
    (b : Bool) :
    ffDRPRecordAdvance p g f (ffDRPRegisterInMode p g b o) = ffDRPRegisterMode p g b o ∧
    ffDRPRecordAdvance p g f (ffDRPRegisterInMode p g b i1) = ffDRPRegisterInMode p g b o := by
    let r := ffDRPRegisterSite g
    have ht (j : TreeN) := ff_drp_original_step_fixes_register_arm p g h f
        (reg_in_child b) (reg_in_ge b) _ (reg_in_mode_fixed p g b j)
    constructor <;> unfold ffDRPRecordAdvance <;> rw [ht]
    · cases b
      · exact (ff_paired_step_synchronous p r o).1
      · exact (ff_paired_step_synchronous p r o).2.1
    · cases b
      · have ho := ff_lateral_other_cut_fixed p r.second false r.first.inlet r.inOut r.inIn
            (Y p r.first o)
        change ffLateralLimit p r.second false (P p (ffBufferRead g.node i4 reg3) (Y p r.first o)) = P p (ffBufferRead g.node i4 reg3) (Y p r.first o) at ho
        rw [show P p (ffBufferRead g.node i4 reg3) (Y p r.first o) = Y p r.first o from
            ff_buffer_read_same p g.node i4 reg3 o] at ho
        change ffLateralLimit p r.second false (ffLateralLimit p r.first false (Y p r.first i1)) = Y p r.first o
        rw [(ff_lateral_limit_arrows p r.first o).2.2.1]
        exact ho
      · have ho := ff_lateral_other_cut_fixed p r.first false r.secondIn (Ne.symm r.outIn) (Ne.symm r.inIn)
            (Y p r.second i1)
        change ffLateralLimit p r.first false (P p (ffBufferRead g.node i4 reg5) (Y p r.second i1)) = P p (ffBufferRead g.node i4 reg5) (Y p r.second i1) at ho
        rw [show P p (ffBufferRead g.node i4 reg5) (Y p r.second i1) = Y p r.second i1 from
            ff_buffer_read_same p g.node i4 reg5 i1] at ho
        change ffLateralLimit p r.second false (ffLateralLimit p r.first false (Y p r.second i1)) = Y p r.second o
        rw [ho]
        exact (ff_lateral_limit_arrows p r.second o).2.2.1

private theorem reg_advance_mode (p : N) (g : FFLateralSite) (h : g.arity = o) (f : TreeN)
    (b : Bool) (k : TreeN) :
    ffDRPRecordAdvance p g f (ffDRPRegisterMode p g b k) = ffDRPRegisterMode p g b (s k) := by
    unfold ffDRPRecordAdvance
    rw [ff_drp_original_step_fixes_register_mode p g h]
    cases b
    · exact (ff_paired_step_synchronous p (ffDRPRegisterSite g) k).2.2.1
    · exact (ff_paired_step_synchronous p (ffDRPRegisterSite g) k).2.2.2

private theorem reg_advance_difference (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    ffDRPRecordAdvance p g f (D p x y) = D p (ffDRPRecordAdvance p g f x) (ffDRPRecordAdvance p g f y) := by
    have hd (u v : H p) : D p u v = A p u (S p (-𝟙) v) := by
        apply omegaHaarCompletion_pair_ext p
        intro z
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_add_right,
            omegaHaarCompletion_pair_scale_right,neg_mul,one_mul]
    rw [hd,reg_advance_add,reg_advance_scale,← hd]

private theorem reg_source_fixed (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    P p (ffPhaseOutput g) (ffDRPPacket p g j b) = ffDRPPacket p g j b := by
    unfold ffDRPPacket
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        show P p (ffPhaseOutput g) (X p g (s j)) = X p g (s j) from
            ff_buffer_read_same p g.node g.arity g.out (s j),
        show P p (ffPhaseOutput g) (X p g (s (s j))) = X p g (s (s j)) from
            ff_buffer_read_same p g.node g.arity g.out (s (s j))]

private theorem reg_packet_fixed (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    P p (ffDRPRegisterCut g b) (ffDRPRegisterPacket p g b j) = ffDRPRegisterPacket p g b j := by
    unfold ffDRPRegisterPacket
    rw [omegaHaarCompletion_reminimize_add,reg_mode_fixed,reg_mode_fixed]

private theorem reg_pre_writer (p : N) (g : FFLateralSite) (h : g.arity = o) (f : TreeN) (b : Bool) :
    ffDRPWriteRegisters p g (ffDRPRegisterPrecursor p g b) = ffDRPRegisterPrecursor p g b := by
    have hh (d : Bool) :
        ffDRPNormTwoSwap p (ffDRPPacket p g o d) (ffDRPRegisterPacket p g d o)
            (ffDRPRegisterPrecursor p g b) = ffDRPRegisterPrecursor p g b := by
        apply reg_swap_dark
        · rw [← reg_source_fixed p g d o,omegaHaarCompletion_reminimize_selfAdjoint,
              (ff_drp_register_precursor_dark p g h f d b).2.1,omegaHaarCompletion_pair_zero_right]
        · rw [← reg_packet_fixed p g d o,omegaHaarCompletion_reminimize_selfAdjoint,
              (ff_drp_register_precursor_dark p g h f d b).1,omegaHaarCompletion_pair_zero_right]
    unfold ffDRPWriteRegisters
    rw [hh,hh]

theorem ff_drp_register_precursor_writes (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) :
    ffDRPProtectedRound p g f (ffDRPRegisterPrecursor p g b) = ffDRPRegisterContrast p g b o := by
    unfold ffDRPProtectedRound ffDRPRegisterContrast
    rw [reg_pre_writer p g h f]
    unfold ffDRPRegisterPrecursor
    simp only [reg_advance_difference,
        (reg_advance_in p g h f b).2,(reg_advance_in p g h f b).1,
        reg_advance_mode p g h]

theorem ff_drp_register_contrast_cut (p : N) (g : FFLateralSite) (b d : Bool) (j : TreeN) :
    P p (ffDRPRegisterCut g b) (ffDRPRegisterContrast p g d j) =
        if b = d then ffDRPRegisterContrast p g d j else Z p := by
    by_cases h : b = d
    · subst d
      unfold ffDRPRegisterContrast
      rw [ite_eq_left rfl,omegaHaarCompletion_reminimize_difference,reg_mode_fixed,reg_mode_fixed]
    · unfold ffDRPRegisterContrast
      rw [ite_eq_right h,omegaHaarCompletion_reminimize_difference,reg_mode_cross p g b d h,
          reg_mode_cross p g b d h,p3gp_difference_zero_right]

private theorem reg_contrast_dark_writer (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b d : Bool) (j : TreeN) (hj : j = o ∨ TreeN.PathLT i1 j) :
    ffDRPNormTwoSwap p (ffDRPPacket p g o b) (ffDRPRegisterPacket p g b o)
        (ffDRPRegisterContrast p g d j) = ffDRPRegisterContrast p g d j := by
    apply reg_swap_dark
    · unfold ffDRPRegisterContrast
      rw [← reg_source_fixed p g b o,omegaHaarCompletion_reminimize_selfAdjoint,
          omegaHaarCompletion_reminimize_difference,(reg_mode_source_dark p g h d j).1,
          (reg_mode_source_dark p g h d (s j)).1,p3gp_difference_zero_right,
          omegaHaarCompletion_pair_zero_right]
    · by_cases hb : b = d
      · subst b
        rcases hj with hj | hj
        · subst j
          have hn : o ≠ i1 := by decide
          rw [ffDRPRegisterPacket,ffDRPRegisterContrast,omegaHaarCompletion_pair_add_left]
          simp only [omegaHaarCompletion_pair_difference_right,(reg_mode_gram p g d).1,
              (reg_mode_gram p g d).2 _ _ hn,(reg_mode_gram p g d).2 _ _ (Ne.symm hn),
              neg_zero,add_zero,zero_add,add_neg_cancel]
        · have h₀ := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self o) (TreeN.le_of_lt hj)
          have hd := TreeN.lt_of_lt_of_le hj (TreeN.le_of_lt (TreeN.lt_succ_self j))
          have h₀d := TreeN.lt_of_lt_of_le h₀ (TreeN.le_of_lt (TreeN.lt_succ_self j))
          have hn {i k : TreeN} (ht : TreeN.PathLT i k) : i ≠ k := fun he => TreeN.lt_irrefl _ (he ▸ ht)
          simp only [ffDRPRegisterPacket,ffDRPRegisterContrast,omegaHaarCompletion_pair_add_left,
              omegaHaarCompletion_pair_difference_right,(reg_mode_gram p g d).2 _ _ (hn h₀),
              (reg_mode_gram p g d).2 _ _ (hn hj),(reg_mode_gram p g d).2 _ _ (hn h₀d),
              (reg_mode_gram p g d).2 _ _ (hn hd),neg_zero,add_zero]
      · rw [← reg_packet_fixed p g b o,omegaHaarCompletion_reminimize_selfAdjoint,
            ff_drp_register_contrast_cut,ite_eq_right hb,omegaHaarCompletion_pair_zero_right]

theorem ff_drp_register_contrast_retains (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (j : TreeN) (hj : j = o ∨ TreeN.PathLT i1 j) :
    ffDRPProtectedRound p g f (ffDRPRegisterContrast p g b j) =
        ffDRPRegisterContrast p g b (s (s j)) := by
    unfold ffDRPProtectedRound ffDRPWriteRegisters
    rw [reg_contrast_dark_writer p g h false b j hj,reg_contrast_dark_writer p g h true b j hj]
    unfold ffDRPRegisterContrast
    simp only [reg_advance_difference,reg_advance_mode p g h]

theorem ff_drp_register_precursor_iterate (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (n : TreeN) :
    cnnaMemory_iter p (ffDRPProtectedRound p g f) (s n) (ffDRPRegisterPrecursor p g b) =
        ffDRPRegisterContrast p g b (ffDRPProtectedAge n) := by
    have ha (k : TreeN) : ffDRPProtectedAge k = o ∨ TreeN.PathLT i1 (ffDRPProtectedAge k) := by
        cases k with
        | nil => exact Or.inl rfl
        | cons a k =>
            change _ ∨ TreeN.PathLT i1 (s (s (ffDRPProtectedAge k)))
            exact Or.inr (TreeN.lt_of_succ_le (TreeN.succ_le_of_lt (TreeN.lt_succ_of_le
                (TreeN.succ_le_of_lt (TreeN.lt_succ_of_le (TreeN.zero_le (ffDRPProtectedAge k)))))))
    induction n with
    | nil => exact ff_drp_register_precursor_writes p g h f b
    | cons k n ih =>
        cases k
        change ffDRPProtectedRound p g f
            (cnnaMemory_iter p (ffDRPProtectedRound p g f) (s n) (ffDRPRegisterPrecursor p g b)) = _
        rw [ih,ff_drp_register_contrast_retains p g h f b _ (ha n)]
        rfl

theorem ff_drp_register_contrast_norm (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    B p (ffDRPRegisterContrast p g b j) (ffDRPRegisterContrast p g b j) = 𝟙+𝟙 := by
    have hn : j ≠ s j := fun h => TreeN.lt_irrefl j (by have e := TreeN.lt_succ_self j; rwa [← h] at e)
    simp only [ffDRPRegisterContrast,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,(reg_mode_gram p g b).1,
        (reg_mode_gram p g b).2 _ _ hn,(reg_mode_gram p g b).2 _ _ (Ne.symm hn),
        neg_zero,add_zero,zero_add,neg_neg]

theorem ff_drp_register_precursor_energy_history (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b d : Bool) (n : TreeN) :
    let y := cnnaMemory_iter p (ffDRPProtectedRound p g f) (s n) (ffDRPRegisterPrecursor p g d)
    omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g b) y) = if b = d then 𝟙+𝟙 else 𝟘 := by
    dsimp only
    rw [ff_drp_register_precursor_iterate p g h,ff_drp_register_contrast_cut]
    by_cases hb : b = d
    · rw [ite_eq_left hb,ite_eq_left hb,← omegaHaarCompletion_pair_self,
          ff_drp_register_contrast_norm]
    · rw [ite_eq_right hb,ite_eq_right hb,← omegaHaarCompletion_pair_self,
          omegaHaarCompletion_pair_zero_right]
def ffDRPRegisterLag (p : N) (g : FFLateralSite) (f : TreeN) (b : Bool) (x : H p) : R :=
    B p (P p (ffDRPRegisterCut g b) x)
        (ffDRPRecordAdvance p g f (P p (ffDRPRegisterCut g b) x))

theorem ff_drp_register_lag_separates (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (i j : TreeN) :
    ffDRPRegisterLag p g f b (ffDRPRegisterPacket p g b i) = 𝟙 ∧
    ffDRPRegisterLag p g f b (ffDRPRegisterContrast p g b j) = -𝟙 := by
    have hn (k : TreeN) : k ≠ s k := fun he => TreeN.lt_irrefl k (by have e := TreeN.lt_succ_self k; rwa [← he] at e)
    have hnn (k : TreeN) : k ≠ s (s k) := fun he =>
        TreeN.lt_irrefl k (by
            have e := TreeN.lt_of_lt_of_le (TreeN.lt_succ_self k) (TreeN.le_of_lt (TreeN.lt_succ_self (s k)))
            rwa [← he] at e)
    constructor
    · unfold ffDRPRegisterLag
      rw [reg_packet_fixed,ff_drp_register_advance p g h]
      simp only [ffDRPRegisterPacket,omegaHaarCompletion_pair_add_left,
          omegaHaarCompletion_pair_add_right,(reg_mode_gram p g b).1,
          (reg_mode_gram p g b).2 _ _ (hn i),(reg_mode_gram p g b).2 _ _ (hn (s i)),
          (reg_mode_gram p g b).2 _ _ (hnn i),add_zero,zero_add]
    · unfold ffDRPRegisterLag
      rw [ff_drp_register_contrast_cut,ite_eq_left rfl]
      simp only [ffDRPRegisterContrast,reg_advance_difference,reg_advance_mode p g h,
          omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
          (reg_mode_gram p g b).1,(reg_mode_gram p g b).2 _ _ (hn j),
          (reg_mode_gram p g b).2 _ _ (hn (s j)),(reg_mode_gram p g b).2 _ _ (hnn j),
          neg_zero,add_zero,zero_add]

def ffDRPRegisterGenuine (p : N) (g : FFLateralSite) (b : Bool) : H p :=
    if b then ffDRPBank p g o [(𝟘 : R)+𝟙,𝟘 + -𝟙] else
        ffDRPBank p g o [(𝟙 : R)+𝟘,𝟙 + -𝟘]

private theorem reg_stored_single (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    (if b then ffDRPStored p g 𝟘 𝟙 j else ffDRPStored p g 𝟙 𝟘 j) =
        ffDRPRegisterPacket p g b j := by
    cases b <;> simp only [Bool.false_eq_true, reduceIte, ffDRPStored,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add]

theorem ff_drp_register_genuine_iterate (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (n : TreeN) :
    cnnaMemory_iter p (ffDRPProtectedRound p g f) (s n) (ffDRPRegisterGenuine p g b) =
        ffDRPRegisterPacket p g b (s (s (ffDRPProtectedAge n))) := by
    rw [← reg_stored_single p g b]
    cases b
    · exact ff_drp_protected_iterate p g h f 𝟙 𝟘 n
    · exact ff_drp_protected_iterate p g h f 𝟘 𝟙 n

theorem ff_drp_register_same_energy_different_lag (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b d : Bool) (n : TreeN) :
    let x := cnnaMemory_iter p (ffDRPProtectedRound p g f) (s n) (ffDRPRegisterGenuine p g d)
    let y := cnnaMemory_iter p (ffDRPProtectedRound p g f) (s n) (ffDRPRegisterPrecursor p g d)
    omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g b) x) =
        omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g b) y) ∧
    ffDRPRegisterLag p g f d x = 𝟙 ∧ ffDRPRegisterLag p g f d y = -𝟙 := by
    dsimp only
    constructor
    · rw [ff_drp_register_precursor_energy_history p g h,
          ff_drp_register_genuine_iterate p g h]
      by_cases he : b = d
      · subst b
        rw [ite_eq_left rfl,reg_packet_fixed,← omegaHaarCompletion_pair_self,reg_packet_norm]
      · rw [ite_eq_right he]
        unfold ffDRPRegisterPacket
        rw [omegaHaarCompletion_reminimize_add,reg_mode_cross p g b d he,reg_mode_cross p g b d he,
            omegaHaarCompletion_zero_add,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right]
    · rw [ff_drp_register_genuine_iterate p g h,ff_drp_register_precursor_iterate p g h]
      exact ff_drp_register_lag_separates p g h f d _ _

theorem ff_drp_register_genuine_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b d : Bool) : P p (ffDRPRegisterCut g b) (ffDRPRegisterGenuine p g d) = Z p := by
    have hh (j : TreeN) : P p (ffDRPRegisterCut g b) (X p g j) = Z p := by
        have hfix : P p (ffPhaseOutput g) (X p g j) = X p g j :=
            ff_buffer_read_same p g.node g.arity g.out j
        have hd : P p (ffDRPRegisterCut g b) (P p (ffPhaseOutput g) (X p g j)) = Z p := by
            apply omegaHaarCompletion_reminimize_disjoint_zero
            apply r188SeparatedCones_disjoint
            cases b
            · exact omega_distinct_child_cones o g.node _ _ (Ne.symm (reg_ne_out g h reg2 (reg_index_ge g false)))
            · exact omega_distinct_child_cones o g.node _ _ (Ne.symm (reg_ne_out g h reg4 (reg_index_ge g true)))
        rwa [hfix] at hd
    cases d <;> simp only [ffDRPRegisterGenuine,Bool.false_eq_true,reduceIte,ffDRPBank,
        omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,hh,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_reminimize_zero]

theorem ff_drp_register_all_energy_histories_match (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b d : Bool) (n : TreeN) :
    let E := fun x => omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g b)
        (cnnaMemory_iter p (ffDRPProtectedRound p g f) n x))
    E (ffDRPRegisterGenuine p g d) = E (ffDRPRegisterPrecursor p g d) := by
    cases n with
    | nil =>
        change omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g b) (ffDRPRegisterGenuine p g d)) =
            omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g b) (ffDRPRegisterPrecursor p g d))
        rw [ff_drp_register_genuine_dark p g h,(ff_drp_register_precursor_dark p g h f b d).1]
    | cons k n =>
        cases k
        exact (ff_drp_register_same_energy_different_lag p g h f b d n).1


theorem ff_drp_record_advance_isometry (p : N) (g : FFLateralSite) (f : TreeN) (x y : H p) :
    B p (ffDRPRecordAdvance p g f x) (ffDRPRecordAdvance p g f y) = B p x y := by
    unfold ffDRPRecordAdvance ffPairedLateralStep ffRecordMixedStep
    rw [ff_lateral_limit_pair,ff_lateral_limit_pair,ff_lateral_limit_pair,
        omegaHaarCompletion_responseStep_pair]

theorem ff_drp_norm_two_swap_selfadjoint (p : N) (u v x y : H p) :
    B p (ffDRPNormTwoSwap p u v x) y = B p x (ffDRPNormTwoSwap p u v y) := by
    unfold ffDRPNormTwoSwap
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_comm p x (D p u v),mul_assoc,mul_assoc,
        mul_comm (B p (D p u v) x) (B p (D p u v) y)]

private theorem reg_swap_involutive (p : N) (u v x : H p) (hu : B p u u = 𝟙+𝟙)
    (hv : B p v v = 𝟙+𝟙) (huv : B p u v = 𝟘) :
    ffDRPNormTwoSwap p u v (ffDRPNormTwoSwap p u v x) = x := by
    let d := D p u v
    let c : R := ofQ (eps (K := QStar) TreeN.one)
    have hvu : B p v u = 𝟘 := by rw [omegaHaarCompletion_pair_comm,huv]
    have hdd : B p d d = (𝟙+𝟙)+(𝟙+𝟙) := by
        dsimp only [d]
        simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
            hu,hv,huv,hvu,neg_zero,add_zero,zero_add,neg_neg]
    have hcd : c * B p d d = 𝟙+𝟙 := by
        rw [hdd,left_distrib]
        rw [show c * (𝟙+𝟙) = 𝟙 from reg_half_two]
    have hp : B p d (D p x (S p (c * B p d x) d)) = -B p d x := by
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
            mul_comm c (B p d x),mul_assoc,hcd,left_distrib,mul_one,neg_add,← add_assoc,add_neg_cancel,zero_add]
    change D p (D p x (S p (c * B p d x) d)) (S p (c * B p d (D p x (S p (c * B p d x) d))) d) = x
    rw [hp,mul_neg]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        neg_mul,neg_neg,add_assoc,neg_add_cancel,add_zero]

theorem ff_drp_writer_isometry (p : N) (g : FFLateralSite) (h : g.arity = o) (x y : H p) :
    B p (ffDRPWriteRegisters p g x) (ffDRPWriteRegisters p g y) = B p x y := by
    have hh (b : Bool) (x y : H p) :
        B p (ffDRPNormTwoSwap p (ffDRPPacket p g o b) (ffDRPRegisterPacket p g b o) x)
            (ffDRPNormTwoSwap p (ffDRPPacket p g o b) (ffDRPRegisterPacket p g b o) y) = B p x y := by
        rw [ff_drp_norm_two_swap_selfadjoint,
            reg_swap_involutive p _ _ _ (by rw [ff_drp_packet_gram,ite_eq_left rfl])
                (reg_packet_norm p g b o) (reg_source_packet_orth p g h b b o o)]
    unfold ffDRPWriteRegisters
    rw [hh,hh]

theorem ff_drp_protected_round_isometry (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (x y : H p) :
    B p (ffDRPProtectedRound p g f x) (ffDRPProtectedRound p g f y) = B p x y := by
    unfold ffDRPProtectedRound
    rw [ff_drp_record_advance_isometry,ff_drp_record_advance_isometry,ff_drp_writer_isometry p g h]

def ffDRPProtectedRounds (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) (n : TreeN) : H p :=
    cnnaMemory_iter p (ffDRPProtectedRound p g f) n x

theorem ff_drp_protected_rounds_succ (p : N) (g : FFLateralSite) (f : TreeN) (x : H p) (n : TreeN) :
    ffDRPProtectedRounds p g f x (s n) = ffDRPProtectedRound p g f (ffDRPProtectedRounds p g f x n) := rfl

theorem ff_drp_protected_rounds_energy (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (x : H p) (n : TreeN) :
    omegaHaarCompletion_energy p (ffDRPProtectedRounds p g f x n) = omegaHaarCompletion_energy p x := by
    induction n with
    | nil => rfl
    | cons k n ih =>
        cases k
        rw [show ffDRPProtectedRounds p g f x (UnitChild.only :: n) = _ from ff_drp_protected_rounds_succ p g f x n,
            ← omegaHaarCompletion_pair_self,ff_drp_protected_round_isometry p g h,
            omegaHaarCompletion_pair_self,ih]


private theorem reg_writer_add (p : N) (g : FFLateralSite) (x y : H p) :
    ffDRPWriteRegisters p g (A p x y) = A p (ffDRPWriteRegisters p g x) (ffDRPWriteRegisters p g y) := by
    unfold ffDRPWriteRegisters
    rw [reg_swap_add,reg_swap_add]

private theorem reg_swap_right (p : N) (u v : H p) (hv : B p v v = 𝟙+𝟙) (huv : B p u v = 𝟘) :
    ffDRPNormTwoSwap p u v v = u := by
    unfold ffDRPNormTwoSwap
    rw [omegaHaarCompletion_pair_difference_left,huv,hv,zero_add,mul_neg,reg_half_two]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        neg_mul,one_mul,neg_neg,add_comm,neg_add,← add_assoc]
    rw [add_assoc,add_neg_cancel,add_zero]

private def reg_nat_age : TreeN → TreeN
    | [] => o
    | _ :: n => s (s (reg_nat_age n))

private theorem reg_writer_kernel_pair (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b : Bool) (x : H p) :
    B p (ffDRPRegisterPacket p g b o) (ffDRPWriteRegisters p g x) =
        B p (ffDRPPacket p g o b) x := by
    unfold ffDRPWriteRegisters
    rw [← ff_drp_norm_two_swap_selfadjoint,← ff_drp_norm_two_swap_selfadjoint]
    cases b
    · rw [reg_swap_dark p _ _ _ (reg_source_packet_orth p g h true false o o)
            (reg_packet_orth p g true false (by decide) o o),
          reg_swap_right p _ _ (reg_packet_norm p g false o) (reg_source_packet_orth p g h false false o o)]
    · rw [reg_swap_right p _ _ (reg_packet_norm p g true o) (reg_source_packet_orth p g h true true o o),
          reg_swap_dark p _ _ _ (by rw [ff_drp_packet_gram,ite_eq_right (by decide : false ≠ true)])
            (by rw [omegaHaarCompletion_pair_comm,reg_source_packet_orth p g h])]

private theorem reg_writer_older_kernel_pair (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b : Bool) (j : TreeN) (x : H p) :
    B p (ffDRPRegisterPacket p g b (s (s j))) (ffDRPWriteRegisters p g x) =
        B p (ffDRPRegisterPacket p g b (s (s j))) x := by
    have hh (d : Bool) :
        ffDRPNormTwoSwap p (ffDRPPacket p g o d) (ffDRPRegisterPacket p g d o)
            (ffDRPRegisterPacket p g b (s (s j))) = ffDRPRegisterPacket p g b (s (s j)) :=
        reg_swap_dark p _ _ _ (reg_source_packet_orth p g h d b o (s (s j))) (reg_packet_delayed_orth p g d b j)
    unfold ffDRPWriteRegisters
    rw [← ff_drp_norm_two_swap_selfadjoint,← ff_drp_norm_two_swap_selfadjoint,hh,hh]

theorem ff_drp_new_record_pullback (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (x : H p) :
    B p (ffDRPRegisterPacket p g b i2) (ffDRPProtectedRound p g f x) = B p (ffDRPPacket p g o b) x := by
    unfold ffDRPProtectedRound
    rw [← ff_drp_register_advance p g h f b i1,← ff_drp_register_advance p g h f b o,
        ff_drp_record_advance_isometry,ff_drp_record_advance_isometry]
    exact reg_writer_kernel_pair p g h b x

theorem ff_drp_old_record_pullback (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (j : TreeN) (x : H p) :
    B p (ffDRPRegisterPacket p g b (s (s (s (s j))))) (ffDRPProtectedRound p g f x) =
        B p (ffDRPRegisterPacket p g b (s (s j))) x := by
    unfold ffDRPProtectedRound
    rw [← ff_drp_register_advance p g h f b (s (s (s j))),← ff_drp_register_advance p g h f b (s (s j)),
        ff_drp_record_advance_isometry,ff_drp_record_advance_isometry]
    exact reg_writer_older_kernel_pair p g h b j x

private theorem reg_sector_pair_source (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (c : Child (r248Arity i4)) (hc : TreeN.PathLE i2 c.idx) (r : H p)
    (hr : P p (ffBufferRead g.node i4 c) r = r) :
    (∀ j, B p r (X p g j) = 𝟘 ∧ B p r (Y p g j) = 𝟘) ∧ B p r (ffRecordTransverse p g f) = 𝟘 := by
    obtain ⟨ho,hi⟩ := reg_arm_source_dark p g h c hc r hr
    have hh (j : TreeN) : B p r (X p g j) = 𝟘 ∧ B p r (Y p g j) = 𝟘 := by
        constructor
        · rw [← (show P p (ffPhaseOutput g) (X p g j) = X p g j from ff_buffer_read_same p g.node g.arity g.out j),
              ← omegaHaarCompletion_reminimize_selfAdjoint,
              ho,omegaHaarCompletion_pair_zero_left]
        · rw [← (show P p (ffBufferRead g.node g.arity g.inlet) (Y p g j) = Y p g j from ff_buffer_read_same p g.node g.arity g.inlet j),
              ← omegaHaarCompletion_reminimize_selfAdjoint,
              hi,omegaHaarCompletion_pair_zero_left]
    refine ⟨hh,?_⟩
    unfold ffRecordTransverse omegaHaarAngleTransverse
    rw [omegaHaarCompletion_pair_difference_right,← omegaHaarCompletion_reminimize_selfAdjoint,
        reg_arm_foreign_dark p g h f c hc r hr,omegaHaarCompletion_pair_zero_left,
        omegaHaarCompletion_pair_scale_right,(hh o).1,mul_zero,neg_zero,add_zero]

private def regSourcePlane (p : N) (g : FFLateralSite) (_f : TreeN) (x : H p) : Prop :=
    ∀ (c : Child (r248Arity i4)), TreeN.PathLE i2 c.idx →
        ∀ r : H p, P p (ffBufferRead g.node i4 c) r = r → B p r x = 𝟘

private theorem reg_source_zero (p : N) (g : FFLateralSite) (f : TreeN) : regSourcePlane p g f (Z p) :=
    fun _ _ _ _ => omegaHaarCompletion_pair_zero_right p _

private theorem reg_source_add (p : N) (g : FFLateralSite) (f : TreeN) {x y : H p}
    (hx : regSourcePlane p g f x) (hy : regSourcePlane p g f y) : regSourcePlane p g f (A p x y) := by
    intro c hc r hr
    rw [omegaHaarCompletion_pair_add_right,hx c hc r hr,hy c hc r hr,add_zero]

private theorem reg_source_scale (p : N) (g : FFLateralSite) (f : TreeN) (a : R) {x : H p}
    (hx : regSourcePlane p g f x) : regSourcePlane p g f (S p a x) := by
    intro c hc r hr
    rw [omegaHaarCompletion_pair_scale_right,hx c hc r hr,mul_zero]

private theorem reg_state_source_plane (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (a t : R) (xs bs : List R) : regSourcePlane p g f (ffDRPState p g f a t xs bs) := by
    have ht (j : TreeN) (xs : List R) : regSourcePlane p g f (ffDRPTrain p g j xs) := by
        induction xs generalizing j with
        | nil => exact reg_source_zero p g f
        | cons a xs ih =>
            exact reg_source_add p g f (reg_source_scale p g f a (fun c hc r hr =>
                ((reg_sector_pair_source p g h f c hc r hr).1 j).2)) (ih (s j))
    have hb (j : TreeN) (bs : List R) : regSourcePlane p g f (ffDRPBank p g j bs) := by
        induction bs generalizing j with
        | nil => exact reg_source_zero p g f
        | cons a bs ih =>
            exact reg_source_add p g f (reg_source_scale p g f a (fun c hc r hr =>
                ((reg_sector_pair_source p g h f c hc r hr).1 (s j)).1)) (ih (s j))
    exact reg_source_add p g f
        (reg_source_add p g f
            (reg_source_scale p g f a (fun c hc r hr => ((reg_sector_pair_source p g h f c hc r hr).1 o).1))
            (reg_source_scale p g f t (fun c hc r hr => (reg_sector_pair_source p g h f c hc r hr).2)))
        (reg_source_add p g f (ht o xs) (hb o bs))

private theorem reg_paired_fixes_source_plane (p : N) (g : FFLateralSite) (f : TreeN) (x : H p)
    (hx : regSourcePlane p g f x) : ffPairedLateralStep p (ffDRPRegisterSite g) x = x := by
    have hh (b : Bool) : ffLateralLimit p (ffDRPRegisterLane g b) false x = x := by
        apply ff_lateral_limit_off_bank
        intro j
        constructor
        · change B p (ffDRPRegisterMode p g b j) x = 𝟘
          cases b
          · exact hx reg2 (reg_index_ge g false) _ (reg_mode_fixed p g false j)
          · exact hx reg4 (reg_index_ge g true) _ (reg_mode_fixed p g true j)
        · exact hx (reg_in_child b) (reg_in_ge b) _ (reg_in_mode_fixed p g b j)
    unfold ffPairedLateralStep
    exact (congrArg (ffLateralLimit p (ffDRPRegisterSite g).second false) (hh false)).trans (hh true)

theorem ff_drp_register_advance_autonomous_port (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a t u : R) (xs bs : List R) :
    ffDRPRecordAdvance p g f (ffDRPState p g f a t (u :: xs) bs) =
        ffDRPState p g f u (ffDRPNext g f a t) xs (ffDRPEmit g f a t :: bs) := by
    unfold ffDRPRecordAdvance
    rw [ff_drp_autonomous_round p g f hf]
    exact reg_paired_fixes_source_plane p g f _ (reg_state_source_plane p g h f _ _ _ _)

private theorem reg_packet_pair_core_zero (p : N) (g : FFLateralSite) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (b : Bool) (a t : R) (xs : List R) :
    B p (ffDRPPacket p g o b) (ffDRPState p g f a t xs []) = 𝟘 := by
    have hmouth : B p (ffDRPPacket p g o b) (X p g o) = 𝟘 := by
        unfold ffDRPPacket
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            show B p (X p g i1) (X p g o) = 𝟘 from
                (ff_buffer_arm_gram p g.node g.arity g.out).2 _ _ (by decide),
            show B p (X p g i2) (X p g o) = 𝟘 from
                (ff_buffer_arm_gram p g.node g.arity g.out).2 _ _ (by decide),mul_zero,add_zero]
    have htrans : B p (ffDRPPacket p g o b) (ffRecordTransverse p g f) = 𝟘 := by
        rw [← reg_source_fixed p g b o,omegaHaarCompletion_reminimize_selfAdjoint,
            ff_record_foreign_transverse_dark p g f hf,omegaHaarCompletion_pair_zero_right]
    have htrain (j : TreeN) (ys : List R) : B p (ffDRPPacket p g o b) (ffDRPTrain p g j ys) = 𝟘 := by
        induction ys generalizing j with
        | nil => exact omegaHaarCompletion_pair_zero_right p _
        | cons u ys ih =>
            have hp : B p (ffDRPPacket p g o b) (Y p g j) = 𝟘 := by
                unfold ffDRPPacket
                rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
                    show B p (X p g i1) (Y p g j) = 𝟘 from ff_buffer_arms_orthogonal p g.node g.arity g.out g.inlet
                        (fun he => g.separate (congrArg Child.idx he)) i1 j,
                    show B p (X p g i2) (Y p g j) = 𝟘 from ff_buffer_arms_orthogonal p g.node g.arity g.out g.inlet
                        (fun he => g.separate (congrArg Child.idx he)) i2 j,mul_zero,add_zero]
            rw [ffDRPTrain,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
                hp,ih,mul_zero,add_zero]
    unfold ffDRPState
    simp only [ffDRPBank,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        hmouth,htrans,htrain,omegaHaarCompletion_pair_zero_right,mul_zero,add_zero]

private theorem reg_writer_core_fixed (p : N) (g : FFLateralSite) (h : g.arity = o) (f : TreeN)
    (hf : TreeN.PathLE g.arity f) (a t : R) (xs : List R) :
    ffDRPWriteRegisters p g (ffDRPState p g f a t xs []) = ffDRPState p g f a t xs [] := by
    have hh (b : Bool) : ffDRPNormTwoSwap p (ffDRPPacket p g o b) (ffDRPRegisterPacket p g b o)
            (ffDRPState p g f a t xs []) = ffDRPState p g f a t xs [] := by
        apply reg_swap_dark
        · exact reg_packet_pair_core_zero p g f hf b a t xs
        · have hz := reg_state_source_plane p g h f a t xs []
          cases b
          · exact hz reg2 (reg_index_ge g false) _ (reg_packet_fixed p g false o)
          · exact hz reg4 (reg_index_ge g true) _ (reg_packet_fixed p g true o)
    unfold ffDRPWriteRegisters
    rw [hh,hh]

theorem ff_drp_writer_captures_driven_bank (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a t c d : R) (xs : List R) :
    ffDRPWriteRegisters p g (ffDRPState p g f a t xs [c+d,c + -d]) =
        A p (ffDRPState p g f a t xs []) (ffDRPStored p g c d o) := by
    have he : ffDRPState p g f a t xs [c+d,c + -d] =
        A p (ffDRPState p g f a t xs []) (ffDRPBank p g o [c+d,c + -d]) := by
        unfold ffDRPState
        simp only [show ffDRPBank p g o [] = Z p from rfl,omegaHaarCompletion_add_zero,
            omegaHaarCompletion_add_assoc]
    rw [he,reg_writer_add,reg_writer_core_fixed p g h f hf,ff_drp_exact_register_write p g h]
    rfl

theorem ff_drp_protected_driven_block (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (hf : TreeN.PathLE g.arity f) (a t u v c d : R) (xs : List R) :
    let t₁ := ffDRPNext g f a t
    let t₂ := ffDRPNext g f u t₁
    let e₀ := ffDRPEmit g f a t
    let e₁ := ffDRPEmit g f u t₁
    ffDRPProtectedRound p g f (ffDRPState p g f a t (u :: v :: xs) [c+d,c + -d]) =
        A p (ffDRPState p g f v t₂ xs [e₁,e₀]) (ffDRPStored p g c d i2) := by
    dsimp only
    unfold ffDRPProtectedRound
    rw [ff_drp_writer_captures_driven_bank p g h f hf,reg_advance_add,reg_advance_add,
        ff_drp_register_advance_autonomous_port p g h f hf,
        ff_drp_register_advance_autonomous_port p g h f hf,reg_stored_advance p g h,reg_stored_advance p g h]

def ffDRPRecordCoordinates (p : N) (g : FFLateralSite) (x : H p) (b : Bool) (n : TreeN) : R :=
    ofQ (eps (K := QStar) TreeN.one) *
        B p (ffDRPRegisterPacket p g b (s (s (reg_nat_age n)))) x

def ffDRPSourceCoordinate (p : N) (g : FFLateralSite) (x : H p) (b : Bool) : R :=
    ofQ (eps (K := QStar) TreeN.one) * B p (ffDRPPacket p g o b) x

def ffDRPRecordPush (boundary : Bool → R) (z : Bool → TreeN → R) : Bool → TreeN → R :=
    fun b n => match n with
    | [] => boundary b
    | _ :: n => z b n

theorem ff_drp_exact_regional_update (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (x : H p) :
    ffDRPRecordCoordinates p g (ffDRPProtectedRound p g f x) =
        ffDRPRecordPush (ffDRPSourceCoordinate p g x) (ffDRPRecordCoordinates p g x) := by
    funext b n
    cases n with
    | nil =>
        change ofQ (eps (K := QStar) TreeN.one) *
            B p (ffDRPRegisterPacket p g b i2) (ffDRPProtectedRound p g f x) = _
        rw [ff_drp_new_record_pullback p g h]
        rfl
    | cons drpUnit n =>
        cases drpUnit
        change ofQ (eps (K := QStar) TreeN.one) *
            B p (ffDRPRegisterPacket p g b (s (s (s (s (reg_nat_age n)))))) (ffDRPProtectedRound p g f x) = _
        rw [ff_drp_old_record_pullback p g h]
        rfl

theorem ff_drp_record_coords_regional (p : N) (g : FFLateralSite) (x : H p) (b : Bool) (n : TreeN) :
    ffDRPRecordCoordinates p g (P p (ffDRPRegisterCut g b) x) b n = ffDRPRecordCoordinates p g x b n := by
    unfold ffDRPRecordCoordinates
    rw [← omegaHaarCompletion_reminimize_selfAdjoint,reg_packet_fixed]

private theorem reg_source_amplitudes_pair (p : N) (g : FFLateralSite) (a d : R) :
    ffDRPSourceCoordinate p g (ffDRPPacketPair p g o a d) false = a ∧
    ffDRPSourceCoordinate p g (ffDRPPacketPair p g o a d) true = d := by
    unfold ffDRPSourceCoordinate ffDRPPacketPair
    simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        ff_drp_packet_gram,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
        mul_zero,add_zero,zero_add]
    constructor
    · rw [mul_comm a,← mul_assoc,reg_half_two,one_mul]
    · rw [mul_comm d,← mul_assoc,reg_half_two,one_mul]

private theorem reg_packet_binary_source_dark_on_register (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b d : Bool) (j : TreeN) :
    P p (ffDRPRegisterCut g b) (ffDRPPacket p g j d) = Z p := by
    rw [← reg_source_fixed p g d j]
    apply omegaHaarCompletion_reminimize_disjoint_zero
    apply r188SeparatedCones_disjoint
    cases b
    · exact omega_distinct_child_cones o g.node _ _ (Ne.symm (reg_ne_out g h reg2 (reg_index_ge g false)))
    · exact omega_distinct_child_cones o g.node _ _ (Ne.symm (reg_ne_out g h reg4 (reg_index_ge g true)))

theorem ff_drp_dark_full_register_arbitrary_boundary (p : N) (g : FFLateralSite)
    (h : g.arity = o) (a d : R) :
    ∃ x : H p, (∀ b, P p (ffDRPRegisterCut g b) x = Z p) ∧
        ffDRPSourceCoordinate p g x false = a ∧ ffDRPSourceCoordinate p g x true = d := by
    refine ⟨ffDRPPacketPair p g o a d,?_,reg_source_amplitudes_pair p g a d⟩
    intro b
    unfold ffDRPPacketPair
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        reg_packet_binary_source_dark_on_register p g h,reg_packet_binary_source_dark_on_register p g h,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_drp_original_step_fixes_register_mode
#print axioms LocalStar.Rootless.ff_drp_original_step_fixes_register_sector
#print axioms LocalStar.Rootless.ff_drp_exact_register_write
#print axioms LocalStar.Rootless.ff_drp_register_advance
#print axioms LocalStar.Rootless.ff_drp_fixed_register_reads
#print axioms LocalStar.Rootless.ff_drp_write_leaves_older_packets
#print axioms LocalStar.Rootless.ff_drp_protected_first_write
#print axioms LocalStar.Rootless.ff_drp_protected_retains
#print axioms LocalStar.Rootless.ff_drp_protected_round_add
#print axioms LocalStar.Rootless.ff_drp_protected_write_with_old_record
#print axioms LocalStar.Rootless.ff_drp_protected_fixed_energy
#print axioms LocalStar.Rootless.ff_drp_register_advance_preserves_cut
#print axioms LocalStar.Rootless.ff_drp_protected_iterate
#print axioms LocalStar.Rootless.ff_drp_forever_fixed_energy
#print axioms LocalStar.Rootless.ff_drp_original_step_fixes_register_arm
#print axioms LocalStar.Rootless.ff_drp_register_precursor_dark
#print axioms LocalStar.Rootless.ff_drp_register_precursor_writes
#print axioms LocalStar.Rootless.ff_drp_register_contrast_cut
#print axioms LocalStar.Rootless.ff_drp_register_contrast_retains
#print axioms LocalStar.Rootless.ff_drp_register_precursor_iterate
#print axioms LocalStar.Rootless.ff_drp_register_contrast_norm
#print axioms LocalStar.Rootless.ff_drp_register_precursor_energy_history
#print axioms LocalStar.Rootless.ff_drp_register_lag_separates
#print axioms LocalStar.Rootless.ff_drp_register_genuine_iterate
#print axioms LocalStar.Rootless.ff_drp_register_same_energy_different_lag
#print axioms LocalStar.Rootless.ff_drp_register_genuine_dark
#print axioms LocalStar.Rootless.ff_drp_register_all_energy_histories_match
#print axioms LocalStar.Rootless.ff_drp_record_advance_isometry
#print axioms LocalStar.Rootless.ff_drp_norm_two_swap_selfadjoint
#print axioms LocalStar.Rootless.ff_drp_writer_isometry
#print axioms LocalStar.Rootless.ff_drp_protected_round_isometry
#print axioms LocalStar.Rootless.ff_drp_protected_rounds_energy
#print axioms LocalStar.Rootless.ff_drp_protected_rounds_succ
#print axioms LocalStar.Rootless.ff_drp_new_record_pullback
#print axioms LocalStar.Rootless.ff_drp_old_record_pullback
#print axioms LocalStar.Rootless.ff_drp_register_advance_autonomous_port
#print axioms LocalStar.Rootless.ff_drp_writer_captures_driven_bank
#print axioms LocalStar.Rootless.ff_drp_protected_driven_block
#print axioms LocalStar.Rootless.ffDRPRecordCoordinates
#print axioms LocalStar.Rootless.ffDRPSourceCoordinate
#print axioms LocalStar.Rootless.ffDRPRecordPush
#print axioms LocalStar.Rootless.ff_drp_exact_regional_update
#print axioms LocalStar.Rootless.ff_drp_record_coords_regional
#print axioms LocalStar.Rootless.ff_drp_dark_full_register_arbitrary_boundary
