import Phase3_0267.Transfer

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.RegisterTransfer
open Energy

set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "i1" => s o
local notation "i2" => s i1
local notation "i3" => s i2
local notation "i4" => s i3
local notation "i5" => s i4
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "V" => ffDRPRegisterMode
local notation "Y" => ffDRPRegisterInMode
local notation "KP" => ffDRPRegisterPacket
local notation "C" => ffDRPRegisterCut
local notation "F" => ffDRPRecordAdvance
local notation "U" => ffDRPProtectedRound
local notation "W" => ffDRPWriteRegisters
local notation "T" => ffDRPNormTwoSwap
local notation "Q" => ffDRPPacket
local notation "half" => ofQ (eps (K := QStar) TreeN.one)

theorem source_fixed (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    P p (ffPhaseOutput g) (Q p g j b) = Q p g j b := by
    unfold ffDRPPacket
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        show P p (ffPhaseOutput g) (ffLateralOut p g (s j)) = ffLateralOut p g (s j) from
            ff_buffer_read_same p g.node g.arity g.out (s j),
        show P p (ffPhaseOutput g) (ffLateralOut p g (s (s j))) = ffLateralOut p g (s (s j)) from
            ff_buffer_read_same p g.node g.arity g.out (s (s j))]

theorem source_arm_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (q : Child (r248Arity i4)) (hq : TreeN.PathLE i2 q.idx) (b : Bool) (j : TreeN) :
    P p (ffBufferRead g.node i4 q) (Q p g j b) = Z p := by
    have hg : TreeN.PathLT g.out.idx i2 := by
        have hh := g.out.lt
        change TreeN.PathLT g.out.idx (s (s g.arity)) at hh
        exact (congrArg (fun k => TreeN.PathLT _ (s (s k))) h) ▸ hh
    have hne : q.idx ≠ g.out.idx := by
        intro he
        have hh := TreeN.lt_of_lt_of_le hg hq
        exact TreeN.lt_irrefl _ (he ▸ hh)
    rw [← source_fixed p g b j]
    apply omegaHaarCompletion_reminimize_disjoint_zero
    apply r188SeparatedCones_disjoint
    exact omega_distinct_child_cones o g.node _ _ hne

theorem mode_fixed (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    P p (C g b) (V p g b j) = V p g b j :=
    ff_buffer_read_same p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity (ffDRPRegisterLane g b).out j

theorem mode_cross (p : N) (g : FFLateralSite) (b d : Bool) (h : b ≠ d) (j : TreeN) :
    P p (C g b) (V p g d j) = Z p := by
    let r := ffDRPRegisterSite g
    cases b <;> cases d
    · exact (h rfl).elim
    · exact ff_buffer_read_cross p g.node i4 r.first.out r.secondOut r.outOut j
    · exact ff_buffer_read_cross p g.node i4 r.secondOut r.first.out (Ne.symm r.outOut) j
    · exact (h rfl).elim

theorem packet_fixed (p : N) (g : FFLateralSite) (b : Bool) (j : TreeN) :
    P p (C g b) (KP p g b j) = KP p g b j := by
    unfold ffDRPRegisterPacket
    rw [omegaHaarCompletion_reminimize_add,mode_fixed,mode_fixed]

theorem packet_cross (p : N) (g : FFLateralSite) (b d : Bool) (h : b ≠ d) (j : TreeN) :
    P p (C g b) (KP p g d j) = Z p := by
    unfold ffDRPRegisterPacket
    rw [omegaHaarCompletion_reminimize_add,mode_cross p g b d h,mode_cross p g b d h,
        omegaHaarCompletion_zero_add]

theorem source_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b d : Bool) (j : TreeN) :
    P p (C g b) (Q p g j d) = Z p := by
    let r := ffDRPRegisterSite g
    cases b
    · exact source_arm_dark p g h r.first.out (by change TreeN.PathLE i2 i2; decide) d j
    · exact source_arm_dark p g h r.secondOut (by change TreeN.PathLE i2 i4; decide) d j

theorem packet_source_orth (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b d : Bool) (j k : TreeN) :
    B p (KP p g b j) (Q p g k d) = 𝟘 := by
    rw [← packet_fixed p g b j,omegaHaarCompletion_reminimize_selfAdjoint,source_dark p g h,
        omegaHaarCompletion_pair_zero_right]

theorem inlet_cross (p : N) (g : FFLateralSite) (b d : Bool) (j : TreeN) :
    P p (C g b) (Y p g d j) = Z p := by
    let r := ffDRPRegisterSite g
    cases b <;> cases d
    · exact ff_buffer_read_cross p g.node i4 r.first.out r.first.inlet r.first.separate j
    · exact ff_buffer_read_cross p g.node i4 r.first.out r.secondIn r.outIn j
    · exact ff_buffer_read_cross p g.node i4 r.secondOut r.first.inlet (Ne.symm r.inOut) j
    · exact ff_buffer_read_cross p g.node i4 r.secondOut r.secondIn r.secondSeparate j

theorem inlet_source_orth (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b d : Bool) (j k : TreeN) :
    B p (Y p g b j) (Q p g k d) = 𝟘 := by
    let r := ffDRPRegisterSite g
    cases b
    · have hp : P p (ffBufferRead g.node i4 r.first.inlet) (ffLateralIn p r.first j) = ffLateralIn p r.first j :=
        ff_buffer_read_same p g.node i4 r.first.inlet j
      change B p (ffLateralIn p r.first j) (Q p g k d) = _
      rw [← hp,omegaHaarCompletion_reminimize_selfAdjoint,
        source_arm_dark p g h r.first.inlet (by change TreeN.PathLE i2 i3; decide),
        omegaHaarCompletion_pair_zero_right]
    · have hp : P p (ffBufferRead g.node i4 r.secondIn) (ffLateralIn p r.second j) = ffLateralIn p r.second j :=
        ff_buffer_read_same p g.node i4 r.secondIn j
      change B p (ffLateralIn p r.second j) (Q p g k d) = _
      rw [← hp,omegaHaarCompletion_reminimize_selfAdjoint,
        source_arm_dark p g h r.secondIn (by change TreeN.PathLE i2 i5; decide),
        omegaHaarCompletion_pair_zero_right]

theorem inlet_packet_orth (p : N) (g : FFLateralSite) (b d : Bool) (j k : TreeN) :
    B p (Y p g b j) (KP p g d k) = 𝟘 := by
    rw [← packet_fixed p g d k,← omegaHaarCompletion_reminimize_selfAdjoint,
        inlet_cross,omegaHaarCompletion_pair_zero_left]

theorem swap_pair_fixed (p : N) (q u v x : H p) (hu : B p q u = 𝟘) (hv : B p q v = 𝟘) :
    B p q (T p u v x) = B p q x := by
    unfold ffDRPNormTwoSwap
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_difference_right,hu,hv,neg_zero,add_zero,mul_zero,neg_zero,add_zero]

theorem swap_cut_dark (p : N) (c : OmegaHaarAnchorIndex) (u v x : H p)
    (hu : P p c u = Z p) (hv : P p c v = Z p) :
    P p c (T p u v x) = P p c x := by
    unfold ffDRPNormTwoSwap
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_difference,hu,hv,p3gp_difference_zero_right,
        omegaHaarCompletion_scale_zeroVector,p3gp_difference_zero_right]

theorem swap_cut_write (p : N) (c : OmegaHaarAnchorIndex) (u v x : H p)
    (hu : P p c u = Z p) (hv : P p c v = v) (hx : P p c x = Z p) :
    P p c (T p u v x) = S p (half * B p u x) v := by
    have hq : B p v x = 𝟘 := by
        rw [← hv,omegaHaarCompletion_reminimize_selfAdjoint,hx,omegaHaarCompletion_pair_zero_right]
    unfold ffDRPNormTwoSwap
    rw [omegaHaarCompletion_pair_difference_left,hq,neg_zero,add_zero,
        omegaHaarCompletion_reminimize_difference,hx,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_difference,hu,hv]
    apply omegaHaarCompletion_pair_ext p
    intro w
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
        omegaHaarCompletion_pair_scale_right,zero_add,mul_neg,neg_neg]

theorem writer_inlet (p : N) (g : FFLateralSite) (h : g.arity = o)
    (x : H p) (b : Bool) (j : TreeN) :
    B p (Y p g b j) (W p g x) = B p (Y p g b j) x := by
    unfold ffDRPWriteRegisters
    rw [swap_pair_fixed p _ _ _ _ (inlet_source_orth p g h b true j o)
        (inlet_packet_orth p g b true j o),
        swap_pair_fixed p _ _ _ _ (inlet_source_orth p g h b false j o)
        (inlet_packet_orth p g b false j o)]

theorem writer_cut (p : N) (g : FFLateralSite) (h : g.arity = o)
    (x : H p) (b : Bool) (hx : P p (C g b) x = Z p) :
    P p (C g b) (W p g x) = S p (half * B p (Q p g o b) x) (KP p g b o) := by
    unfold ffDRPWriteRegisters
    cases b
    · rw [swap_cut_dark p _ _ _ _ (source_dark p g h false true o)
        (packet_cross p g false true (by decide) o)]
      exact swap_cut_write p _ _ _ _ (source_dark p g h false false o) (packet_fixed p g false o) hx
    · have hd : P p (C g true) (T p (Q p g o false) (KP p g false o) x) = Z p := by
        rw [swap_cut_dark p _ _ _ _ (source_dark p g h true false o)
          (packet_cross p g true false (by decide) o),hx]
      rw [swap_cut_write p _ _ _ _ (source_dark p g h true true o) (packet_fixed p g true o) hd]
      have hp : B p (Q p g o true) (Q p g o false) = 𝟘 := by
          rw [ff_drp_packet_gram,ite_eq_right (by decide : true ≠ false)]
      have hk : B p (Q p g o true) (KP p g false o) = 𝟘 := by
          rw [omegaHaarCompletion_pair_comm,packet_source_orth p g h]
      rw [swap_pair_fixed p _ _ _ _ hp hk]

theorem protected_cut_dark (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f : TreeN) (b : Bool) (x : H p) (hx : P p (C g b) x = Z p) :
    P p (C g b) (U p g f x) =
        A p (A p (S p (half * B p (Q p g o b) x) (KP p g b i2))
             (S p (B p (Y p g b o) x) (V p g b i1)))
             (S p (B p (Y p g b i1) x) (V p g b o)) := by
    unfold ffDRPProtectedRound
    rw [advance_twice_cut p g h,writer_cut p g h _ _ hx,advance_scale,advance_scale,
      ff_drp_register_advance p g h,ff_drp_register_advance p g h,writer_inlet p g h,writer_inlet p g h]

end LocalStar.Rootless.RegisterTransfer
