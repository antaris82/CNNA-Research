import Phase3_0184.GenesisDRPProtectedBridge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.EventOrder
open Energy

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "R" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode o
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy

variable (p : N) (g : FFLateralSite)

local notation "U" => ffDRPPacket p g o
local notation "V" => fun b => ffDRPRegisterPacket p g b o
local notation "C" => ffDRPRegisterCut g

def write (b : Bool) (x : H p) := ffDRPNormTwoSwap p (U b) ((V) b) x

theorem packet_dark (h : g.arity = o) (b d : Bool) : P p (C b) (U d) = Z p := by
    have hu : P p (ffPhaseOutput g) (U d) = U d := by
        unfold ffDRPPacket
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale]
        have hm (j : TreeN) : P p (ffPhaseOutput g) (ffLateralOut p g j) = ffLateralOut p g j :=
            ff_buffer_read_same p g.node g.arity g.out j
        rw [hm,hm]
    have ho := g.out.lt
    change TreeN.PathLT g.out.idx (s (s g.arity)) at ho
    have ht : TreeN.PathLT g.out.idx (s (s o)) :=
        (congrArg (fun k => TreeN.PathLT _ (s (s k))) h) ▸ ho
    have hb : TreeN.PathLE (s (s o)) (ffDRPRegisterLane g b).out.idx := by
        cases b
        · exact TreeN.le_refl _
        · change TreeN.PathLE (s (s o)) (s (s (s (s o))))
          decide
    have hn : (ffDRPRegisterLane g b).out.idx ≠ g.out.idx :=
        fun e => TreeN.lt_irrefl _ (e ▸ TreeN.lt_of_lt_of_le ht hb)
    rw [← hu]
    apply omegaHaarCompletion_reminimize_disjoint_zero
    apply r188SeparatedCones_disjoint
    cases b <;> exact omega_distinct_child_cones o g.node _ _ hn

theorem fixed_packet (b : Bool) : P p (C b) ((V) b) = (V) b := by
    have hm (j : TreeN) :
        P p (C b) (ffDRPRegisterMode p g b j) = ffDRPRegisterMode p g b j :=
        ff_buffer_read_same p (ffDRPRegisterLane g b).node (ffDRPRegisterLane g b).arity
            (ffDRPRegisterLane g b).out j
    dsimp only
    rw [ffDRPRegisterPacket,omegaHaarCompletion_reminimize_add,hm,hm]

theorem other_packet (b d : Bool) (hd : b ≠ d) : P p (C b) ((V) d) = Z p := by
    have hm (j : TreeN) : P p (C b) (ffDRPRegisterMode p g d j) = Z p := by
        cases b <;> cases d
        · exact (hd rfl).elim
        · exact ff_buffer_read_cross p g.node _ (ffDRPRegisterLane g false).out
              (ffDRPRegisterLane g true).out (ffDRPRegisterSite g).outOut j
        · exact ff_buffer_read_cross p g.node _ (ffDRPRegisterLane g true).out
              (ffDRPRegisterLane g false).out (Ne.symm (ffDRPRegisterSite g).outOut) j
        · exact (hd rfl).elim
    dsimp only
    rw [ffDRPRegisterPacket,omegaHaarCompletion_reminimize_add,hm,hm,omegaHaarCompletion_add_zero]

theorem writer_orthogonal (h : g.arity = o) (b d : Bool) (hd : b ≠ d) :
    B p (D p (U b) ((V) b)) (D p (U d) ((V) d)) = 𝟘 := by
    have huv (i j : Bool) : B p (U i) ((V) j) = 𝟘 := by
        rw [← fixed_packet p g j,← omegaHaarCompletion_reminimize_selfAdjoint,packet_dark p g h,
            omegaHaarCompletion_pair_zero_left]
    have hvv : B p ((V) b) ((V) d) = 𝟘 := by
        rw [← fixed_packet p g b,omegaHaarCompletion_reminimize_selfAdjoint,other_packet p g b d hd,
            omegaHaarCompletion_pair_zero_right]
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,ff_drp_packet_gram,ite_eq_right hd,huv,
        omegaHaarCompletion_pair_comm p ((V) b) (U d),huv,hvv,neg_zero,zero_add,neg_zero,zero_add]

theorem writer_commutes (h : g.arity = o) (x : H p) :
    write p g true (write p g false x) = write p g false (write p g true x) := by
    unfold write ffDRPNormTwoSwap
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        writer_orthogonal p g h true false (by decide),mul_zero,neg_zero,add_zero,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        writer_orthogonal p g h false true (by decide),mul_zero,neg_zero,add_zero]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right]
    rw [add_assoc,add_assoc,add_comm (-_)]

theorem other_write_invisible (h : g.arity = o) (b d : Bool) (hd : b ≠ d) (x : H p) :
    P p (C b) (write p g d x) = P p (C b) x := by
    unfold write ffDRPNormTwoSwap
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_difference,packet_dark p g h,other_packet p g b d hd,
        (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,omegaHaarCompletion_scale_zeroVector,
        p3gp_difference_zero_right]

local notation "bank" => ffDRPBank p g o

theorem bank_dark (h : g.arity = o) (a d : R) (b : Bool) :
    P p (C b) (bank [a+d,a + -d]) = Z p := by
    rw [← ff_drp_pair_is_actual_bank,ffDRPPacketPair,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
        packet_dark p g h,packet_dark p g h,omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem intermediate_energies (h : g.arity = o) (a d : R) :
    let x := bank [a+d,a + -d]
    E p (P p (C false) (write p g false x)) = a*a*(𝟙+𝟙) ∧
    P p (C true) (write p g false x) = Z p ∧
    P p (C false) (write p g true x) = Z p ∧
    E p (P p (C true) (write p g true x)) = d*d*(𝟙+𝟙) := by
    dsimp only
    have hh : write p g true (write p g false (bank [a+d,a + -d])) = ffDRPStored p g a d o :=
        ff_drp_exact_register_write p g h a d
    constructor
    · rw [← other_write_invisible p g h false true (by decide),hh]
      exact (ff_drp_protected_fixed_energy p g a d o).1
    rw [other_write_invisible p g h true false (by decide),
        other_write_invisible p g h false true (by decide),bank_dark p g h,bank_dark p g h]
    refine ⟨rfl,rfl,?_⟩
    rw [← other_write_invisible p g h true false (by decide),← writer_commutes p g h,hh]
    exact (ff_drp_protected_fixed_energy p g a d o).2

theorem no_endpoint_first_label (h : g.arity = o) (x : H p) (select : H p → Bool) :
    ¬ (select (write p g true (write p g false x)) = false ∧
        select (write p g false (write p g true x)) = true) := by
    rintro ⟨hl,hr⟩
    rw [writer_commutes p g h,hr] at hl
    exact Bool.noConfusion hl

theorem balanced_first_then_both (h : g.arity = o) (f n : TreeN) :
    let x := bank [𝟙+𝟙,𝟘]
    let y := ffDRPProtectedRounds p g f x (s n)
    E p (P p (C false) (write p g false x)) = 𝟙+𝟙 ∧
    P p (C true) (write p g false x) = Z p ∧
    P p (C false) (write p g true x) = Z p ∧
    E p (P p (C true) (write p g true x)) = 𝟙+𝟙 ∧
    E p (P p (C false) y) = 𝟙+𝟙 ∧ E p (P p (C true) y) = 𝟙+𝟙 := by
    have hu := intermediate_energies p g h 𝟙 𝟙
    have hv := ff_drp_forever_fixed_energy p g h f 𝟙 𝟙 n
    dsimp only at hu hv
    rw [add_neg_cancel,mul_one,one_mul] at hu hv
    exact ⟨hu.1,hu.2.1,hu.2.2.1,hu.2.2.2,hv⟩

end LocalStar.Rootless.EventOrder
