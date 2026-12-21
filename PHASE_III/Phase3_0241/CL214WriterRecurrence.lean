import Phase3_0241.CL214EventOrder

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.EventOrder
open Energy

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "C" => ffDRPRegisterCut
local notation "W" => ffDRPWriteRegisters

variable (p : N) (g : FFLateralSite)

theorem writer_selfadjoint (h : g.arity = o) (x y : H p) :
    B p (W p g x) y = B p x (W p g y) := by
    unfold ffDRPWriteRegisters
    rw [ff_drp_norm_two_swap_selfadjoint, ff_drp_norm_two_swap_selfadjoint]
    exact congrArg (B p x) (writer_commutes p g h y).symm

theorem writer_twice (h : g.arity = o) (x : H p) : W p g (W p g x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← writer_selfadjoint p g h, ff_drp_writer_isometry p g h]

theorem writer_no_birth (h : g.arity = o) (record : H p → Prop)
    (protectedWrite : ∀ x, record x → record (W p g x)) (x : H p) :
    record (W p g x) ↔ record x := by
    refine ⟨fun hx => ?_, protectedWrite x⟩
    have hh := protectedWrite _ hx
    rwa [writer_twice p g h] at hh

theorem writer_clock_flat (h : g.arity = o) (clock : H p → TreeN)
    (forward : ∀ x, TreeN.PathLE (clock x) (clock (W p g x))) (x : H p) :
    clock x = clock (W p g x) := by
    have h' := forward (W p g x)
    rw [writer_twice p g h] at h'
    exact TreeN.le_antisymm (forward x) h'

theorem twice_is_dark (h : g.arity = o) (a d : TreeR QStar) (b : Bool) :
    P p (C g b) (W p g (W p g (ffDRPBank p g o [a+d,a + -d]))) = Z p := by
    rw [writer_twice p g h, bank_dark p g h]

theorem hidden_first_read (h : g.arity = o) (x : H p) :
    let a := write p g false x
    let b := write p g true x
    W p g (W p g (write p g true a)) = W p g x ∧
    W p g (W p g (write p g false b)) = W p g x ∧
    P p (C g true) a = P p (C g true) x ∧
    P p (C g false) b = P p (C g false) x := by
    dsimp only
    rw [writer_twice p g h, writer_twice p g h, ← writer_commutes p g h]
    exact ⟨rfl,rfl,other_write_invisible p g h true false (by decide) x,
        other_write_invisible p g h false true (by decide) x⟩

end LocalStar.Rootless.EventOrder
