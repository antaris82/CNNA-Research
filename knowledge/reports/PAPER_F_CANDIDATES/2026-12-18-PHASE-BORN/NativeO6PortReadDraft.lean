import TransportVacuumDraft
import Phase3_0212.CL104Outlet
import Phase3_0212.PhaseInstrument

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "X" => ffLateralOut
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => ffO6WeightedWindow
local notation "half" => TreeR.ofQ omegaHalfQ

theorem ff_o6_port_bank_dark (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (w : TreeN → F) (v : Bool) (m : TreeN) :
    W p g w v m (cl104U p g k) = Z p := by
    induction m with
    | nil => rfl
    | cons h j ih =>
        cases h
        rw [ffO6WeightedWindow, ih, omegaHaarCompletion_zero_add]
        have hz (t : TreeN) (y : V p) :
            S p (w j * B p (X p g t) (cl104U p g k)) y = Z p := by
            rw [cl104_gVU p g k hko, mul_zero, omegaHaarCompletion_scale_zero]
        cases v
        · exact hz j _
        · exact hz (s j) _

theorem ff_o6_port_coupled_read (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx) (b : TreeN)
    (w : TreeN → F) (m : TreeN) :
    let v := X p g o
    let x := ewBridgeOutletStep p g k b v
    let y := ffLateralLimit p g false v
    let K := ffO6SymmetricEnergy p g w m
    B p x (K x) = cl104A b * cl104A b * B p y (K y) := by
    dsimp only
    rw [cl104_step_v0 p g k hko hki, (ff_lateral_limit_arrows p g o).2.1,
        ff_o6_symmetric_energy_expectation, ff_o6_symmetric_energy_expectation]
    simp only [ff_o6_weighted_window_add, ff_o6_weighted_window_scale,
        ff_o6_port_bank_dark p g k hko, omegaHaarCompletion_scale_zeroVector,
        omegaHaarCompletion_zero_add, omegaHaarCompletion_energy_scale, left_distrib]

theorem ff_o6_port_two_edge (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
    (hko : k.idx ≠ g.out.idx) (hki : k.idx ≠ g.inlet.idx) (b : TreeN) (r : F) (hr : 𝟘 ≤ r) :
    let m := s (s o)
    let v := X p g o
    let x := ewBridgeOutletStep p g k b v
    let K := ffO6SymmetricEnergy p g (ffO6TaperWeight r m) m
    B p v (K v) = r ∧ B p x (K x) = cl104A b * cl104A b * (r + r) ∧ E p x = 𝟙 := by
    dsimp only
    have hh := ff_o6_vac_two_edge_transport_cost p g r hr
    refine ⟨hh.2, ?_, ?_⟩
    · rw [ff_o6_port_coupled_read p g k hko hki, hh.1]
    · rw [← omegaHaarCompletion_pair_self, cl104_step_pair p g k hko, ff_o6_lateral_unit]

theorem ff_o6_port_p59_both (p : N) (g : FFLateralSite) :
    let v := p59Branches p g (X p g o)
    v.1 = Z p ∧ E p v.2.1 = half ∧ E p v.2.2 = half := by
    dsimp only
    have hfixed : omegaHaarCompletion_reminimize p (ffPhaseOutput g) (X p g o) = X p g o :=
        ff_buffer_read_same p g.node g.arity g.out o
    have he : E p (X p g o) = 𝟙 := by
        rw [← omegaHaarCompletion_pair_self, ff_o6_lateral_unit]
    have hlag : ffPersistentPhaseLag p g (X p g o) = 𝟘 := by
        rw [ffPersistentPhaseLag, hfixed]
        exact (ff_o6_vac_forward_orthogonal p g).1
    have hp : ffPersistentPhaseEffect p g false (X p g o) = half := by
        have hh : omegaHalfQ = eps (K := QStar) TreeN.one :=
            of_decide_eq_true (inst := decEqK _ _) rfl
        rw [ff_phase_effect_formula, hlag, hfixed, he, add_zero, mul_one, hh]
    have htwo : half + half = 𝟙 := by
        rw [← omegaRealTwo_mul_eq_add, mul_comm]
        have h : half * (𝟙+𝟙) = 𝟙 := by
            rw [← omegaRealTwo_mul_eq_add, omegaRealHalf_two_mul]
        exact h
    have hm := ff_phase_effect_complete p g (X p g o)
    rw [hfixed, he, hp, ← htwo] at hm
    obtain ⟨_, hu, hv⟩ := p59_branches_effects p g (X p g o)
    exact ⟨(p59_flag_zero_iff_captured p g _).2 hfixed, hu.trans hp, hv.trans (CRing.add_right_cancel hm)⟩

end LocalStar.Rootless
