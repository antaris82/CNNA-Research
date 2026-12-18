import Phase3_0212.C109Feeder
import Phase3_0212.CL104Outlet
import Phase3_0185.GenesisDRPMetastability

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperFQuadratic

open PolyId

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_residual
local notation "S" => omegaHaarCompletion_scale

theorem residual_eq_of_split (p : N) (a : OmegaHaarAnchorIndex) (x y : H p)
    (h : A p (P p a x) y = x) : R p a x = y := by
  apply omegaHaarCompletion_pair_ext p
  intro z
  have he := congrArg (B p z) ((omegaHaarCompletion_residual_decompose p a x).trans h.symm)
  rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right] at he
  exact add_left_cancel he

section Registers

variable (g : FFLateralSite) (hg : g.arity = o)
variable (b f n : TreeN) (c : Child (r248Arity b))

local notation "p" => ffFoilFeederAnchor g
local notation "L" => ffDRPRegisterCut g false
local notation "K" => ffDRPRegisterCut g true
local notation "state" => c109State g b f n c

include hg in
theorem feeder_pair (x y u v : F) :
    B p (state x y) (state u v) = x*u+y*v := by
  unfold c109State
  rw [ff_foil_record_rounds_pair _ g hg f (s n), ff_foil_feeder_isometry,
    ff_foil_adjacent_chart_pair]

include hg in
theorem register_split (x y : F) :
    A p (P p L (state x y)) (P p K (state x y)) = state x y := by
  rw [c109_feeder_stored g hg b f n c x y]
  obtain ⟨hl, hr⟩ := ff_drp_fixed_register_reads p g ((x+y)*c109Half)
    ((x+ -y)*c109Half) (s (s (ffDRPProtectedAge n)))
  rw [hl, hr, ffDRPStored]

include hg in
theorem register_residual (x y : F) :
    R p L (state x y) = P p K (state x y) :=
  residual_eq_of_split p L _ _ (register_split g hg b f n c x y)

include hg in
theorem register_pythagoras (x y : F) :
    B p (P p L (state x y)) (P p K (state x y)) = 𝟘 ∧
    E p (state x y) = E p (P p L (state x y)) + E p (P p K (state x y)) := by
  have hr := register_residual g hg b f n c x y
  rw [← hr]
  exact ⟨omegaHaarCompletion_reminimize_residual_pair_zero p L _ _,
    omegaHaarCompletion_reminimize_pythagoras p L _⟩

private theorem left_square_polarization (x y k : F) :
    ((x+y)*(x+y))*k = (x*x+y*y)*k+(x*y)*(k+k) := by
  let X := PE.var o
  let Y := PE.var (s o)
  let pk := PE.var (s (s o))
  have hc : polyCheck (((X+Y)*(X+Y))*pk) (((X*X+Y*Y)*pk)+(X*Y)*(pk+pk)) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [x,y,k]) hc

include hg in
theorem unit_register_contrast (x y : F) (hu : x*x+y*y = 𝟙) :
    E p (P p L (state x y)) = c109Half+x*y ∧
    E p (P p K (state x y)) = c109Half+ -(x*y) := by
  have hl := (c109_feeder_register_energies g hg b f n c x y).1
  rw [left_square_polarization, hu, one_mul, c109_half_double, mul_one] at hl
  have ht := (register_pythagoras g hg b f n c x y).2
  rw [← omegaHaarCompletion_pair_self p (state x y), feeder_pair g hg b f n c, hu, hl] at ht
  refine ⟨hl, ?_⟩
  apply add_left_cancel (a := c109Half+x*y)
  have he : (c109Half+x*y) + (c109Half+ -(x*y)) = 𝟙 := by
    rw [add_add_add_comm, add_neg_cancel, add_zero, c109_half_double]
  exact ht.symm.trans he.symm

#print axioms feeder_pair
#print axioms register_residual
#print axioms register_pythagoras
#print axioms unit_register_contrast

end Registers

section Outlet

variable (p : N) (g : FFLateralSite) (k : Child (r248Arity g.arity))
variable (ho : k.idx ≠ g.out.idx) (hi : k.idx ≠ g.inlet.idx)

local notation "cut" => ffBufferRead g.node g.arity k
local notation "src" => cl104U p g k
local notation "orbit" => cl104Orbit p g k
local notation "tail" => cl104Tail p g k

include ho hi in
theorem outlet_residual (b n : TreeN) :
    R p cut (orbit b n src) = tail b n := by
  apply residual_eq_of_split p cut
  rw [cl104_cut_orbit_u p g k ho hi b n]
  exact (cl104_orbit_u p g k ho hi b n).symm

include ho hi in
theorem outlet_pythagoras (b n : TreeN) :
    B p (P p cut (orbit b n src)) (tail b n) = 𝟘 ∧
    E p (orbit b n src) = E p (P p cut (orbit b n src)) + E p (tail b n) := by
  rw [← outlet_residual p g k ho hi b n]
  exact ⟨omegaHaarCompletion_reminimize_residual_pair_zero p cut _ _,
    omegaHaarCompletion_reminimize_pythagoras p cut _⟩

def emitted (b n : TreeN) : H p :=
  S p (cl104Beta b * cl104Pow (cl104A b) n) (ffLateralOut p g (s o))

theorem emitted_energy (b n : TreeN) :
    E p (emitted p g b n) =
      (cl104Beta b * cl104Pow (cl104A b) n) * (cl104Beta b * cl104Pow (cl104A b) n) := by
  unfold emitted
  rw [omegaHaarCompletion_energy_scale, ← omegaHaarCompletion_pair_self, cl104_gVV, mul_one]

include ho hi in
theorem emitted_orthogonal_to_transport (b n : TreeN) :
    B p (emitted p g b n) (ewBridgeOutletStep p g k b (tail b n)) = 𝟘 := by
  have ht := cl104_tail_out p g k ho hi b n
  unfold emitted
  rw [omegaHaarCompletion_pair_scale_left, cl104_out_step p g k b _ ht,
    omegaHaarCompletion_pair_comm p (ffLateralOut p g (s o)), ff_lateral_limit_adjoint]
  change _ * B p (tail b n) (ffLateralLimit p g true (ffLateralOut p g (s o))) = 𝟘
  rw [(ff_lateral_limit_arrows p g o).2.2.2.2.1, omegaHaarCompletion_pair_comm p (tail b n),
    ht.2.1, mul_zero]

include ho hi in
theorem outlet_tail_increases_by_emission (b n : TreeN) :
    E p (tail b (s n)) = E p (tail b n) + E p (emitted p g b n) := by
  let e := emitted p g b n
  let t := ewBridgeOutletStep p g k b (tail b n)
  have het : B p e t = 𝟘 := emitted_orthogonal_to_transport p g k ho hi b n
  have hte : B p t e = 𝟘 := (omegaHaarCompletion_pair_comm p t e).trans het
  change E p (A p e t) = E p (tail b n) + E p e
  rw [← omegaHaarCompletion_pair_self p (A p e t),
    omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right p e,
    omegaHaarCompletion_pair_add_right p t, het, hte, add_zero, zero_add]
  change B p e e + B p (ewBridgeOutletStep p g k b (tail b n))
    (ewBridgeOutletStep p g k b (tail b n)) = _
  rw [cl104_step_pair p g k ho b, omegaHaarCompletion_pair_self p e,
    omegaHaarCompletion_pair_self p (tail b n), add_comm (E p e)]

def emittedPrefix (b : TreeN) : TreeN → F
  | [] => 𝟘
  | _ :: n => emittedPrefix b n + E p (emitted p g b n)

include ho hi in
theorem emittedPrefix_eq_tail (b n : TreeN) :
    emittedPrefix p g b n = E p (tail b n) := by
  induction n with
  | nil =>
      change 𝟘 = E p (omegaHaarCompletion_zero p)
      exact ((omegaHaarCompletion_energy_zero_iff p _).mpr (omegaHaarCompletion_zero_pinned p)).symm
  | cons u n ih =>
      cases u
      change emittedPrefix p g b n + E p (emitted p g b n) = E p (tail b (s n))
      rw [ih, outlet_tail_increases_by_emission p g k ho hi]

include ho hi in
theorem source_and_emitted_budget (b n : TreeN) :
    E p (P p cut (orbit b n src)) + emittedPrefix p g b n = 𝟙 := by
  rw [emittedPrefix_eq_tail p g k ho hi, ← (outlet_pythagoras p g k ho hi b n).2,
    ← omegaHaarCompletion_pair_self, cl104_orbit_pair p g k ho, cl104_gUU]

include ho hi in
theorem source_cut_energy (b n : TreeN) :
    E p (P p cut (orbit b n src)) = cl104Pow (cl104A b) n * cl104Pow (cl104A b) n := by
  rw [cl104_cut_orbit_u p g k ho hi, omegaHaarCompletion_energy_scale,
    ← omegaHaarCompletion_pair_self p src, cl104_gUU, mul_one]

include ho hi in
theorem release_below_threshold_of_remaining_source (b n : TreeN)
    (d : FFLateralSite) (hd : d.arity = o) (f : TreeN) (a : OmegaHaarAnchorIndex)
    (r : H p) (j : TreeN) (xs : List F) (q M : F) (t : TreeN)
    (hq : 𝟘 ≤ q) (hr : E p r ≤ M) (hru : E p (A p r (ffDRPTrain p d j xs)) ≤ M)
    (hroute : ffDRPTrainInputEnergy xs ≤ E p (P p cut (orbit b n src)))
    (hgap : (cl104Pow (cl104A b) n * cl104Pow (cl104A b) n) * ((M+M)+(M+M)) < q*q) :
    ¬ q ≤ ffDRPTriggerDelta p a (fun x => ffDRPProtectedRounds p d f x t) r (ffDRPTrain p d j xs) := by
  intro htrigger
  have hM : 𝟘 ≤ M := TreeR.le_trans (omegaHaarCompletion_energy_nonneg p r) hr
  have h₂ : (𝟘 : F) ≤ M+M := by
    have h := TreeR.add_le_add hM hM
    rw [add_zero] at h
    exact h
  have h₄ : (𝟘 : F) ≤ (M+M)+(M+M) := by
    have h := TreeR.add_le_add h₂ h₂
    rw [add_zero] at h
    exact h
  rw [source_cut_energy p g k ho hi] at hroute
  have hb := ff_drp_autonomous_train_release_budget p d hd f a r j xs q M hq hr hru t htrigger
  have hcap := TreeR.mul_le_mul_of_nonneg_left h₄ hroute
  rw [mul_comm ((M+M)+(M+M)) (ffDRPTrainInputEnergy xs),
    mul_comm ((M+M)+(M+M)) (cl104Pow (cl104A b) n * cl104Pow (cl104A b) n)] at hcap
  exact TreeR.not_lt_of_le (TreeR.le_trans hb hcap) hgap

#print axioms outlet_residual
#print axioms outlet_pythagoras
#print axioms emitted_orthogonal_to_transport
#print axioms outlet_tail_increases_by_emission
#print axioms source_and_emitted_budget
#print axioms release_below_threshold_of_remaining_source

end Outlet

end LocalStar.Rootless.PaperFQuadratic
