import Phase3_0192.GenesisFoilExteriorBudget
import Phase3_0175.GenesisExteriorOutlet

open CSR CRing TField TreeR LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "L" => ffLateralLimit
local notation "I" => cnnaMemory_iter
local notation "X" => ffLateralOut

def ffFoilDrainMode (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity)) : H p :=
  ffBufferMode p g.node g.arity (ffBufferWord g.arity c o)

local notation "M" => ffFoilDrainMode

def ffFoilDrainGate (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity)) (x : H p) : H p :=
  ffOutletRankReflection p 𝟙 (D p (M p g c) (X p g o)) x

def ffFoilDrainRound (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity)) (x : H p) : H p :=
  L p g false (ffFoilDrainGate p g c x)

def ffFoilDrainInput (p : N) (g : FFLateralSite) (c d : Child (r248Arity g.arity)) (a b : F) : H p :=
  A p (S p a (M p g c)) (S p b (M p g d))

private theorem drain_mode_unit (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity)) :
    B p (M p g c) (M p g c) = 𝟙 :=
  (ff_buffer_arm_gram p g.node g.arity c).1 o

private theorem drain_out_unit (p : N) (g : FFLateralSite) (j : TreeN) :
    B p (X p g j) (X p g j) = 𝟙 := (ff_buffer_arm_gram p g.node g.arity g.out).1 j

private theorem drain_cross (p : N) (g : FFLateralSite) (c d : Child (r248Arity g.arity))
    (h : c.idx ≠ d.idx) : B p (M p g c) (M p g d) = 𝟘 :=
  ff_buffer_arms_orthogonal p g.node g.arity c d (fun hcd => h (congrArg Child.idx hcd)) o o

private theorem drain_mode_out (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity))
    (h : c.idx ≠ g.out.idx) (j : TreeN) : B p (M p g c) (X p g j) = 𝟘 :=
  ff_buffer_arms_orthogonal p g.node g.arity c g.out (fun hcd => h (congrArg Child.idx hcd)) o j

private theorem drain_norm (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity))
    (hc : c.idx ≠ g.out.idx) :
    (𝟙 : F) * B p (D p (M p g c) (X p g o)) (D p (M p g c) (X p g o)) = 𝟙+𝟙 := by
  apply ff_outlet_matched_reflection
  · rw [one_mul,drain_mode_unit]
  · rw [drain_out_unit,drain_mode_unit]
  · rw [omegaHaarCompletion_pair_comm,drain_mode_out p g c hc]

theorem ff_foil_drain_round_pair (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity))
    (hc : c.idx ≠ g.out.idx) (x y : H p) :
    B p (ffFoilDrainRound p g c x) (ffFoilDrainRound p g c y) = B p x y := by
  unfold ffFoilDrainRound ffFoilDrainGate
  rw [ff_lateral_limit_pair]
  exact ff_outlet_rank_pair p 𝟙 _ x y (drain_norm p g c hc)

theorem ff_foil_drain_round_inverse (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity))
    (hc : c.idx ≠ g.out.idx) (x : H p) :
    ffFoilDrainGate p g c (L p g true (ffFoilDrainRound p g c x)) = x ∧
    ffFoilDrainRound p g c (ffFoilDrainGate p g c (L p g true x)) = x := by
  constructor
  · unfold ffFoilDrainRound
    rw [show L p g true (L p g false (ffFoilDrainGate p g c x)) = ffFoilDrainGate p g c x from
      ff_lateral_limit_inverse p g false _]
    unfold ffFoilDrainGate
    exact ff_outlet_rank_involutive p 𝟙 _ x (drain_norm p g c hc)
  · unfold ffFoilDrainRound ffFoilDrainGate
    rw [ff_outlet_rank_involutive p 𝟙 _ (L p g true x) (drain_norm p g c hc)]
    exact ff_lateral_limit_inverse p g true x

theorem ff_foil_drain_selected (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity))
    (hc : c.idx ≠ g.out.idx) : ffFoilDrainRound p g c (M p g c) = X p g (s o) := by
  unfold ffFoilDrainRound ffFoilDrainGate
  rw [ff_outlet_matched_swap p 𝟙 _ _ (by rw [one_mul,drain_mode_unit])
    ((omegaHaarCompletion_pair_comm p (X p g o) (M p g c)).trans (drain_mode_out p g c hc o))]
  exact (ff_lateral_limit_arrows p g o).2.1

theorem ff_foil_drain_spectator (p : N) (g : FFLateralSite) (c d : Child (r248Arity g.arity))
    (hcd : c.idx ≠ d.idx) (hdo : d.idx ≠ g.out.idx) (hdi : d.idx ≠ g.inlet.idx) :
    ffFoilDrainRound p g c (M p g d) = M p g d := by
  unfold ffFoilDrainRound ffFoilDrainGate
  rw [ff_outlet_rank_pass p 𝟙 _ _ (by rw [omegaHaarCompletion_pair_difference_left,
    drain_cross p g c d hcd,omegaHaarCompletion_pair_comm p (X p g o) (M p g d),
    drain_mode_out p g d hdo,neg_zero,add_zero])]
  have hf := ff_lateral_other_cut_fixed p g false d hdo hdi (M p g d)
  rw [show P p (ffBufferRead g.node g.arity d) (M p g d) = M p g d from
    ff_buffer_read_same p g.node g.arity d o] at hf
  exact hf

theorem ff_foil_drain_old_advance (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity))
    (hc : c.idx ≠ g.out.idx) (j : TreeN) :
    ffFoilDrainRound p g c (X p g (s j)) = X p g (s (s j)) := by
  have hn : o ≠ s j := Ne.symm (TreeN.succ_ne_zero j)
  unfold ffFoilDrainRound ffFoilDrainGate
  rw [ff_outlet_rank_pass p 𝟙 _ _ (by rw [omegaHaarCompletion_pair_difference_left,
    drain_mode_out p g c hc,show B p (X p g o) (X p g (s j)) = 𝟘 from
      (ff_buffer_arm_gram p g.node g.arity g.out).2 o (s j) hn,neg_zero,add_zero])]
  exact (ff_lateral_limit_arrows p g (s j)).2.1

private theorem drain_round_add (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity)) (x y : H p) :
    ffFoilDrainRound p g c (A p x y) = A p (ffFoilDrainRound p g c x) (ffFoilDrainRound p g c y) := by
  unfold ffFoilDrainRound ffFoilDrainGate
  rw [ff_outlet_rank_add,ff_lateral_limit_add]

private theorem drain_round_scale (p : N) (g : FFLateralSite) (c : Child (r248Arity g.arity)) (t : F) (x : H p) :
    ffFoilDrainRound p g c (S p t x) = S p t (ffFoilDrainRound p g c x) := by
  unfold ffFoilDrainRound ffFoilDrainGate
  rw [ff_outlet_rank_scale,ff_lateral_limit_scale]

theorem ff_foil_drain_input_comm (p : N) (g : FFLateralSite) (c d : Child (r248Arity g.arity)) (a b : F) :
    ffFoilDrainInput p g c d a b = ffFoilDrainInput p g d c b a :=
  omegaHaarCompletion_add_comm p _ _

theorem ff_foil_drain_initial_dark (p : N) (g : FFLateralSite) (c d : Child (r248Arity g.arity))
    (hco : c.idx ≠ g.out.idx) (hdo : d.idx ≠ g.out.idx) (a b : F) :
    P p (ffPhaseOutput g) (ffFoilDrainInput p g c d a b) = Z p := by
  unfold ffFoilDrainInput
  change P p (ffBufferRead g.node g.arity g.out) (A p (S p a (M p g c)) (S p b (M p g d))) = Z p
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,
    show P p (ffBufferRead g.node g.arity g.out) (M p g c) = Z p from
      ff_buffer_read_cross p g.node g.arity g.out c (Ne.symm hco) o,
    show P p (ffBufferRead g.node g.arity g.out) (M p g d) = Z p from
      ff_buffer_read_cross p g.node g.arity g.out d (Ne.symm hdo) o,
    omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem ff_foil_drain_orbit (p : N) (g : FFLateralSite) (c d : Child (r248Arity g.arity))
    (hco : c.idx ≠ g.out.idx) (hcd : c.idx ≠ d.idx) (hdo : d.idx ≠ g.out.idx)
    (hdi : d.idx ≠ g.inlet.idx) (a b : F) (n : TreeN) :
    I p (ffFoilDrainRound p g c) (s n) (ffFoilDrainInput p g c d a b) =
      A p (S p a (X p g (s n))) (S p b (M p g d)) := by
  induction n with
  | nil =>
    change ffFoilDrainRound p g c (A p (S p a (M p g c)) (S p b (M p g d))) = _
    rw [drain_round_add,drain_round_scale,drain_round_scale,
      ff_foil_drain_selected p g c hco,ff_foil_drain_spectator p g c d hcd hdo hdi]; rfl
  | cons k n ih =>
    cases k
    change ffFoilDrainRound p g c (I p (ffFoilDrainRound p g c) (s n) (ffFoilDrainInput p g c d a b)) = _
    rw [ih,drain_round_add,drain_round_scale,drain_round_scale,
      ff_foil_drain_old_advance p g c hco,ff_foil_drain_spectator p g c d hcd hdo hdi]; rfl

theorem ff_foil_drain_outgoing_energy (p : N) (g : FFLateralSite) (c d : Child (r248Arity g.arity))
    (hco : c.idx ≠ g.out.idx) (hcd : c.idx ≠ d.idx) (hdo : d.idx ≠ g.out.idx)
    (hdi : d.idx ≠ g.inlet.idx) (a b : F) (n : TreeN) :
    E p (P p (ffPhaseOutput g) (I p (ffFoilDrainRound p g c) (s n) (ffFoilDrainInput p g c d a b))) = a*a := by
  rw [ff_foil_drain_orbit p g c d hco hcd hdo hdi a b n]
  change E p (P p (ffBufferRead g.node g.arity g.out) (A p (S p a (X p g (s n))) (S p b (M p g d)))) = _
  rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_scale,
    show P p (ffBufferRead g.node g.arity g.out) (X p g (s n)) = X p g (s n) from
      ff_buffer_read_same p g.node g.arity g.out (s n),
    show P p (ffBufferRead g.node g.arity g.out) (M p g d) = Z p from
      ff_buffer_read_cross p g.node g.arity g.out d (Ne.symm hdo) o,
    omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero,omegaHaarCompletion_energy_scale,
    ← omegaHaarCompletion_pair_self,drain_out_unit,mul_one]

theorem ff_foil_drain_opposite_orbits (p : N) (g : FFLateralSite) (c d : Child (r248Arity g.arity))
    (hco : c.idx ≠ g.out.idx) (hci : c.idx ≠ g.inlet.idx) (hcd : c.idx ≠ d.idx)
    (hdo : d.idx ≠ g.out.idx) (hdi : d.idx ≠ g.inlet.idx) (a b : F) (n : TreeN) :
    I p (ffFoilDrainRound p g c) (s n) (ffFoilDrainInput p g c d a b) =
      A p (S p a (X p g (s n))) (S p b (M p g d)) ∧
    I p (ffFoilDrainRound p g d) (s n) (ffFoilDrainInput p g c d a b) =
      A p (S p b (X p g (s n))) (S p a (M p g c)) := by
  constructor
  · exact ff_foil_drain_orbit p g c d hco hcd hdo hdi a b n
  · rw [ff_foil_drain_input_comm p g c d a b]
    exact ff_foil_drain_orbit p g d c hdo (Ne.symm hcd) hco hci b a n

def ffFoilDrainChildLeft : Child (r248Arity (s (s (s (s o))))) := ⟨o, by decide⟩
def ffFoilDrainChildRight : Child (r248Arity (s (s (s (s o))))) := ⟨s o, by decide⟩

theorem ff_foil_drain_senary_opposite (p : N) (g : FFLateralSite) (a b : F) (n : TreeN) :
    let t := (ffDRPRegisterSite g).first
    I p (ffFoilDrainRound p t ffFoilDrainChildLeft) (s n) (ffFoilDrainInput p t ffFoilDrainChildLeft ffFoilDrainChildRight a b) =
      A p (S p a (X p t (s n))) (S p b (M p t ffFoilDrainChildRight)) ∧
    I p (ffFoilDrainRound p t ffFoilDrainChildRight) (s n) (ffFoilDrainInput p t ffFoilDrainChildLeft ffFoilDrainChildRight a b) =
      A p (S p b (X p t (s n))) (S p a (M p t ffFoilDrainChildLeft)) := by
  exact ff_foil_drain_opposite_orbits p (ffDRPRegisterSite g).first ffFoilDrainChildLeft ffFoilDrainChildRight
    (by intro h; cases h) (by intro h; cases h) (by intro h; cases h)
    (by intro h; cases h) (by intro h; cases h) a b n

theorem ff_foil_fixed_state_no_entry (p : N) (T : H p → H p)
    (hi : ∀ u v, T u = T v → u = v) (r x : H p) (hr : T r = r) (n : TreeN) :
    I p T n x = r ↔ x = r := by
  induction n with
  | nil => exact Iff.rfl
  | cons k n ih =>
    cases k
    change T (I p T n x) = r ↔ x = r
    constructor
    · intro he
      exact ih.mp (hi _ r (he.trans hr.symm))
    · intro he
      rw [ih.mpr he,hr]

private def fpL : PE := PE.var o
private def fpR : PE := PE.var (s o)
private def fpC : PE := PE.var (s (s o))
private def fpD : PE := PE.var (s (s (s o)))

private theorem drain_compare_cert : polyCheck
    (((fpC*fpC)*fpL)*fpR + -(((fpD*fpD)*fpR)*fpL))
    (((fpC*fpC)+ -(fpD*fpD))*(fpL*fpR)) = true := by decide +kernel

theorem ff_foil_diagonal_attenuation_compare (l r c d : F) :
    ((c*c)*l)*r + -(((d*d)*r)*l) = ((c*c)+ -(d*d))*(l*r) :=
  polyCheck_sound (ρ := lookup [l,r,c,d]) drain_compare_cert

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_drain_round_pair
#print axioms LocalStar.Rootless.ff_foil_drain_round_inverse
#print axioms LocalStar.Rootless.ff_foil_drain_selected
#print axioms LocalStar.Rootless.ff_foil_drain_spectator
#print axioms LocalStar.Rootless.ff_foil_drain_old_advance
#print axioms LocalStar.Rootless.ff_foil_drain_input_comm
#print axioms LocalStar.Rootless.ff_foil_drain_initial_dark
#print axioms LocalStar.Rootless.ff_foil_drain_orbit
#print axioms LocalStar.Rootless.ff_foil_drain_outgoing_energy
#print axioms LocalStar.Rootless.ff_foil_drain_opposite_orbits
#print axioms LocalStar.Rootless.ff_foil_drain_senary_opposite
#print axioms LocalStar.Rootless.ff_foil_fixed_state_no_entry
#print axioms LocalStar.Rootless.ff_foil_diagonal_attenuation_compare
