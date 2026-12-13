import Phase3_0199.GenesisFoilAdjacentTransport
import Phase3_0184.GenesisDRPProtectedBridge

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "M" => ffDRPNormTwoSwap

def ffFoilFeederAnchor (g : FFLateralSite) : N :=
  omegaStep o g.node g.inlet.idx

def ffFoilFeederMirror (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b)) (side : Bool) :
    H (ffFoilFeederAnchor g) :=
  ffFoilAdjacentChart (ffFoilFeederAnchor g) b c 𝟙 (if side then -𝟙 else 𝟙)

theorem ff_foil_feeder_chart_dark (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b))
    (x y : F) :
    P (ffFoilFeederAnchor g) (ffPhaseOutput g)
      (ffFoilAdjacentChart (ffFoilFeederAnchor g) b c x y) = Z (ffFoilFeederAnchor g) := by
  let p := ffFoilFeederAnchor g
  let a := r249Base p b
  let d := r249Deep p b (s b) [c]
  let u := r249Eta p b [c]
  have ha : R251EdgeDisjoint (ffPhaseOutput g) a := by
    apply r188SeparatedCones_disjoint
    exact omega_distinct_child_cones o g.node g.out.idx g.inlet.idx g.separate
  have hd : R251EdgeDisjoint (ffPhaseOutput g) d := by
    apply r188SeparatedCones_disjoint
    intro v hv
    have hc : OmegaInCone o p d.root := ⟨[c.idx],rfl⟩
    exact omega_distinct_child_cones o g.node g.out.idx g.inlet.idx g.separate v
      ⟨hv.1,omegaConfluentCone_trans _ _ _ hc hv.2⟩
  have hzu : P p (ffPhaseOutput g) u = Z p := by
    have hz := omegaHaarCompletion_reminimize_disjoint_zero p _ _ u ha
    rw [(p3cy_adjacent_angle_mode p b c).1] at hz
    exact hz
  unfold ffFoilAdjacentChart omegaHaarSpectralPlane omegaHaarSpectralComplex omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale, hzu,
    omegaHaarCompletion_reminimize_scale, omegaHaarCompletion_reminimize_scale,
    omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ ha,
    omegaHaarCompletion_reminimize_disjoint_zero p _ _ _ hd,
    (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl,
    omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_scale_zeroVector,
    omegaHaarCompletion_scale_zeroVector, omegaHaarCompletion_zero_add]

theorem ff_foil_feeder_packet_fixed (p : N) (g : FFLateralSite) (side : Bool) :
    P p (ffPhaseOutput g) (ffDRPPacket p g o side) = ffDRPPacket p g o side := by
  unfold ffDRPPacket ffLateralOut
  rw [omegaHaarCompletion_reminimize_add, omegaHaarCompletion_reminimize_scale,
    ff_buffer_read_same p g.node g.arity g.out, ff_buffer_read_same p g.node g.arity g.out]

theorem ff_foil_feeder_cross_pair (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b))
    (side lane : Bool) :
    B (ffFoilFeederAnchor g) (ffDRPPacket (ffFoilFeederAnchor g) g o lane)
      (ffFoilFeederMirror g b c side) = 𝟘 := by
  let p := ffFoilFeederAnchor g
  calc
    _ = B p (P p (ffPhaseOutput g) (ffDRPPacket p g o lane)) (ffFoilFeederMirror g b c side) := by
      rw [ff_foil_feeder_packet_fixed]
    _ = _ := by
      rw [omegaHaarCompletion_reminimize_selfAdjoint, ffFoilFeederMirror, ff_foil_feeder_chart_dark,
        omegaHaarCompletion_pair_zero_right]

theorem ff_foil_feeder_mirror_gram (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b))
    (side lane : Bool) :
    B (ffFoilFeederAnchor g) (ffFoilFeederMirror g b c side) (ffFoilFeederMirror g b c lane) =
      if side = lane then 𝟙+𝟙 else 𝟘 := by
  unfold ffFoilFeederMirror
  rw [ff_foil_adjacent_chart_pair]
  cases side <;> cases lane <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false, mul_one, one_mul,
      neg_mul_neg, add_neg_cancel]

private theorem ff_feeder_half_two :
    ofQ (eps (K := QStar) TreeN.one) * (𝟙 + 𝟙) = 𝟙 := by
  change ofQ (eps (K := QStar) TreeN.one) * (ofQ (𝟙 : QStar) + ofQ (𝟙 : QStar)) = ofQ (𝟙 : QStar)
  rw [← ofQ_add, ← ofQ_mul]
  exact congrArg ofQ (of_decide_eq_true (inst := decEqK _ _) rfl)

private theorem ff_feeder_swap_left (p : N) (u v : H p) (hu : B p u u = 𝟙+𝟙)
    (hvu : B p v u = 𝟘) : M p u v u = v := by
  unfold ffDRPNormTwoSwap
  rw [omegaHaarCompletion_pair_difference_left,hu,hvu,neg_zero,add_zero,ff_feeder_half_two,
    omegaHaarCompletion_scale_one]
  apply omegaHaarCompletion_pair_ext p
  intro z
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

private theorem ff_feeder_swap_dark (p : N) (u v x : H p) (hu : B p u x = 𝟘) (hv : B p v x = 𝟘) :
    M p u v x = x := by
  unfold ffDRPNormTwoSwap
  rw [omegaHaarCompletion_pair_difference_left,hu,hv,neg_zero,add_zero,mul_zero,
    omegaHaarCompletion_scale_zero,p3gp_difference_zero_right]

def ffFoilProtectedFeeder (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b))
    (x : H (ffFoilFeederAnchor g)) : H (ffFoilFeederAnchor g) :=
  let p := ffFoilFeederAnchor g
  M p (ffFoilFeederMirror g b c true) (ffDRPPacket p g o true)
    (M p (ffFoilFeederMirror g b c false) (ffDRPPacket p g o false) x)

private theorem ff_feeder_swap_involutive (p : N) (u v x : H p) (hu : B p u u = 𝟙+𝟙)
    (hv : B p v v = 𝟙+𝟙) (huv : B p u v = 𝟘) :
    ffDRPNormTwoSwap p u v (ffDRPNormTwoSwap p u v x) = x := by
    let d := D p u v
    let c : F := ofQ (eps (K := QStar) TreeN.one)
    have hvu : B p v u = 𝟘 := by rw [omegaHaarCompletion_pair_comm,huv]
    have hdd : B p d d = (𝟙+𝟙)+(𝟙+𝟙) := by
        dsimp only [d]
        simp only [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
            hu,hv,huv,hvu,neg_zero,add_zero,zero_add,neg_neg]
    have hcd : c * B p d d = 𝟙+𝟙 := by
        rw [hdd,left_distrib]
        rw [show c * (𝟙+𝟙) = 𝟙 from ff_feeder_half_two]
    have hp : B p d (D p x (S p (c * B p d x) d)) = -B p d x := by
        rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
            mul_comm c (B p d x),mul_assoc,hcd,left_distrib,mul_one,neg_add,← add_assoc,add_neg_cancel,zero_add]
    change D p (D p x (S p (c * B p d x) d)) (S p (c * B p d (D p x (S p (c * B p d x) d))) d) = x
    rw [hp,mul_neg]
    apply omegaHaarCompletion_pair_ext p
    intro z
    simp only [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        neg_mul,neg_neg,add_assoc,neg_add_cancel,add_zero]

theorem ff_foil_feeder_isometry (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b))
    (x y : H (ffFoilFeederAnchor g)) :
    B (ffFoilFeederAnchor g) (ffFoilProtectedFeeder g b c x) (ffFoilProtectedFeeder g b c y) =
      B (ffFoilFeederAnchor g) x y := by
  let p := ffFoilFeederAnchor g
  have hh (side : Bool) (x y : H p) :
      B p (M p (ffFoilFeederMirror g b c side) (ffDRPPacket p g o side) x)
        (M p (ffFoilFeederMirror g b c side) (ffDRPPacket p g o side) y) = B p x y := by
    rw [ff_drp_norm_two_swap_selfadjoint,
      ff_feeder_swap_involutive p _ _ _
        (by rw [ff_foil_feeder_mirror_gram, ite_eq_left rfl])
        (by rw [ff_drp_packet_gram, ite_eq_left rfl])
        (by rw [omegaHaarCompletion_pair_comm, ff_foil_feeder_cross_pair])]
  unfold ffFoilProtectedFeeder
  rw [hh,hh]

theorem ff_foil_feeder_routes (g : FFLateralSite) (b : TreeN) (c : Child (r248Arity b)) (side : Bool) :
    ffFoilProtectedFeeder g b c (ffFoilFeederMirror g b c side) =
      ffDRPPacket (ffFoilFeederAnchor g) g o side := by
  unfold ffFoilProtectedFeeder
  dsimp only
  cases side
  · rw [ff_feeder_swap_left _ _ _ (by rw [ff_foil_feeder_mirror_gram, ite_eq_left rfl])
      (ff_foil_feeder_cross_pair g b c false false)]
    apply ff_feeder_swap_dark
    · rw [omegaHaarCompletion_pair_comm, ff_foil_feeder_cross_pair]
    · rw [ff_drp_packet_gram, ite_eq_right (by decide : true ≠ false)]
  · rw [ff_feeder_swap_dark _ _ _ _ (by rw [ff_foil_feeder_mirror_gram, ite_eq_right (by decide : false ≠ true)])
      (ff_foil_feeder_cross_pair g b c true false)]
    exact ff_feeder_swap_left _ _ _ (by rw [ff_foil_feeder_mirror_gram, ite_eq_left rfl])
      (ff_foil_feeder_cross_pair g b c true true)

theorem ff_foil_feeder_packet_genuine (p : N) (g : FFLateralSite) (side : Bool) :
    ffDRPPacket p g o side = ffDRPRegisterGenuine p g side := by
  cases side <;> simp only [ffDRPRegisterGenuine, ffDRPPacket, Bool.false_eq_true, ite_true,
    ite_false, add_zero, zero_add, neg_zero, ffDRPBank,
    omegaHaarCompletion_add_zero, omegaHaarCompletion_scale_one]

theorem ff_foil_feeder_registers_initially_dark (g : FFLateralSite) (h : g.arity = o)
    (b : TreeN) (c : Child (r248Arity b)) (side lane : Bool) :
    let p := ffFoilFeederAnchor g
    P p (ffDRPRegisterCut g lane) (ffFoilProtectedFeeder g b c (ffFoilFeederMirror g b c side)) =
      Z p := by
  dsimp only
  rw [ff_foil_feeder_routes, ff_foil_feeder_packet_genuine]
  exact ff_drp_register_genuine_dark (ffFoilFeederAnchor g) g h lane side

theorem ff_foil_feeder_protected (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (side : Bool) :
    let p := ffFoilFeederAnchor g
    ffDRPProtectedRounds p g f (ffFoilProtectedFeeder g b c (ffFoilFeederMirror g b c side)) (s n) =
      ffDRPRegisterPacket p g side (s (s (ffDRPProtectedAge n))) := by
  dsimp only
  rw [ff_foil_feeder_routes]
  rw [ff_foil_feeder_packet_genuine]
  exact ff_drp_register_genuine_iterate (ffFoilFeederAnchor g) g h f side n

theorem ff_foil_feeder_fixed_energy (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (side : Bool) :
    let p := ffFoilFeederAnchor g
    let u := ffDRPProtectedRounds p g f (ffFoilProtectedFeeder g b c (ffFoilFeederMirror g b c side)) (s n)
    (omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g false) u),
      omegaHaarCompletion_energy p (P p (ffDRPRegisterCut g true) u)) =
      if side then (𝟘,𝟙+𝟙) else (𝟙+𝟙,𝟘) := by
  dsimp only
  rw [ff_foil_feeder_protected g h]
  let p := ffFoilFeederAnchor g
  let j := s (s (ffDRPProtectedAge n))
  have hl : ffDRPStored p g 𝟙 𝟘 j = ffDRPRegisterPacket p g false j := by
    unfold ffDRPStored
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
  have hr : ffDRPStored p g 𝟘 𝟙 j = ffDRPRegisterPacket p g true j := by
    unfold ffDRPStored
    rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]
  cases side
  · rw [← hl, (ff_drp_protected_fixed_energy p g 𝟙 𝟘 j).1,
      (ff_drp_protected_fixed_energy p g 𝟙 𝟘 j).2, one_mul, one_mul, zero_mul, zero_mul]
    rfl
  · rw [← hr, (ff_drp_protected_fixed_energy p g 𝟘 𝟙 j).1,
      (ff_drp_protected_fixed_energy p g 𝟘 𝟙 j).2, zero_mul, zero_mul, one_mul, one_mul]
    rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_feeder_chart_dark
#print axioms LocalStar.Rootless.ff_foil_feeder_packet_fixed
#print axioms LocalStar.Rootless.ff_foil_feeder_cross_pair
#print axioms LocalStar.Rootless.ff_foil_feeder_mirror_gram
#print axioms LocalStar.Rootless.ff_foil_feeder_routes
#print axioms LocalStar.Rootless.ff_foil_feeder_protected
#print axioms LocalStar.Rootless.ff_foil_feeder_isometry
#print axioms LocalStar.Rootless.ff_foil_feeder_fixed_energy
#print axioms LocalStar.Rootless.ff_foil_feeder_packet_genuine
#print axioms LocalStar.Rootless.ff_foil_feeder_registers_initially_dark
