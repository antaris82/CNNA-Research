import Phase3_0201.FoilPrimitiveFeederBoundary
import Phase3_0154.ExteriorPackets
import Phase3_0154.ExteriorRoutingPlan

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

set_option maxRecDepth 8192

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => p3psWord

def ffFoilCrossingOneLine (p : N) (q a : OmegaHaarAnchorIndex) : Prop :=
  ∃ z : H p, ∀ x : H p, P p q x = Z p → ∃ t : F, P p q (R p a x) = S p t z

theorem ff_foil_crossing_suffix_line (p : N) (q a : OmegaHaarAnchorIndex)
    (w : List OmegaHaarAnchorIndex) (hc : ∀ d, InL d w → ffFoilCutCommutes p q d)
    (ha : ffFoilCrossingOneLine p q a) :
    ∃ z : H p, ∀ x : H p, P p q x = Z p → ∃ t : F, P p q (W p w (R p a x)) = S p t z := by
  obtain ⟨z,hz⟩ := ha
  refine ⟨W p w z,?_⟩
  intro x hx
  obtain ⟨t,ht⟩ := hz x hx
  refine ⟨t,?_⟩
  rw [ff_foil_primitive_word_commutes p q w hc, ht]
  exact ff_run_scale p w t z

theorem ff_foil_feeder_single_crossing_line (g : FFLateralSite) (b : TreeN)
    (c : Child (r248Arity b)) (u v : List OmegaHaarAnchorIndex) (a : OmegaHaarAnchorIndex)
    (hu : ∀ d, InL d u → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) d)
    (hv : ∀ d, InL d v → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) d)
    (ha : ffFoilCrossingOneLine (ffFoilFeederAnchor g) (ffPhaseOutput g) a) :
    let p := ffFoilFeederAnchor g
    ∃ z : H p, ∀ side : Bool, ∃ t : F,
      P p (ffPhaseOutput g) (W p v (R p a (W p u (ffFoilFeederMirror g b c side)))) = S p t z := by
  dsimp only
  let p := ffFoilFeederAnchor g
  let q := ffPhaseOutput g
  obtain ⟨z,hz⟩ := ff_foil_crossing_suffix_line p q a v hv ha
  refine ⟨z,?_⟩
  intro side
  let x := ffFoilFeederMirror g b c side
  apply hz (W p u x)
  have h : P p q x = Z p := ff_foil_feeder_chart_dark g b c 𝟙 (if side then -𝟙 else 𝟙)
  rw [ff_foil_primitive_word_commutes p q u hu, h, p3ps_word_zero]

theorem ff_foil_packet_pair_not_one_line (p : N) (g : FFLateralSite) (z : H p) (t u : F) :
    S p t z = ffDRPPacket p g o false →
    S p u z = ffDRPPacket p g o true → False := by
  intro ht hu
  let a := B p (ffDRPPacket p g o false) z
  let d := B p (ffDRPPacket p g o true) z
  have ht0 : t*a = 𝟙+𝟙 := by
    change t * B p (ffDRPPacket p g o false) z = _
    rw [← omegaHaarCompletion_pair_scale_right, ht, ff_drp_packet_gram, ite_eq_left rfl]
  have ht1 : t*d = 𝟘 := by
    change t * B p (ffDRPPacket p g o true) z = _
    rw [← omegaHaarCompletion_pair_scale_right, ht, ff_drp_packet_gram,
      ite_eq_right (by decide : true ≠ false)]
  have hu1 : u*d = 𝟙+𝟙 := by
    change u * B p (ffDRPPacket p g o true) z = _
    rw [← omegaHaarCompletion_pair_scale_right, hu, ff_drp_packet_gram, ite_eq_left rfl]
  have hn : (𝟙+𝟙 : F) ≠ 𝟘 := by
    intro he
    have hh := TreeR.add_lt_add_right (𝟙 : F) (TreeR.zero_lt_one (K := QStar))
    rw [zero_add, he] at hh
    exact TreeR.lt_irrefl _ (TreeR.lt_trans (TreeR.zero_lt_one (K := QStar)) hh)
  have htne : t ≠ 𝟘 := by intro h; rw [h,zero_mul] at ht0; exact hn ht0.symm
  have hd : d = 𝟘 := TreeR.eq_of_not_not_eq (fun h => TreeR.mul_ne_zero' htne h ht1)
  rw [hd,mul_zero] at hu1
  exact hn hu1.symm

theorem ff_foil_feeder_single_crossing_no_exact (g : FFLateralSite) (b : TreeN)
    (c : Child (r248Arity b)) (u v : List OmegaHaarAnchorIndex) (a : OmegaHaarAnchorIndex)
    (hu : ∀ d, InL d u → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) d)
    (hv : ∀ d, InL d v → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) d)
    (ha : ffFoilCrossingOneLine (ffFoilFeederAnchor g) (ffPhaseOutput g) a) :
    let p := ffFoilFeederAnchor g
    ¬ (∀ side : Bool, W p v (R p a (W p u (ffFoilFeederMirror g b c side))) =
      ffFoilProtectedFeeder g b c (ffFoilFeederMirror g b c side)) := by
  dsimp only
  intro h
  let p := ffFoilFeederAnchor g
  obtain ⟨z,hz⟩ := ff_foil_feeder_single_crossing_line g b c u v a hu hv ha
  have hk (side : Bool) : ∃ t : F, S p t z = ffDRPPacket p g o side := by
    obtain ⟨t,ht⟩ := hz side
    rw [h side, ff_foil_feeder_routes, ff_foil_feeder_packet_fixed] at ht
    exact ⟨t,ht.symm⟩
  obtain ⟨t,ht⟩ := hk false
  obtain ⟨r,hr⟩ := hk true
  exact ff_foil_packet_pair_not_one_line p g z t r ht hr

theorem ff_foil_crossing_pure_requires_midpoint (p : N) (q a : OmegaHaarAnchorIndex)
    (x : H p) (hx : P p q x = Z p) (hy : P p q (R p a x) = R p a x) :
    S p omegaRealTwo (P p q (P p a (R p a x))) = R p a x := by
  let y := R p a x
  have hh : P p q (R p a y) = Z p := by
    change P p q (R p a (R p a x)) = Z p
    rw [omegaHaarCompletion_reflection_involution, hx]
  have hD : omegaHaarCompletion_difference p (S p omegaRealTwo (P p q (P p a y))) y = Z p := by
    unfold omegaHaarCompletion_reflection at hh
    rw [omegaHaarCompletion_reminimize_difference, omegaHaarCompletion_reminimize_scale, hy] at hh
    exact hh
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mp hD

theorem ff_foil_crossing_word_pure_requires_midpoint (p : N) (q a : OmegaHaarAnchorIndex)
    (u v : List OmegaHaarAnchorIndex) (x : H p)
    (hu : ∀ d, InL d u → ffFoilCutCommutes p q d)
    (hv : ∀ d, InL d v → ffFoilCutCommutes p q d)
    (hx : P p q x = Z p)
    (hy : P p q (W p v (R p a (W p u x))) = W p v (R p a (W p u x))) :
    let y := R p a (W p u x)
    P p q y = y ∧ S p omegaRealTwo (P p q (P p a y)) = y := by
  dsimp only
  let y := R p a (W p u x)
  have he : W p v (P p q y) = W p v y := (ff_foil_primitive_word_commutes p q v hv y).symm.trans hy
  have hp : P p q y = y := by
    have hh := congrArg (W p v.reverse) he
    exact (ff_run_inverse p v (P p q y)).symm.trans (hh.trans (ff_run_inverse p v y))
  have hz : P p q (W p u x) = Z p := by
    rw [ff_foil_primitive_word_commutes p q u hu, hx, p3ps_word_zero]
  exact ⟨hp,ff_foil_crossing_pure_requires_midpoint p q a (W p u x) hz hp⟩

theorem ff_foil_feeder_single_crossing_needs_two_midpoints (g : FFLateralSite) (b : TreeN)
    (c : Child (r248Arity b)) (u v : List OmegaHaarAnchorIndex) (a : OmegaHaarAnchorIndex)
    (hu : ∀ d, InL d u → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) d)
    (hv : ∀ d, InL d v → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) d) :
    let p := ffFoilFeederAnchor g
    let q := ffPhaseOutput g
    let y := fun side => R p a (W p u (ffFoilFeederMirror g b c side))
    (∀ side, W p v (y side) = ffFoilProtectedFeeder g b c (ffFoilFeederMirror g b c side)) →
    (∀ side, P p q (y side) = y side ∧
        S p omegaRealTwo (P p q (P p a (y side))) = y side) ∧
      (∀ j k, B p (y j) (y k) = if j = k then 𝟙+𝟙 else 𝟘) := by
  dsimp only
  intro h
  let p := ffFoilFeederAnchor g
  let q := ffPhaseOutput g
  constructor
  · intro side
    let x := ffFoilFeederMirror g b c side
    have hx : P p q x = Z p := ff_foil_feeder_chart_dark g b c 𝟙 (if side then -𝟙 else 𝟙)
    apply ff_foil_crossing_word_pure_requires_midpoint p q a u v x hu hv hx
    rw [h side, ff_foil_feeder_routes, ff_foil_feeder_packet_fixed]
  · intro j k
    rw [omegaHaarCompletion_reflection_pair, ff_foil_primitive_word_pair, ff_foil_feeder_mirror_gram]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_crossing_suffix_line
#print axioms LocalStar.Rootless.ff_foil_feeder_single_crossing_line
#print axioms LocalStar.Rootless.ff_foil_packet_pair_not_one_line
#print axioms LocalStar.Rootless.ff_foil_feeder_single_crossing_no_exact
#print axioms LocalStar.Rootless.ff_foil_crossing_pure_requires_midpoint
#print axioms LocalStar.Rootless.ff_foil_crossing_word_pure_requires_midpoint
#print axioms LocalStar.Rootless.ff_foil_feeder_single_crossing_needs_two_midpoints
