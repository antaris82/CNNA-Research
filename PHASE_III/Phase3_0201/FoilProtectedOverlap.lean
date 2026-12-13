import Phase3_0199.GenesisFoilAdjacentTransport
import Phase3_0184.GenesisDRPProtectedBridge
import Phase3_0152.PrimitiveWordEval
import ConsolidatedR61.HaarCauchySchwarz

open CSR CRing TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "C" => ffFoilAdjacentChart
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "Z" => omegaHaarCompletion_zero
local notation "W" => ffDRPProtectedRounds
local notation "K" => ffDRPRegisterCut

theorem ff_foil_record_word_pair (p : N) (w : List OmegaHaarAnchorIndex) (u v : H p) :
    B p (p3psWord p w u) (p3psWord p w v) = B p u v := by
  induction w generalizing u v with
  | nil => rfl
  | cons a w ih =>
    change B p (p3psWord p w (omegaHaarCompletion_reflection p a u))
      (p3psWord p w (omegaHaarCompletion_reflection p a v)) = _
    rw [ih, omegaHaarCompletion_reflection_pair]

theorem ff_foil_record_rounds_pair (p : N) (g : FFLateralSite) (h : g.arity = o)
    (f n : TreeN) (u v : H p) :
    B p (W p g f u n) (W p g f v n) = B p u v := by
  induction n with
  | nil => rfl
  | cons k n ih =>
    cases k
    rw [show W p g f u (UnitChild.only :: n) = _ from ff_drp_protected_rounds_succ p g f u n,
        show W p g f v (UnitChild.only :: n) = _ from ff_drp_protected_rounds_succ p g f v n,
        ff_drp_protected_round_isometry p g h, ih]

theorem ff_foil_record_cross_cuts (p : N) (g : FFLateralSite) (u : H p) :
    P p (K g false) (P p (K g true) u) = Z p := by
  apply omegaHaarCompletion_reminimize_disjoint_zero
  exact cnna111_sibling_anchors_disjoint g.node (s (s (s (s o)))) (s (s o))
    (s (s (s (s o)))) (by decide)

theorem ff_foil_record_exterior_overlap (p : N) (g : FFLateralSite) (u v : H p)
    (hu : P p (K g true) u = Z p) (hv : P p (K g false) v = Z p) :
    B p (Q p (K g false) u) (Q p (K g true) v) = B p u v := by
  have ha : B p (P p (K g false) u) v = 𝟘 := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint, hv, omegaHaarCompletion_pair_zero_right]
  have hb : B p u (P p (K g true) v) = 𝟘 := by
    rw [← omegaHaarCompletion_reminimize_selfAdjoint, hu, omegaHaarCompletion_pair_zero_left]
  have hc : B p (P p (K g false) u) (P p (K g true) v) = 𝟘 := by
    rw [omegaHaarCompletion_reminimize_selfAdjoint, ff_foil_record_cross_cuts,
      omegaHaarCompletion_pair_zero_right]
  unfold omegaHaarCompletion_residual
  rw [omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_neg_right, hb, neg_zero, add_zero,
    omegaHaarCompletion_pair_neg_left, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_neg_right, ha, hc, neg_zero, add_zero, neg_zero, add_zero]

def ffFoilRecordEndpoint (p : N) (g : FFLateralSite) (f n : TreeN)
    (w : List OmegaHaarAnchorIndex) (u : H p) : H p :=
  W p g f (p3psWord p w u) n

theorem ff_foil_record_endpoint_mirror_pair (p : N) (g : FFLateralSite) (h : g.arity = o)
    (b f n : TreeN) (c : Child (r248Arity b)) (w : List OmegaHaarAnchorIndex) (x y : F) :
    B p (ffFoilRecordEndpoint p g f n w (C p b c x y))
        (ffFoilRecordEndpoint p g f n w (C p b c x (-y))) = x*x + -(y*y) := by
  unfold ffFoilRecordEndpoint
  rw [ff_foil_record_rounds_pair p g h, ff_foil_record_word_pair,
    ff_foil_adjacent_chart_pair, mul_neg]

theorem ff_foil_record_wrong_dark_leaves_overlap (p : N) (g : FFLateralSite)
    (h : g.arity = o) (b f n : TreeN) (c : Child (r248Arity b))
    (w : List OmegaHaarAnchorIndex) (x y : F) :
    let u := ffFoilRecordEndpoint p g f n w (C p b c x y)
    let v := ffFoilRecordEndpoint p g f n w (C p b c x (-y))
    P p (K g true) u = Z p →
    P p (K g false) v = Z p →
    B p (Q p (K g false) u) (Q p (K g true) v) = x*x + -(y*y) := by
  dsimp only
  intro hu hv
  rw [ff_foil_record_exterior_overlap p g _ _ hu hv,
    ff_foil_record_endpoint_mirror_pair p g h]

theorem ff_foil_record_exclusive_needs_balance (p : N) (g : FFLateralSite)
    (h : g.arity = o) (b f n : TreeN) (c : Child (r248Arity b))
    (w : List OmegaHaarAnchorIndex) (x y : F) :
    let u := ffFoilRecordEndpoint p g f n w (C p b c x y)
    let v := ffFoilRecordEndpoint p g f n w (C p b c x (-y))
    P p (K g false) u = u →
    P p (K g true) v = v →
    x*x = y*y := by
  dsimp only
  intro hu hv
  have hz : B p (ffFoilRecordEndpoint p g f n w (C p b c x y))
        (ffFoilRecordEndpoint p g f n w (C p b c x (-y))) = 𝟘 := by
    rw [← hu, omegaHaarCompletion_reminimize_selfAdjoint, ← hv,
      ff_foil_record_cross_cuts, omegaHaarCompletion_pair_zero_right]
  rw [ff_foil_record_endpoint_mirror_pair p g h] at hz
  apply add_right_cancel (c := -(y*y))
  rw [hz, add_neg_cancel]

theorem ff_foil_record_exterior_energy_floor (p : N) (g : FFLateralSite)
    (h : g.arity = o) (b f n : TreeN) (c : Child (r248Arity b))
    (w : List OmegaHaarAnchorIndex) (x y : F) :
    let u := ffFoilRecordEndpoint p g f n w (C p b c x y)
    let v := ffFoilRecordEndpoint p g f n w (C p b c x (-y))
    let d := x*x + -(y*y)
    P p (K g true) u = Z p →
    P p (K g false) v = Z p →
    d*d ≤ omegaHaarCompletion_energy p (Q p (K g false) u) *
      omegaHaarCompletion_energy p (Q p (K g true) v) := by
  dsimp only
  intro hu hv
  have hh := r61C_haarPair_cauchySchwarz p
    (Q p (K g false) (ffFoilRecordEndpoint p g f n w (C p b c x y)))
    (Q p (K g true) (ffFoilRecordEndpoint p g f n w (C p b c x (-y))))
  rw [ff_foil_record_wrong_dark_leaves_overlap p g h b f n c w x y hu hv,
    omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_self] at hh
  exact hh

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_record_word_pair
#print axioms LocalStar.Rootless.ff_foil_record_rounds_pair
#print axioms LocalStar.Rootless.ff_foil_record_cross_cuts
#print axioms LocalStar.Rootless.ff_foil_record_exterior_overlap
#print axioms LocalStar.Rootless.ff_foil_record_endpoint_mirror_pair
#print axioms LocalStar.Rootless.ff_foil_record_wrong_dark_leaves_overlap
#print axioms LocalStar.Rootless.ff_foil_record_exclusive_needs_balance
#print axioms LocalStar.Rootless.ff_foil_record_exterior_energy_floor
