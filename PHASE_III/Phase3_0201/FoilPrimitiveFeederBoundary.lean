import Phase3_0201.FoilProtectedFeeder
import Phase3_0152.PrimitiveWordSupport
import Phase3_0133.DarkWords

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

set_option maxRecDepth 8192
set_option maxHeartbeats 100000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => omegaHaarCompletion_neg
local notation "E" => omegaHaarCompletion_energy
local notation "W" => p3psWord

def ffFoilCutCommutes (p : N) (a d : OmegaHaarAnchorIndex) : Prop :=
  ∀ x : H p, P p a (P p d x) = P p d (P p a x)

theorem ff_foil_cut_disjoint_commutes (p : N) (a d : OmegaHaarAnchorIndex)
    (h : R251EdgeDisjoint a d) : ffFoilCutCommutes p a d := by
  intro x
  rw [omegaHaarCompletion_reminimize_disjoint_zero p a d x h,
    omegaHaarCompletion_reminimize_disjoint_zero p d a x (r185AnchorDisjoint_symm a d h)]

theorem ff_foil_cut_nested_commutes (p : N) (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) : ffFoilCutCommutes p a d := by
  intro x
  rw [omegaHaarCompletion_reminimize_nested_up p a d h,
    omegaHaarCompletion_reminimize_nested_down p a d h]

theorem ff_foil_primitive_word_commutes (p : N) (q : OmegaHaarAnchorIndex)
    (w : List OmegaHaarAnchorIndex) (hc : ∀ a, InL a w → ffFoilCutCommutes p q a)
    (x : H p) : P p q (W p w x) = W p w (P p q x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    change P p q (W p w (R p a x)) = W p w (R p a (P p q x))
    have hstep : P p q (R p a x) = R p a (P p q x) := by
      have hh : P p q (P p a x) = P p a (P p q x) := hc a (Or.inl rfl) x
      unfold omegaHaarCompletion_reflection
      rw [omegaHaarCompletion_reminimize_difference p q,
        omegaHaarCompletion_reminimize_scale p q, hh]
    exact (ih (fun d hd => hc d (Or.inr hd)) (R p a x)).trans (congrArg (W p w) hstep)

theorem ff_foil_primitive_word_pair (p : N) (w : List OmegaHaarAnchorIndex) (x y : H p) :
    B p (W p w x) (W p w y) = B p x y := by
  induction w generalizing x y with
  | nil => rfl
  | cons a w ih =>
    change B p (W p w (R p a x)) (W p w (R p a y)) = B p x y
    rw [ih, omegaHaarCompletion_reflection_pair]

theorem ff_foil_feeder_commuting_word_exact_error (g : FFLateralSite) (b : TreeN)
    (c : Child (r248Arity b)) (side : Bool) (w : List OmegaHaarAnchorIndex)
    (hc : ∀ a, InL a w → ffFoilCutCommutes (ffFoilFeederAnchor g) (ffPhaseOutput g) a) :
    let p := ffFoilFeederAnchor g
    let x := ffFoilFeederMirror g b c side
    E p (D p (W p w x) (ffFoilProtectedFeeder g b c x)) = (𝟙+𝟙)+(𝟙+𝟙) := by
  dsimp only
  let p := ffFoilFeederAnchor g
  let x := ffFoilFeederMirror g b c side
  let y := ffDRPPacket p g o side
  have hd : P p (ffPhaseOutput g) (W p w x) = Z p := by
    have hx : P p (ffPhaseOutput g) x = Z p := ff_foil_feeder_chart_dark g b c 𝟙 (if side then -𝟙 else 𝟙)
    rw [ff_foil_primitive_word_commutes p _ w hc, hx, p3ps_word_zero]
  have hxy : B p (W p w x) y = 𝟘 := by
    have hy : P p (ffPhaseOutput g) y = y := ff_foil_feeder_packet_fixed p g side
    rw [← hy, ← omegaHaarCompletion_reminimize_selfAdjoint, hd,
      omegaHaarCompletion_pair_zero_left]
  have hyx : B p y (W p w x) = 𝟘 := by rw [omegaHaarCompletion_pair_comm, hxy]
  rw [ff_foil_feeder_routes]
  change E p (D p (W p w x) y) = _
  rw [← omegaHaarCompletion_pair_self, omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right, omegaHaarCompletion_pair_difference_right,
    hxy, hyx, ff_foil_primitive_word_pair, ff_foil_feeder_mirror_gram, ff_drp_packet_gram,
    ite_eq_left rfl, neg_zero, add_zero, zero_add, neg_neg]

theorem ff_foil_feeder_no_disjoint_or_nested_word (g : FFLateralSite) (b : TreeN)
    (c : Child (r248Arity b)) (side : Bool) (w : List OmegaHaarAnchorIndex)
    (hc : ∀ a, InL a w → R251EdgeDisjoint (ffPhaseOutput g) a ∨
      OmegaHaarAnchorLE (ffPhaseOutput g) a ∨ OmegaHaarAnchorLE a (ffPhaseOutput g)) :
    let p := ffFoilFeederAnchor g
    let x := ffFoilFeederMirror g b c side
    E p (D p (W p w x) (ffFoilProtectedFeeder g b c x)) = (𝟙+𝟙)+(𝟙+𝟙) := by
  apply ff_foil_feeder_commuting_word_exact_error
  intro a ha
  rcases hc a ha with hd | hs | hl
  · exact ff_foil_cut_disjoint_commutes _ _ _ hd
  · exact ff_foil_cut_nested_commutes _ _ _ hs
  · intro x
    exact (ff_foil_cut_nested_commutes _ _ _ hl x).symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_foil_cut_disjoint_commutes
#print axioms LocalStar.Rootless.ff_foil_cut_nested_commutes
#print axioms LocalStar.Rootless.ff_foil_primitive_word_commutes
#print axioms LocalStar.Rootless.ff_foil_primitive_word_pair
#print axioms LocalStar.Rootless.ff_foil_feeder_commuting_word_exact_error
#print axioms LocalStar.Rootless.ff_foil_feeder_no_disjoint_or_nested_word
