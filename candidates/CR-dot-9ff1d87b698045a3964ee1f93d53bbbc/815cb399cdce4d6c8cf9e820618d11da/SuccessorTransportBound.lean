import SuccessorWordBudget

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.SuccessorTransportBound
open SuccessorSupport SuccessorWordBudget

set_option maxHeartbeats 600000

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "C" => r164EdgeCoord
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "K" => omegaHaarCompletion_commutator
local notation "en" => omegaHaarCompletion_energy
local notation "s" => TreeN.succ
local notation "two" => omegaRealTwo

theorem initial_silent (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    C p (ffFoilAdjacentChart p b c 𝟘 𝟙) (selectedEdge p b c) = 𝟘 := by
  let e := selectedEdge p b c
  let a := r249Base p b
  let d := r249Deep p b (s b) [c]
  have hA : Omits e a := omits_of_label _ _ (TreeN.le_succ _)
  have hD : Omits e d := omits_of_label _ _ (TreeN.le_refl _)
  have hh (q : OmegaHaarAnchorIndex) (hq : Omits e q) (x : H p) : C p (P p q x) e = 𝟘 := by
    rw [r164EdgeCoord_drop]
    exact omegaHaarCompletion_reminimize_omittedEdge_zero p q x e hq
  have ha := hh a hA (P p d (r249Eta p b [c]))
  have hd := hh d hD (P p a (r249Eta p b [c]))
  have hk : C p (K p a d (r249Eta p b [c])) e = 𝟘 := by
    unfold r164EdgeCoord at ha hd ⊢
    rw [omegaHaarCompletion_commutator,omegaHaarCompletion_pair_difference_left,ha,hd,neg_zero,add_zero]
  unfold r164EdgeCoord at hk ⊢
  rw [ffFoilAdjacentChart,omegaHaarSpectralPlane,omegaHaarSpectralComplex,
    omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,
    hk,mul_zero,mul_zero,zero_mul,zero_add]

theorem initial_unit (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    en p (ffFoilAdjacentChart p b c 𝟘 𝟙) = 𝟙 := by
  rw [← omegaHaarCompletion_pair_self,ff_foil_adjacent_chart_pair,zero_mul,one_mul,zero_add]

theorem target_read (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    C p (ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙))
      (selectedEdge p b c) = freshRead (s b) := by
  rw [ff_foil_adjacent_transport_chart]
  exact detail_read p (s b) (liftChild b c)

theorem word_read_budget (p : N) (b : TreeN) (c : Child (r248Arity b)) (xs : List OmegaHaarAnchorIndex) :
    Band (budget (selectedEdge p b c) xs)
      (C p (p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙)) (selectedEdge p b c)) := by
  have hz : Band (𝟘 : F) (C p (ffFoilAdjacentChart p b c 𝟘 𝟙) (selectedEdge p b c)) := by
    rw [initial_silent]
    unfold Band
    rw [neg_zero]
    exact ⟨TreeR.le_refl _,TreeR.le_refl _⟩
  have h := word_budget p (selectedEdge p b c) xs _ (initial_unit p b c) 𝟘 hz
  rw [zero_add] at h
  exact h

theorem approximate_transport_budget (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex) (eps : F) (heps : 𝟘 ≤ eps)
    (he : en p (D p
      (ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙))
      (p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙))) ≤ eps*eps) :
    Band (budget (selectedEdge p b c) xs+eps) (freshRead (s b)) := by
  let x := p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙)
  let y := ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙)
  let e := selectedEdge p b c
  have hc : C p (D p y x) e = C p y e + -C p x e := omegaHaarCompletion_pair_difference_left p y x (r163EdgeUnit p e)
  have h := TreeR.le_trans (p3_edge_coord_energy_le p (D p y x) e) he
  rw [hc] at h
  have hh := band_add (word_read_budget p b c xs) (band_of_square heps h)
  change Band (budget e xs+eps) (C p x e + (C p y e + -C p x e)) at hh
  rw [add_left_comm,add_neg_cancel,add_zero] at hh
  rw [show C p y e = freshRead (s b) from target_read p b c] at hh
  exact hh

theorem exact_transport_budget (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex)
    (h : p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙) =
      ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙)) :
    Band (budget (selectedEdge p b c) xs) (freshRead (s b)) := by
  have hh := word_read_budget p b c xs
  rw [h,target_read] at hh
  exact hh

theorem price_scaling (e : E) :
    ofQ (natCast (s e.2)) * priceSquare e = (two*two)*(𝟙+𝟙) := by
  let a : QStar := natCast (s e.2)
  have ha : a ≠ 𝟘 := TField.natCast_succ_ne_zero _
  unfold priceSquare invMinimum
  change ofQ a * ((two*two)*(ofQ (inv a)+ofQ (inv a))) = _
  rw [mul_left_comm, left_distrib,← ofQ_mul,TField.mul_inv_cancel' ha,ofQ_one]

theorem exact_count_square (p : N) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex)
    (h : p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙) =
      ffFoilAdjacentTransport p b (s b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙)) :
    let e := selectedEdge p b c
    let k : F := ofQ (natCast (wideCount e xs))
    ofQ (natCast (s e.2))*(freshRead (s b)*freshRead (s b)) ≤
      ((two*two)*(𝟙+𝟙))*(k*k) := by
  dsimp only
  let e := selectedEdge p b c
  let k : F := ofQ (natCast (wideCount e xs))
  have hk := band_square (exact_transport_budget p b c xs h)
  change freshRead (s b)*freshRead (s b) ≤ (k*price e)*(k*price e) at hk
  rw [mul_mul_mul_comm,price_square] at hk
  have hp : (𝟘 : QStar) ≤ natCast (s e.2) := TOField.le_of_lt (TOField.natCast_pos (TreeN.zero_lt_succ _))
  have hq : (𝟘 : F) ≤ ofQ (natCast (s e.2)) := by rw [← ofQ_zero]; exact ofQ_le_ofQ hp
  have hr := TreeR.mul_le_mul_of_nonneg_left hq hk
  rw [mul_comm (k*k),← mul_assoc (ofQ (natCast (s e.2))) (priceSquare e),price_scaling] at hr
  exact hr

end LocalStar.Rootless.SuccessorTransportBound
