import DotOrthogonalReadoutLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEWindow CNNA.PaperERegeneration CNNA.DotRenewBackAction
namespace CNNA.DotPositiveEffectLimit

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "J" => c109Half

structure Effect (p : N) (L : H p → H p) : Prop where
    add : ∀ x y, L (A p x y) = A p (L x) (L y)
    scale : ∀ t x, L (S p t x) = S p t (L x)
    symmetric : ∀ x y, B p x (L y) = B p (L x) y
    lower : ∀ x, 𝟘 ≤ B p x (L x)
    upper : ∀ x, B p x (L x) ≤ B p x x

theorem identity_effect (p : N) : Effect p id :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,omegaHaarCompletion_pair_nonneg p,fun x => TreeR.le_refl (B p x x)⟩

theorem quad_expand (p : N) (L : H p → H p) (h : Effect p L) (x y : H p) (t : F) :
    B p (A p y (S p t x)) (L (A p y (S p t x))) =
      B p y (L y) + t*B p x (L y) + (t*B p x (L y) + t*(t*B p x (L x))) := by
  have hc : B p y (L x) = B p x (L y) :=
    (h.symmetric y x).trans (omegaHaarCompletion_pair_comm _ _ _)
  rw [h.add,h.scale,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_left,
    omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,hc]

theorem dark_cross (p : N) (L : H p → H p) (h : Effect p L) (x y : H p)
    (hx : B p x (L x) = 𝟘) : B p x (L y) = 𝟘 := by
  apply TreeR.eq_of_not_apart
  intro hc
  obtain ⟨r,hr⟩ := TreeR.exists_inv_of_apart hc
  let b := B p y (L y)
  let t := -(J*(b+𝟙))*r
  have ht : t*B p x (L y) = -(J*(b+𝟙)) := by
    unfold t
    rw [mul_assoc,mul_comm r,hr,mul_one]
  have hp := h.lower (A p y (S p t x))
  rw [quad_expand p L h x y t,hx,mul_zero,mul_zero,add_zero,ht,show B p y (L y) = b from rfl] at hp
  have hh : b + -(J*(b+𝟙)) + -(J*(b+𝟙)) = -𝟙 := by
    rw [add_assoc,← neg_add,← right_distrib,c109_half_double,one_mul,neg_add,← add_assoc,add_neg_cancel,zero_add]
  rw [hh] at hp
  have hn := TreeR.add_le_add_right (𝟙:F) hp
  rw [zero_add,neg_add_cancel] at hn
  exact TreeR.not_lt_of_le hn TreeR.zero_lt_one

theorem dark_effect_budget (p : N) (L : H p → H p) (h : Effect p L) (x y : H p)
    (hx : B p x x = 𝟙+𝟙) (hy : B p y y = 𝟙+𝟙) (hxy : B p x y = 𝟙)
    (hd : B p x (L x) = 𝟘) :
    B p y (L y) + J ≤ 𝟙+𝟙 := by
  have hc := dark_cross p L h x y hd
  have hu := h.upper (A p y (S p (-J) x))
  rw [quad_expand p L h x y (-J),hd,hc,mul_zero,mul_zero,add_zero,add_zero,add_zero] at hu
  have hu' := quad_expand p id (identity_effect p) x y (-J)
  change B p (A p y (S p (-J) x)) (A p y (S p (-J) x)) =
    B p y y + (-J)*B p x y + ((-J)*B p x y + (-J)*((-J)*B p x x)) at hu'
  rw [hx,hy,hxy,mul_one] at hu'
  have he : (-J)*((-J)*(𝟙+𝟙)) = J := by rw [← mul_assoc,neg_mul_neg,mul_assoc,left_distrib,mul_one,c109_half_double,mul_one]
  rw [he,neg_add_cancel,add_zero] at hu'
  rw [hu'] at hu
  have h' := TreeR.add_le_add_right J hu
  rw [add_assoc,neg_add_cancel,add_zero] at h'
  exact h'

theorem normalized_effect_cap (p : N) (L : H p → H p) (h : Effect p L) (x y : H p)
    (hx : B p x x = 𝟙+𝟙) (hy : B p y y = 𝟙+𝟙) (hxy : B p x y = 𝟙)
    (hd : B p x (L x) = 𝟘) :
    J*B p y (L y)+J*J ≤ 𝟙 := by
  have hu := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt c109_half_pos)
    (dark_effect_budget p L h x y hx hy hxy hd)
  rw [left_distrib,left_distrib,mul_one,c109_half_double] at hu
  exact hu

theorem actual_effect_cap (p : N) (g : FFLateralSite) (L : H p → H p) (h : Effect p L)
    (hd : B p (ffDRPPhaseReady p g) (L (ffDRPPhaseReady p g)) = 𝟘) :
    J*B p (CNNA.PaperERegeneration.Control.partialCell p g) (L (CNNA.PaperERegeneration.Control.partialCell p g))+J*J ≤ 𝟙 := by
  have hv : B p (CNNA.PaperERegeneration.Control.partialCell p g) (CNNA.PaperERegeneration.Control.partialCell p g) = 𝟙+𝟙 := by
    rw [omegaHaarCompletion_pair_self]
    exact (live_contact p g (𝟙+𝟙) _ (ready_live p g)).2
  exact normalized_effect_cap p L h _ _ (ready_norm p g) hv (actual_partial_cross p g).1 hd

end CNNA.DotPositiveEffectLimit
