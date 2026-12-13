import Phase3_0139.PlaneSaturation
import Phase3_0107.ModeLadder
import Phase3_0058.LeftInverseObstruction
import Phase3_0119.SelectionTransport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "O" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "J" => omegaHaarCompletion_rebase
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "rootMode" => (fun g t => J t g (p3daBinaryMode t []))
local notation "a" => (TreeR.ofQ p3bhCosQ)
local notation "b" => (TreeR.ofQ p3bhSinQ)
local notation "gate" => (fun g t => p3dbFive g (r249Base t TreeN.zero)
  (r249Deep t TreeN.zero (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [p3daBinaryChild,p3daBinaryChild]))

theorem p3es_five_rebase (p g : O) (u v : OmegaHaarAnchorIndex) (X : H p) :
    J p g (p3dbFive p u v X) = p3dbFive g u v (J p g X) := by
  unfold p3dbFive
  rw [omegaHaarCompletion_reflection_rebase,omegaHaarCompletion_reflection_rebase,
    omegaHaarCompletion_reflection_rebase,omegaHaarCompletion_reflection_rebase,
    omegaHaarCompletion_reflection_rebase]

theorem p3es_five_global (p g : O) (u v : OmegaHaarAnchorIndex) (X : H g) :
    J p g (p3dbFive p u v (J g p X)) = p3dbFive g u v X := by
  rw [p3es_five_rebase,omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_id]

theorem p3es_rebase_frame (p g : O) (x y : H p) (r s : TreeR QStar) :
    J p g (r169Frame p x y r s) = r169Frame g (J p g x) (J p g y) r s := by
  unfold r169Frame
  rw [omegaHaarCompletion_rebase_add,omegaHaarCompletion_rebase_scale,omegaHaarCompletion_rebase_scale]

theorem p3es_witness_reverse (t : O) :
    gate t t (p3daBinaryMode t [p3daBinaryChild]) =
      r169Frame t (p3daBinaryMode t []) (p3daBinaryMode t [p3daBinaryChild]) b a := by
  let x := p3daBinaryMode t []
  let y := p3daBinaryMode t [p3daBinaryChild]
  let W := gate t t
  change W y = r169Frame t x y b a
  have hf : W x = r169Frame t x y (-a) b := by
    rw [← TreeR.ofQ_neg]
    exact p3er_witness_forward t
  have ho : B t y x = 𝟘 := p3da_binary_mode_orth t [p3daBinaryChild] [] (by intro h; cases h)
  have hu : B t x x = 𝟙 := p3da_binary_mode_unit t []
  have hv : B t y y = 𝟙 := p3da_binary_mode_unit t [p3daBinaryChild]
  have hb : b ≠ 𝟘 := by
    intro h
    apply p3bh_obstruction_rotation_nonzero
    change (-b)*a = 𝟘
    rw [h,neg_zero,zero_mul]
  have hx : B t (W y) x = b := by
    have hp : B t (W y) (W (W x)) = B t y (W x) := p3db_five_pair t _ _ y (W x)
    have hi : W (W x) = x := p3db_five_involution t _ _ x
    rw [hi,hf,r169Frame_pair_right,ho,hv,mul_zero,zero_add,mul_one] at hp
    exact hp
  have hxy : B t (W y) (W x) = 𝟘 := (p3db_five_pair t _ _ y x).trans ho
  rw [hf,r169Frame_pair_right,hx,neg_mul] at hxy
  have hh := CRing.neg_eq_of_add_eq_zero hxy
  rw [neg_neg,mul_comm a b] at hh
  have hy : B t (W y) y = a := (TreeR.mul_left_cancel_of_ne hb hh).symm
  apply p3er_frame_saturation t x y (W y) ⟨hu,hv,ho⟩
  · exact (p3db_five_pair t _ _ y y).trans hv
  · exact hx
  · exact hy
  · rw [add_comm]
    exact p3bh_obstruction_rotation_unit

theorem p3es_root_potential (g t v : O) :
    (omegaHaarNamedEnergyCompletion_pinned g (rootMode g t)).potential v =
      TreeR.ofQ (r248Mode TreeN.zero t (r249Amplitude TreeN.zero p3daBinaryChild) v) +
        -TreeR.ofQ (r248Mode TreeN.zero t (r249Amplitude TreeN.zero p3daBinaryChild) g) := by
  change (omegaHaarNamedEnergyCompletion_pinned g
    (J t g (r228Block t ⟨t,TreeN.zero⟩ [] (r249Amplitude TreeN.zero p3daBinaryChild)))).potential v = _
  rw [omegaHaarCompletion_rebase_pinned,omegaPinnedRealRebase_potential,
    r248_root_pinned TreeN.zero t v _ (r249_amp_balanced _ _),
    r248_root_pinned TreeN.zero t g _ (r249_amp_balanced _ _)]

theorem p3es_root_transport (k : TreeZ) (g t : O) :
    p3selTransport k g (rootMode g t) = rootMode g (omegaTranslate TreeN.zero (-k) t) := by
  apply omegaHaarNamedEnergyCompletion_pinned_injective g
  apply omegaPinnedReal_ext
  intro v
  have hm (u : O) : r248Mode TreeN.zero (omegaTranslate TreeN.zero (-k) t)
      (r249Amplitude TreeN.zero p3daBinaryChild) u =
      r248Mode TreeN.zero t (r249Amplitude TreeN.zero p3daBinaryChild) (omegaTranslate TreeN.zero k u) := by
    unfold r248Mode
    calc
      _ = omegaShiftedHaarMode (TreeN.succ TreeN.zero) (omegaTranslate TreeN.zero (-k) t)
        (omegaFiniteSectorAmplitudeExtend TreeN.zero (fun c => r249Amplitude TreeN.zero p3daBinaryChild c.idx))
        (omegaTranslate TreeN.zero (-k) (omegaTranslate TreeN.zero k u)) := by rw [omegaTranslate_inverse]
      _ = _ := r237_translate_shifted_mode (-k) _ t _ _
  rw [p3sel_transport_at,p3es_root_potential,p3es_root_potential,p3es_root_potential,hm,hm,add_sub_add_right]

theorem p3es_rebased_reverse (g t : O) :
    gate g t (rootMode g (omegaSelectedWordNode TreeN.zero t [p3daBinaryChild])) =
      r169Frame g (rootMode g t) (rootMode g (omegaSelectedWordNode TreeN.zero t [p3daBinaryChild])) b a := by
  have hw := p3es_witness_reverse t; dsimp only at hw; dsimp only
  rw [p3de_rebased_binary_mode t g [p3daBinaryChild], ← p3es_five_rebase, hw, p3es_rebase_frame]

theorem p3es_transport_frame (k : TreeZ) (g : O) (x y : H g) (r s : TreeR QStar) :
    p3selTransport k g (r169Frame g x y r s) =
      r169Frame g (p3selTransport k g x) (p3selTransport k g y) r s := by
  unfold r169Frame
  rw [p3sel_transport_add,p3sel_transport_scale,p3sel_transport_scale]

theorem p3es_spine_holding (g : O) (z : TreeZ) :
    p3selTransport (-TreeZ.oneZ) g (gate g (.spine z) (rootMode g (.spine (z+TreeZ.oneZ)))) =
      r169Frame g (rootMode g (.spine (z+TreeZ.oneZ)))
        (rootMode g (.spine ((z+TreeZ.oneZ)+TreeZ.oneZ))) b a := by
  have hn : omegaSelectedWordNode TreeN.zero (.spine z) [p3daBinaryChild] = .spine (z+TreeZ.oneZ) := rfl
  have hh := p3es_rebased_reverse g (.spine z)
  rw [hn] at hh
  rw [hh,p3es_transport_frame,p3es_root_transport,p3es_root_transport,CRing.neg_neg] <;> rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3es_five_rebase
#print axioms LocalStar.Rootless.p3es_five_global
#print axioms LocalStar.Rootless.p3es_rebase_frame
#print axioms LocalStar.Rootless.p3es_witness_reverse
#print axioms LocalStar.Rootless.p3es_root_potential
#print axioms LocalStar.Rootless.p3es_root_transport
#print axioms LocalStar.Rootless.p3es_rebased_reverse
#print axioms LocalStar.Rootless.p3es_transport_frame
#print axioms LocalStar.Rootless.p3es_spine_holding
