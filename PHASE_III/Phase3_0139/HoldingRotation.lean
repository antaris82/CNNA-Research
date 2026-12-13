import Phase3_0133.CarrierBank
import Phase3_0133.SideBaseDisjoint
import Phase3_0119.SelectionTransport
import Rootless_Global.G639HaarAmbientRotation

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "U" => p3selTransport (-TreeZ.oneZ) g
local notation "T" => (fun e f => r174AmbientRotation g e f (𝟘,-𝟙))

theorem p3er_hold_quarter (e f : H) (h : r170OrthonormalFrame g e f) : T e f f = e := by
  calc
    T e f f = T e f (r169Frame g e f 𝟘 𝟙) := by rw [r169Frame_second]
    _ = r173RotationAction g e f (𝟘,-𝟙) (r169Frame g e f 𝟘 𝟙) :=
      r174AmbientRotation_onFrame g e f h _ _ _
    _ = e := by
      rw [r173RotationAction_coordinates g e f _ h]
      change r169Frame g e f (𝟘*𝟘 + -((-𝟙)*𝟙)) ((-𝟙)*𝟘+𝟘*𝟙) = e
      simp only [mul_zero,mul_one,neg_neg,zero_add,add_zero,r169Frame_first]

theorem p3er_hold_pair (e f x y : H) (h : r170OrthonormalFrame g e f) :
    B (T e f x) (T e f y) = B x y := by
  apply r174AmbientRotation_pair g e f x y h
  unfold r173RotationUnit r173RotationNorm
  change (𝟘 : TreeR QStar)*𝟘 + (-𝟙)*(-𝟙) = 𝟙
  simp only [zero_mul,neg_mul,mul_neg,one_mul,neg_neg,zero_add]

theorem p3er_side_hold_frame (z : TreeZ) :
    let t : OmegaNode TreeN.zero := .side z TreeN.one (TreeN.succ_ne_zero _) []
    let x := p3dotCaptureBank g t TreeN.zero
    r170OrthonormalFrame g x (U x) := by
  intro t x
  have hx : B x x = 𝟙 := by
    rw [omegaHaarCompletion_pair_self]
    exact p3dot_capture_bank_unit g t TreeN.zero
  have hf : P ⟨t,TreeN.one⟩ x = x := p3dot_capture_bank_fixed g t TreeN.zero
  have hy := p3sel_transport_covariant (-TreeZ.oneZ) g ⟨t,TreeN.one⟩ x
  rw [hf,neg_neg] at hy
  let t' : OmegaNode TreeN.zero := .side (z+TreeZ.oneZ) TreeN.one (TreeN.succ_ne_zero _) []
  change U x = P ⟨t',TreeN.one⟩ (U x) at hy
  have hn : z+TreeZ.oneZ ≠ z := by
    intro h
    have he := congrArg (fun r : TreeZ => -z+r) h
    simp only [← add_assoc,neg_add_cancel,zero_add] at he
    exact (show TreeZ.oneZ ≠ (𝟘 : TreeZ) by decide) he
  have hd : R251EdgeDisjoint ⟨t',TreeN.one⟩ ⟨t,TreeN.one⟩ :=
    p3ejHost_side_base_disjoint (z+TreeZ.oneZ) z TreeN.one TreeN.one
      (TreeN.succ_ne_zero _) (TreeN.succ_ne_zero _) [] [] TreeN.one TreeN.one hn
  refine ⟨hx,?_,?_⟩
  · rw [p3sel_transport_pair,hx]
  · calc
      B (U x) x = B (P ⟨t',TreeN.one⟩ (U x)) (P ⟨t,TreeN.one⟩ x) := by rw [← hy,hf]
      _ = 𝟘 := omegaHaarCompletion_reminimize_disjoint_pair_zero g _ _ _ _ hd

theorem p3er_side_hold_fixed (z : TreeZ) :
    let t : OmegaNode TreeN.zero := .side z TreeN.one (TreeN.succ_ne_zero _) []
    let x := p3dotCaptureBank g t TreeN.zero
    T x (U x) (U x) = x := by
  intro t x
  exact p3er_hold_quarter g x (U x) (p3er_side_hold_frame g z)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3er_hold_quarter
#print axioms LocalStar.Rootless.p3er_hold_pair
#print axioms LocalStar.Rootless.p3er_side_hold_frame
#print axioms LocalStar.Rootless.p3er_side_hold_fixed
