import Phase3_0140.GlobalHolding
import Phase3_0133.DirectedCapture
import Phase3_0130.ArityCofinality
import RESEARCH_R234_RESPONSE_STEP.R234_ResponseStepCore

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "O" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "J" => omegaHaarCompletion_rebase
local notation "base" => (fun t : O => r249Base t TreeN.zero)
local notation "deep" => (fun t : O => r249Deep t TreeN.zero
  (TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))) [p3daBinaryChild,p3daBinaryChild])
local notation "W" => (fun g t => p3dbFive g (base t) (deep t))
local notation "U" => (fun g => p3selTransport (-TreeZ.oneZ) g)
local notation "rootMode" => (fun g t => J t g (p3daBinaryMode t []))

theorem p3et_five_common_fixed (g : O) (u v : OmegaHaarAnchorIndex) (x : H g)
    (hu : P g u x = x) (hv : P g v x = x) : p3dbFive g u v x = x := by
  have ha := r234_reflection_fixed g u x hu
  have hd := r234_reflection_fixed g v x hv
  unfold p3dbFive
  rw [hd,ha,hd,ha,hd]

theorem p3et_global_binary_return (g t : O) (x : H g)
    (hx : P g (base t) x = x) : P g (base t) (W g t x) = W g t x := by
  let y := J g t x
  have hy : P t (base t) y = y := by
    change P t (r249Base t TreeN.zero) (J g t x) = J g t x
    rw [← omegaHaarCompletion_reminimize_rebase,hx]
  have h := p3db_five_binary_return t y hy
  calc
    P g (base t) (W g t x) = J t g (P t (base t) (W t t y)) := by
      rw [omegaHaarCompletion_reminimize_rebase]
      change P g (r249Base t TreeN.zero) (W g t x) =
        P g (r249Base t TreeN.zero) (J t g (W t t (J g t x)))
      dsimp only
      rw [p3es_five_global]
    _ = J t g (W t t y) := congrArg (J t g) h
    _ = W g t x := p3es_five_global t g _ _ x

theorem p3et_holding_cut_invariant (g : O) (z : TreeZ) (x : H g)
    (hx : P g ⟨.spine (z+TreeZ.oneZ),TreeN.zero⟩ x = x) :
    P g ⟨.spine (z+TreeZ.oneZ),TreeN.zero⟩ (U g (W g (.spine z) x)) =
      U g (W g (.spine z) x) := by
  have hb : P g (base (.spine z)) x = x := by
    calc
      _ = P g ⟨.spine z,TreeN.zero⟩ (P g ⟨.spine (z+TreeZ.oneZ),TreeN.zero⟩ x) :=
        congrArg (P g ⟨.spine z,TreeN.zero⟩) hx.symm
      _ = x := (omegaHaarCompletion_reminimize_nested_up g _ _
        (p3dz_spine_step_order z TreeN.zero) x).trans hx
  exact p3ek_spine_forward_fixed g z TreeN.zero _ (p3et_global_binary_return g (.spine z) x hb)

theorem p3et_downstream_word_fixed (g : O) (z : TreeZ) (x : H g)
    (hx : P g ⟨.spine ((z+TreeZ.oneZ)+TreeZ.oneZ),TreeN.zero⟩ x = x) :
    W g (.spine z) x = x := by
  let a : OmegaHaarAnchorIndex := ⟨.spine ((z+TreeZ.oneZ)+TreeZ.oneZ),TreeN.zero⟩
  have ha : OmegaHaarAnchorLE a (base (.spine z)) :=
    omegaHaarAnchorLE_trans _ _ _ (p3dz_spine_step_order (z+TreeZ.oneZ) TreeN.zero)
      (p3dz_spine_step_order z TreeN.zero)
  have hd : OmegaHaarAnchorLE a (deep (.spine z)) := by
    change OmegaHaarAnchorLE a ⟨.spine ((z+TreeZ.oneZ)+TreeZ.oneZ),
      TreeN.succ (TreeN.succ (TreeN.succ TreeN.one))⟩
    exact p3dot_same_root_arity _ _ _ (TreeN.zero_le _)
  have hbase : P g (base (.spine z)) x = x := by
    calc
      _ = P g (base (.spine z)) (P g a x) := congrArg (P g (base (.spine z))) hx.symm
      _ = x := (omegaHaarCompletion_reminimize_nested_up g a _ ha x).trans hx
  have hdeep : P g (deep (.spine z)) x = x := by
    calc
      _ = P g (deep (.spine z)) (P g a x) := congrArg (P g (deep (.spine z))) hx.symm
      _ = x := (omegaHaarCompletion_reminimize_nested_up g a _ hd x).trans hx
  exact p3et_five_common_fixed g _ _ x hbase hdeep

theorem p3et_downstream_cut_invariant (g : O) (z : TreeZ) (x : H g)
    (hx : P g ⟨.spine ((z+TreeZ.oneZ)+TreeZ.oneZ),TreeN.zero⟩ x = x) :
    P g ⟨.spine ((z+TreeZ.oneZ)+TreeZ.oneZ),TreeN.zero⟩ (U g (W g (.spine z) x)) =
      U g (W g (.spine z) x) := by
  dsimp only
  have hw := p3et_downstream_word_fixed g z x hx; dsimp only at hw; rw [hw]
  exact p3ek_spine_retains g ((z+TreeZ.oneZ)+TreeZ.oneZ) TreeN.zero x hx

theorem p3et_root_mode_fixed (g t : O) : P g (base t) (rootMode g t) = rootMode g t := by
  change P g (r249Base t TreeN.zero) (J t g (p3daBinaryMode t [])) = J t g (p3daBinaryMode t [])
  rw [← omegaHaarCompletion_reminimize_rebase,p3da_binary_mode_fixed]

theorem p3et_downstream_mode_step (g : O) (z j : TreeZ)
    (hz : TreeZ.LE ((z+TreeZ.oneZ)+TreeZ.oneZ) j) :
    U g (W g (.spine z) (rootMode g (.spine j))) = rootMode g (.spine (j+TreeZ.oneZ)) := by
  let a : OmegaHaarAnchorIndex := ⟨.spine ((z+TreeZ.oneZ)+TreeZ.oneZ),TreeN.zero⟩
  let x := rootMode g (.spine j)
  have hx : P g (base (.spine j)) x = x := p3et_root_mode_fixed g (.spine j)
  have ha : OmegaHaarAnchorLE (base (.spine j)) a := p3dot_spine_order _ _ _ hz
  have hf : P g a x = x := by
    calc
      _ = P g a (P g (base (.spine j)) x) := congrArg (P g a) hx.symm
      _ = x := (omegaHaarCompletion_reminimize_nested_up g _ _ ha x).trans hx
  calc
    _ = U g x := congrArg (U g) (p3et_downstream_word_fixed g z x hf)
    _ = _ := by
      have ht := p3es_root_transport (-TreeZ.oneZ) g (.spine j)
      rw [CRing.neg_neg] at ht
      exact ht

theorem p3et_rebased_forward (g t : O) :
    W g t (rootMode g t) =
      r169Frame g (rootMode g t) (rootMode g (omegaSelectedWordNode TreeN.zero t [p3daBinaryChild]))
        (-TreeR.ofQ p3bhCosQ) (TreeR.ofQ p3bhSinQ) := by
  have hw : W t t (p3daBinaryMode t []) =
      r169Frame t (p3daBinaryMode t []) (p3daBinaryMode t [p3daBinaryChild])
        (-TreeR.ofQ p3bhCosQ) (TreeR.ofQ p3bhSinQ) := by
    rw [← TreeR.ofQ_neg]
    exact p3er_witness_forward t
  dsimp only at hw
  dsimp only
  rw [← p3es_five_rebase,hw,p3es_rebase_frame,← p3de_rebased_binary_mode t g [p3daBinaryChild]]

theorem p3et_spine_incoming (g : O) (z : TreeZ) :
    U g (W g (.spine z) (rootMode g (.spine z))) =
      r169Frame g (rootMode g (.spine (z+TreeZ.oneZ)))
        (rootMode g (.spine ((z+TreeZ.oneZ)+TreeZ.oneZ)))
        (-TreeR.ofQ p3bhCosQ) (TreeR.ofQ p3bhSinQ) := by
  have hn : omegaSelectedWordNode TreeN.zero (.spine z) [p3daBinaryChild] = .spine (z+TreeZ.oneZ) := rfl
  have hw := p3et_rebased_forward g (.spine z)
  dsimp only at hw
  rw [hn] at hw
  calc
    _ = U g (r169Frame g (rootMode g (.spine z)) (rootMode g (.spine (z+TreeZ.oneZ)))
        (-TreeR.ofQ p3bhCosQ) (TreeR.ofQ p3bhSinQ)) := congrArg (U g) hw
    _ = _ := by
      dsimp only
      rw [p3es_transport_frame]
      have h0 := p3es_root_transport (-TreeZ.oneZ) g (.spine z)
      have h1 := p3es_root_transport (-TreeZ.oneZ) g (.spine (z+TreeZ.oneZ))
      rw [CRing.neg_neg] at h0 h1
      rw [h0,h1]; rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3et_five_common_fixed
#print axioms LocalStar.Rootless.p3et_global_binary_return
#print axioms LocalStar.Rootless.p3et_holding_cut_invariant
#print axioms LocalStar.Rootless.p3et_downstream_word_fixed
#print axioms LocalStar.Rootless.p3et_downstream_cut_invariant
#print axioms LocalStar.Rootless.p3et_root_mode_fixed
#print axioms LocalStar.Rootless.p3et_downstream_mode_step

#print axioms LocalStar.Rootless.p3et_rebased_forward
#print axioms LocalStar.Rootless.p3et_spine_incoming
