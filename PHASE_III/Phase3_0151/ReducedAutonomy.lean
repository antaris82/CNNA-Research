import Phase3_0151.SideChildHidden
import Phase3_0103.BinaryBlockReadout
import Phase3_0130.ArityCofinality

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "Z" => omegaHaarCompletion_zero
local notation "ip" => omegaHaarCompletion_pair

theorem p3na_no_factor (p u : N) (b f c : TreeN)
    (hbf : TreeN.PathLE b f) (hc : ¬ TreeN.PathLT c (r248Arity b))
    (x : H p) (hx : P p (A u b) x = x) (hn : x ≠ Z p) :
    ¬ ∃ T : H p → H p, ∀ v : H p,
      P p (A u b) (p3slRetrieve p u f c v) = T (P p (A u b) v) := by
  rintro ⟨T, hT⟩
  let y := p3slCreate p u f c x
  have h := p3sh_dark_to_visible p u b f c hbf hc x hx
  have hd : P p (A u b) y = Z p := h.1
  have hr : p3slRetrieve p u f c y = x := h.2.1
  have hz : p3slRetrieve p u f c (Z p) = Z p :=
    p3sl_move_zero p (omegaStep TreeN.zero u c) u f
  have h1 := hT y
  rw [hr, hx, hd] at h1
  have h0 := hT (Z p)
  rw [hz, omegaHaarCompletion_reminimize_zero] at h0
  exact hn (h1.trans h0.symm)

theorem p3na_no_factor_at_root (u : N) (b f c : TreeN)
    (hbf : TreeN.PathLE b f) (hc : ¬ TreeN.PathLT c (r248Arity b)) :
    ¬ ∃ T : H u → H u, ∀ v : H u,
      P u (A u b) (p3slRetrieve u u f c v) = T (P u (A u b) v) := by
  let x := p3daBinaryMode u []
  have h0 : P u (A u TreeN.zero) x = x := p3da_binary_mode_fixed u []
  have hx : P u (A u b) x = x := by
    calc
      _ = P u (A u b) (P u (A u TreeN.zero) x) := congrArg (P u (A u b)) h0.symm
      _ = _ := (omegaHaarCompletion_reminimize_nested_up u _ _
        (p3dot_same_root_arity u TreeN.zero b (TreeN.zero_le b)) x).trans h0
  have hn : x ≠ Z u := by
    intro he
    have hu : ip u x x = 𝟙 := p3da_binary_mode_unit u []
    rw [he, omegaHaarCompletion_pair_zero_left] at hu
    exact TreeR.zero_ne_one hu
  exact p3na_no_factor u u b f c hbf hc x hx hn

theorem p3na_next_arity_no_factor (u : N) (b : TreeN) :
    ¬ ∃ T : H u → H u, ∀ v : H u,
      P u (A u b) (p3slRetrieve u u (TreeN.succ b) (r248Arity b) v) = T (P u (A u b) v) :=
  p3na_no_factor_at_root u b (TreeN.succ b) (r248Arity b)
    (TreeN.le_succ b) (TreeN.lt_irrefl _)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3na_no_factor
#print axioms LocalStar.Rootless.p3na_no_factor_at_root
#print axioms LocalStar.Rootless.p3na_next_arity_no_factor
