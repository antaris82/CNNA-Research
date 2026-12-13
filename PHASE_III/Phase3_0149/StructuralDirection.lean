import Phase3_0149.AdjointLayerOscillation
import Phase3_0149.ComplementMixedEdge
import Phase3_0148.CellCovariance
import Phase3_0146.ProvenanceMoments

open CSR CRing TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "ip" => omegaHaarCompletion_pair
local notation "Z" => omegaHaarCompletion_zero
local notation "s" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "A" => OmegaHaarAnchorIndex.mk
local notation "C" => p3arC
local notation "B" => p3arA
local notation "U" => p3selTransport (-TreeZ.oneZ)

theorem p3sd_all_parents_removed (keep : N → Prop)
    (h : ∀ u v : N, omegaParent TreeN.zero v = u → ¬ keep u) :
    ∀ u : N, ¬ keep u := by
  intro u
  exact h u (omegaStep TreeN.zero u TreeN.zero) (omegaParent_step _ _ _)

theorem p3sd_all_children_removed (keep : N → Prop)
    (h : ∀ u v : N, omegaParent TreeN.zero v = u → ¬ keep v) :
    ∀ v : N, ¬ keep v := by
  intro v
  exact h (omegaParent TreeN.zero v) v rfl

theorem p3sd_no_adjoint_swap (z : TreeZ) (b : TreeN) (S : H (s z) → H (s z))
    (hinj : ∀ x y, S x = S y → x = y)
    (hc : ∀ x, S (C (s z) z b x) = B (s z) z b (S x))
    (ha : ∀ x, S (B (s z) z b x) = C (s z) z b (S x)) : False := by
  let p := s z
  let a := A (s z) b
  let q := A (s (z+TreeZ.oneZ)) b
  obtain ⟨x,hx,hu⟩ := p3ao_exists_unit_start z b
  have h := (p3gp_fixed_iff p (s z) b TreeN.zero (TreeN.zero_lt_succ _) x).mp hx
  have hq : P p q x = Z p := h.2
  have hp : P p a x = x := h.1
  have h1 : P p q (S x) = S x := by
    calc
      P p q (S x) = C p z b (B p z b (S x)) := (p3ar_CA_child p z b (S x)).symm
      _ = S (B p z b (C p z b x)) := by rw [← hc x,← ha (C p z b x)]
      _ = S x := by rw [p3ar_AC_parent,hp]
  have h2 : P p a (S x) = S (Z p) := by
    calc
      P p a (S x) = B p z b (C p z b (S x)) := (p3ar_AC_parent p z b (S x)).symm
      _ = S (C p z b (B p z b x)) := by rw [← ha x,← hc (B p z b x)]
      _ = S (Z p) := by rw [p3ar_CA_child,hq]
  have hn : OmegaHaarAnchorLE q a := p3gp_anchor_le (s z) b TreeN.zero (TreeN.zero_lt_succ _)
  have hs : P p a (S x) = S x := by
    calc
      P p a (S x) = P p a (P p q (S x)) := congrArg (P p a) h1.symm
      _ = P p q (S x) := omegaHaarCompletion_reminimize_nested_up p _ _ hn (S x)
      _ = S x := h1
  have hz := hinj x (Z p) (hs.symm.trans h2)
  rw [hz,omegaHaarCompletion_pair_zero_left] at hu
  exact TreeR.zero_ne_one hu

theorem p3sd_anchor_step_not_cell_step (z : TreeZ) :
    U (s z) (p3daBinaryMode (s z) [p3daBinaryChild]) ≠
      p3csStep z (p3daBinaryMode (s z) [p3daBinaryChild]) := by
  intro h
  have ht := p3rc_mode_shift z TreeN.one
  change U (s z) (p3daBinaryMode (s z) [p3daBinaryChild]) =
    p3daBinaryMode (s z) [p3daBinaryChild,p3daBinaryChild] at ht
  have h0 := p3da_binary_mode_orth (s z) [p3daBinaryChild] [p3daBinaryChild,p3daBinaryChild]
    (by intro he; cases he)
  have hp := p3pm_hold_one z
  rw [← h,ht,h0] at hp
  exact p3ca_c_ne hp.symm

theorem p3sd_cycle_reversed_on_start (p : N) (z : TreeZ) (b : TreeN) (x : H p)
    (hx : p3arK p z b x = x) :
    let q := A (s (z+TreeZ.oneZ)) b
    omegaHaarCompletion_reflection p q (p3aoJ p z b (omegaHaarCompletion_reflection p q x)) =
      omegaHaarCompletion_neg p (p3aoJ p z b x) := by
  dsimp only
  have h := (p3ar_relative_kernel p z b x).mp hx
  have hq := (p3ar_A_kernel p z b x).mp h.2
  have hr : P p (A (s (z+TreeZ.oneZ)) b) (U p x) = U p x := by
    rw [← p3ar_projection_shift,h.1]
  have hfirst := p3ao_first_quarter p z b x hx
  rw [r234_reflection_zero_mode p _ x hq,p3ao_J_neg,hfirst,p3me_reflection_neg,
    r234_reflection_fixed p _ (U p x) hr]

end LocalStar.Rootless
#print axioms LocalStar.Rootless.p3sd_all_parents_removed
#print axioms LocalStar.Rootless.p3sd_all_children_removed
#print axioms LocalStar.Rootless.p3sd_no_adjoint_swap
#print axioms LocalStar.Rootless.p3sd_anchor_step_not_cell_step
#print axioms LocalStar.Rootless.p3sd_cycle_reversed_on_start
