import Bridge.EdgeCStar.OmegaEdgeCStarCore
import Rootless_Ends.H1e5dBackwardForwardSeparation
import Rootless_Global.G730HaarWordRotationObstruction
import Bridge.FiniteIndexPort
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Finset
-- CL-23a (claim 542fa4c4a887453db87989c524e01e7b): accepted candidate file candidates/CL-23a/542fa4c4a887453db87989c524e01e7b/OmegaEscapingEdges.lean, body verbatim; integrated as comparison module Bridge.InvariantState.OmegaEscapingEdges.
-- Only import lines were renamed (candidate modules to their integrated module paths); all other lines are unchanged.

open Filter CSR LocalStar LocalStar.Rootless Energy
open scoped Topology InnerProductSpace

namespace CNNAComparison
noncomputable section

local notation "W" => OmegaComplexHilbert
local notation "D" => W →L[ℂ] W
local notation "A" => OmegaHaarAnchorIndex
local notation "E" => OmegaRealEdge

def omegaComplexEdgeBasis : HilbertBasis E ℂ W :=
    HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ W)

theorem omega_complex_edge_basis_apply (p : OmegaNode TreeN.zero) (e : E) :
    omegaComplexEdgeBasis e = omegaComplexInclude (omegaRealEmbed p (r163EdgeUnit p e)) := by
    classical
    rw [omega_real_embed_unit]
    calc
      omegaComplexEdgeBasis e = lp.single 2 e (1 : ℂ) := (omegaComplexEdgeBasis.repr_symm_single e).symm.trans rfl
      _ = _ := by
        apply lp.ext
        funext i
        rw [omega_complex_include_apply, lp.single_apply, lp.single_apply]
        by_cases h : i = e
        · subst i
          rw [Pi.single_eq_same, Pi.single_eq_same, Complex.ofReal_one]
        · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, Complex.ofReal_zero]

theorem omega_complex_sector_omitted_edge (p : OmegaNode TreeN.zero) (a : A) (e : E)
    (he : ∀ n, ¬ ListOps.InL e (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) n)) :
    omegaComplexSector p a (omegaComplexEdgeBasis e) = 0 := by
    have hz : omegaHaarCompletion_reminimize p a (r163EdgeUnit p e) = omegaHaarCompletion_zero p := by
      apply omegaHaarCompletion_pair_ext p
      intro x
      rw [← omegaHaarCompletion_reminimize_selfAdjoint,
        r163EdgeUnit_pair, omegaHaarCompletion_reminimize_omittedEdge_zero p a x e he,
        omegaHaarCompletion_pair_zero_right]
    rw [omega_complex_edge_basis_apply p, omegaComplexSector, omega_complex_lift_on_real,
      omega_real_sector_apply, hz, omega_real_embed_zero, map_zero]

theorem omega_complex_sector_nested_down (p : OmegaNode TreeN.zero) (a d : A)
    (h : OmegaHaarAnchorLE a d) : omegaComplexSector p a * omegaComplexSector p d =
      omegaComplexSector p a := by
    unfold omegaComplexSector
    rw [← omega_complex_lift_mul]
    congr 1
    apply omega_real_extend_unique p
    intro x
    change omegaRealSector p a (omegaRealSector p d (omegaRealEmbed p x)) = _
    rw [omega_real_sector_apply, omega_real_sector_apply, omega_real_sector_apply,
      omegaHaarCompletion_reminimize_nested_down p a d h]

private theorem common_upper_finset (p : OmegaNode TreeN.zero) (s : Finset A) :
    ∃ d : A, ∀ a ∈ s, OmegaHaarAnchorLE a d := by
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨⟨p, TreeN.zero⟩, fun _ h => (Finset.notMem_empty _ h).elim⟩
    | @insert a s _ ih =>
      obtain ⟨d,hd⟩ := ih
      obtain ⟨u,ha,hdu⟩ := omegaHaarAnchorLE_common a d
      refine ⟨u,?_⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact ha
      · exact omegaHaarAnchorLE_trans b d u (hd b hb) hdu

def omegaEscapeEdge (a : A) (n : ℕ) : E :=
    (omegaParentIter TreeN.zero (omegaParent TreeN.zero a.root) (TreeN.succ (IndexPort.path n)),
      TreeN.zero)

theorem omega_escape_edge_injective (a : A) : Function.Injective (omegaEscapeEdge a) := by
    intro m n h
    have he := omegaParentIter_injective TreeN.zero (omegaParent TreeN.zero a.root)
      (congrArg Prod.fst h)
    have hc := congrArg IndexPort.count he
    change IndexPort.count (IndexPort.path m) + 1 = IndexPort.count (IndexPort.path n) + 1 at hc
    rw [IndexPort.count_path, IndexPort.count_path] at hc
    exact Nat.add_right_cancel hc

theorem omega_escape_edge_omitted (a : A) (k n : ℕ) :
    ¬ ListOps.InL (omegaEscapeEdge a k)
      (omegaSectorEdgeCut TreeN.zero a.root (TreeN.succ (TreeN.succ a.b)) (IndexPort.path n)) := by
    intro hm
    have h := r188SectorEdge_parent_cone a (IndexPort.path n) (omegaEscapeEdge a k) hm
    have h' := omegaParentIter_succ_not_child_cone TreeN.zero (omegaParent TreeN.zero a.root)
      (omegaIncoming TreeN.zero a.root) (IndexPort.path k)
    rw [omegaStep_parent] at h'
    exact h' h

theorem omega_finite_sectors_escape (p : OmegaNode TreeN.zero) (s : Finset A) (f : Finset E) :
    ∃ e : E, e ∉ f ∧ ∀ a ∈ s, omegaComplexSector p a (omegaComplexEdgeBasis e) = 0 := by
    classical
    obtain ⟨d,hd⟩ := common_upper_finset p s
    have hf : {k : ℕ | omegaEscapeEdge d k ∈ f}.Finite :=
      f.finite_toSet.preimage (omega_escape_edge_injective d).injOn
    obtain ⟨k,hk⟩ := hf.exists_notMem
    refine ⟨omegaEscapeEdge d k, hk, ?_⟩
    intro a ha
    have hu := omega_complex_sector_omitted_edge p d (omegaEscapeEdge d k) (fun n => by
      rw [← IndexPort.path_count n]
      exact omega_escape_edge_omitted d k (IndexPort.count n))
    calc
      _ = omegaComplexSector p a (omegaComplexSector p d (omegaComplexEdgeBasis (omegaEscapeEdge d k))) := by
        exact congrArg (fun T : D => T _) (omega_complex_sector_nested_down p a d (hd a ha)).symm
      _ = 0 := by rw [hu,map_zero]

private def omegaEscapePick (p : OmegaNode TreeN.zero) (s : Finset A × Finset E) : E :=
    Classical.choose (omega_finite_sectors_escape p s.1 s.2)

private theorem omega_escape_pick_spec (p : OmegaNode TreeN.zero) (s : Finset A × Finset E) :
    omegaEscapePick p s ∉ s.2 ∧ ∀ a ∈ s.1, omegaComplexSector p a
      (omegaComplexEdgeBasis (omegaEscapePick p s)) = 0 :=
    Classical.choose_spec (omega_finite_sectors_escape p s.1 s.2)

private def omegaEscapeIndex : Ultrafilter (Finset A × Finset E) := by
    classical
    exact
    Ultrafilter.of atTop

def omegaEscapeFilter (p : OmegaNode TreeN.zero) : Ultrafilter E :=
    omegaEscapeIndex.map (omegaEscapePick p)

theorem omega_escape_filter_cofinite (p : OmegaNode TreeN.zero) :
    (omegaEscapeFilter p : Filter E) ≤ cofinite := by
    classical
    apply le_cofinite_iff_eventually_ne.mpr
    intro e
    change ∀ᶠ i in (omegaEscapeIndex : Filter (Finset A × Finset E)), omegaEscapePick p i ≠ e
    apply Eventually.filter_mono
    · exact Ultrafilter.of_le atTop
    · filter_upwards [eventually_ge_atTop ((∅, {e}) : Finset A × Finset E)] with i hi
      intro he
      exact (omega_escape_pick_spec p i).1 (he.symm ▸ hi.2 (Finset.mem_singleton_self e))

theorem omega_escape_filter_sector (p : OmegaNode TreeN.zero) (a : A) :
    ∀ᶠ e in (omegaEscapeFilter p : Filter E), omegaComplexSector p a (omegaComplexEdgeBasis e) = 0 := by
    classical
    change ∀ᶠ i in (omegaEscapeIndex : Filter (Finset A × Finset E)),
      omegaComplexSector p a (omegaComplexEdgeBasis (omegaEscapePick p i)) = 0
    apply Eventually.filter_mono
    · exact Ultrafilter.of_le atTop
    · filter_upwards [eventually_ge_atTop (({a}, ∅) : Finset A × Finset E)] with i hi
      exact (omega_escape_pick_spec p i).2 a (hi.1 (Finset.mem_singleton_self a))

end
end CNNAComparison
