import Rootless_Global.G345CoMovingStrictUniqueness
import Rootless_Ends.H1e2FiniteCutEscape

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- The actual q-ary descendant subtree embedded in primitive Ω.  Only
    the allowed child labels are restricted; Ω itself remains unbounded. -/
inductive OmegaSelectedDescendant (root : OmegaNode TreeN.zero)
    (cs : List TreeN) : OmegaNode TreeN.zero → Prop where
  | origin : OmegaSelectedDescendant root cs root
  | child {v : OmegaNode TreeN.zero}
      (hv : OmegaSelectedDescendant root cs v)
      (c : TreeN) (hc : InL c cs) :
      OmegaSelectedDescendant root cs (omegaStep TreeN.zero v c)

/-- Selected descendants are real descendants of their primitive origin. -/
theorem omegaSelectedDescendant_inCone
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (x : OmegaNode TreeN.zero)
    (hx : OmegaSelectedDescendant root cs x) :
    OmegaInCone TreeN.zero root x := by
  induction hx with
  | origin => exact ⟨[], rfl⟩
  | child hv c hc ih =>
      exact omega_inCone_step TreeN.zero root _ c ih

/-- Restricted rays must START at the specified subtree root. Requiring
    only that their labels lie in `cs` would incorrectly admit rays in
    foreign moving cones and would not fix the intended partial trace. -/
def OmegaSelectedForwardRay
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (ρ : OmegaForwardRay TreeN.zero) : Prop :=
  ρ.origin = root ∧ ∀ n : TreeN, InL (ρ.labels n) cs

/-- Every vertex of an origin-pinned, selected-label ray lies in T_q. -/
theorem omegaSelectedForwardRay_descendant
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (ρ : OmegaForwardRay TreeN.zero)
    (hρ : OmegaSelectedForwardRay root cs ρ) (n : TreeN) :
    OmegaSelectedDescendant root cs (omegaForwardVertex ρ n) := by
  induction n with
  | nil =>
      change OmegaSelectedDescendant root cs
        (omegaRayVertex TreeN.zero ρ.origin ρ.labels TreeN.zero)
      rw [omegaRayVertex_zero, hρ.1]
      exact OmegaSelectedDescendant.origin
  | cons c n ih =>
      rw [UnaryPath.cons_eq_extend c n]
      have hs := omegaRayVertex_succ TreeN.zero ρ.origin ρ.labels n
      change omegaForwardVertex ρ (TreeN.succ n) =
        omegaStep TreeN.zero (omegaForwardVertex ρ n) (ρ.labels n) at hs
      rw [hs]
      exact OmegaSelectedDescendant.child ih (ρ.labels n) (hρ.2 n)

/-- On a selected subtree, a globally co-moving primitive Ω cut move
    is supported at its centre only. The exterior Ω components move with
    the centre and therefore do not contribute infinite primitive energy. -/
theorem omegaCoMoving_selectedSubtree_pointSupport
    (root : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (v : OmegaNode TreeN.zero)
    (hv : OmegaSelectedDescendant root cs v)
    (t : QStar)
    (x : OmegaNode TreeN.zero)
    (hx : OmegaSelectedDescendant root cs x)
    (hneq : x ≠ v) :
    omegaCoMovingPotential v cs t x = 𝟘 := by
  have hRootCone := omegaSelectedDescendant_inCone root cs v hv
  have hRootZero : root ≠ v → omegaCoMovingPotential v cs t root = 𝟘 := by
    intro hne
    apply omegaCoMovingPotential_outsideCone_zero
    intro hback
    exact hne (omegaInCone_antisymm root v hRootCone hback)
  have hAll : ∀ y, OmegaSelectedDescendant root cs y →
      y ≠ v → omegaCoMovingPotential v cs t y = 𝟘 := by
    intro y hy
    induction hy with
    | origin =>
        exact hRootZero
    | @child u hu c hc ih =>
        intro hchildNe
        by_cases huEq : u = v
        · subst u
          exact omegaCoMovingPotential_selectedChild_zero v cs hcs t c hc
        · have hOutside : ¬ InL (u, c) (omegaCoMovingCenterEdges v cs) := by
            intro hmem
            change InL (u, c)
              ((omegaParent TreeN.zero v, omegaIncoming TreeN.zero v) ::
                omegaSiblingEdges v cs) at hmem
            cases hmem with
            | inl hparent =>
                have hp : u = omegaParent TreeN.zero v := congrArg Prod.fst hparent
                have hd : c = omegaIncoming TreeN.zero v := congrArg Prod.snd hparent
                apply hchildNe
                rw [hp, hd, omegaStep_parent]
            | inr hchild =>
                obtain ⟨d, _, hd⟩ := inL_mapL_inv hchild
                exact huEq (congrArg Prod.fst hd)
          have hDrop := omegaCoMovingPotential_outside_drop v cs t (u, c) hOutside
          change omegaCoMovingPotential v cs t u +
            -omegaCoMovingPotential v cs t (omegaStep TreeN.zero u c) = 𝟘 at hDrop
          have hSame : omegaCoMovingPotential v cs t u =
              omegaCoMovingPotential v cs t (omegaStep TreeN.zero u c) :=
            (LocalStar.sub_eq_zero_iff _ _).mp hDrop
          exact hSame.symm.trans (ih huEq)
  exact hAll x hx hneq

/-- Every finite family located inside the same selected subtree is
    point-supported there, precisely on its finite list of centres. -/
theorem omegaFiniteCoMoving_selectedSubtree_zero_off_centres
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs)
    (moves : List OmegaCoMovingMove)
    (hMoves : ∀ m, InL m moves →
      OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs)
    (x : OmegaNode TreeN.zero)
    (hx : OmegaSelectedDescendant root cs x)
    (hOther : ∀ m, InL m moves → x ≠ m.vertex) :
    omegaFiniteCoMovingPotential moves x = 𝟘 := by
  unfold omegaFiniteCoMovingPotential
  apply sumL_eq_zero
  intro m hm
  obtain ⟨hVertex, hChildren⟩ := hMoves m hm
  rw [hChildren]
  exact omegaCoMoving_selectedSubtree_pointSupport root cs hcs
    m.vertex hVertex m.amount x hx (hOther m hm)

/-- **Exact eventually-zero partial trace.** Along each ray based at
    the selected subtree root and using only selected labels, *any* finite
    superposition of co-moving moves at selected subtree nodes is exactly
    zero beyond a computable bound. No compactness or choice is used. -/
theorem omegaFiniteCoMoving_selectedRay_tail_zero
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs)
    (moves : List OmegaCoMovingMove)
    (hMoves : ∀ m, InL m moves →
      OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs)
    (ρ : OmegaForwardRay TreeN.zero)
    (hρ : OmegaSelectedForwardRay root cs ρ)
    (k : TreeN) :
    omegaFiniteCoMovingPotential moves
      (omegaForwardVertex ρ
        (omegaFiniteCutBound ρ (mapL (fun m : OmegaCoMovingMove => m.vertex) moves) + k)) = 𝟘 := by
  let centres := mapL (fun m : OmegaCoMovingMove => m.vertex) moves
  let n := omegaFiniteCutBound ρ centres + k
  apply omegaFiniteCoMoving_selectedSubtree_zero_off_centres root cs hcs moves hMoves
  · exact omegaSelectedForwardRay_descendant root cs ρ hρ n
  · intro m hm he
    have hAvoid := omegaForwardRay_tail_avoids ρ centres k
    apply hAvoid
    rw [he]
    exact inL_mapL (fun m : OmegaCoMovingMove => m.vertex) hm

/-- The embedded selected-tree trace is therefore fixed with the same
    dyadic convergence notion as G341. This is deliberately not the trace
    of all Ω ends. -/
theorem omegaFiniteCoMoving_selectedRay_vanishes
    (root : OmegaNode TreeN.zero) (cs : List TreeN)
    (hcs : NodupL cs)
    (moves : List OmegaCoMovingMove)
    (hMoves : ∀ m, InL m moves →
      OmegaSelectedDescendant root cs m.vertex ∧ m.children = cs)
    (ρ : OmegaForwardRay TreeN.zero)
    (hρ : OmegaSelectedForwardRay root cs ρ) :
    OmegaVanishesAlong (omegaFiniteCoMovingPotential moves)
      (fun n => omegaForwardVertex ρ n) := by
  intro precision
  let N := omegaFiniteCutBound ρ (mapL (fun m : OmegaCoMovingMove => m.vertex) moves)
  refine ⟨N, ?_⟩
  intro n hn
  obtain ⟨k, hk⟩ := TreeN.exists_of_le hn
  rw [hk, omegaFiniteCoMoving_selectedRay_tail_zero root cs hcs moves
    hMoves ρ hρ k, TOField.abs_zero]
  exact eps_nonneg (K := QStar) precision

/-- For the balanced q-ary sector, the choice of children and the
    duplicate-free proof are derived from G340, not added as assumptions. -/
theorem omegaFiniteCoMoving_sectorSelectedRay_vanishes
    (b : TreeN) (root : OmegaNode TreeN.zero)
    (moves : List OmegaCoMovingMove)
    (hVertices : ∀ m, InL m moves →
      OmegaSelectedDescendant root (omegaSelectedChildIndices b) m.vertex)
    (hChildren : ∀ m, InL m moves → m.children = omegaSelectedChildIndices b)
    (ρ : OmegaForwardRay TreeN.zero)
    (hρ : OmegaSelectedForwardRay root (omegaSelectedChildIndices b) ρ) :
    OmegaVanishesAlong (omegaFiniteCoMovingPotential moves)
      (fun n => omegaForwardVertex ρ n) := by
  exact omegaFiniteCoMoving_selectedRay_vanishes root
    (omegaSelectedChildIndices b) (omegaSelectedChildIndices_nodup b)
    moves (fun m hm => ⟨hVertices m hm, hChildren m hm⟩) ρ hρ

end Rootless
end LocalStar
