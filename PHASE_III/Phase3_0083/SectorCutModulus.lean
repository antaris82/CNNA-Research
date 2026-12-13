import Phase3_0083.SectorSupport
import Phase3_0053.FiniteDensity

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (root : OmegaNode TreeN.zero) (b : TreeN)
local notation "e0" => (omegaParent TreeN.zero root,omegaIncoming TreeN.zero root)
local notation "q" => (TreeN.succ (TreeN.succ b))
local notation "cut" => (omegaSectorEdgeCut TreeN.zero root q)

def p3cgSectorCut (n : TreeN) : List (OmegaOrientedEdge TreeN.zero) := e0 :: cut n

theorem p3cg_sector_cut_nodup (n : TreeN) : NodupL (p3cgSectorCut root b n) :=
  ⟨p3ce_incoming_not_in_cut root b n,omegaSectorEdgeCut_nodup TreeN.zero root q n⟩

def p3cgDepthBound : List (OmegaOrientedEdge TreeN.zero) → TreeN
  | [] => TreeN.zero
  | e::F => TreeN.maxN (TreeN.succ (Word.depth (omegaModeRelativeWord root e.1))) (p3cgDepthBound F)

theorem p3cg_depth_cover (F : List (OmegaOrientedEdge TreeN.zero)) (n : TreeN)
    (hn : TreeN.PathLE (p3cgDepthBound root F) n) (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e F) (hs : P3cgSectorEdge root b e) : InL e (p3cgSectorCut root b n) := by
  cases hs with
  | inl h => exact Or.inl h
  | inr h =>
    obtain ⟨m,hm⟩ := h
    revert hn he
    induction F with
    | nil => intro _ h; exact h.elim
    | cons f F ih =>
      intro hn he
      cases he with
      | inl h =>
        subst e
        exact Or.inr (omegaSectorEdgeCut_nested TreeN.zero root q _ n
          (TreeN.le_of_maxN_le_left hn) f (p3cf_cut_canonical_bound root b f m hm))
      | inr h => exact ih (TreeN.le_of_maxN_le_right hn) h

end

section
variable (p root : OmegaNode TreeN.zero) (b : TreeN)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "U" => (fun X : H => OmegaPinnedRealEnergyCarrier.potential (omegaHaarNamedEnergyCompletion_pinned p X))

theorem p3cg_sector_exterior_bound (X : H) (hS : P3cgSupported p root b X)
    (F : List (OmegaOrientedEdge TreeN.zero)) (n : TreeN) (hn : TreeN.PathLE (p3cgDepthBound root F) n)
    (r : QStar) (ht : OmegaRealPrimitiveExteriorBound (U X) F r) :
    OmegaRealPrimitiveExteriorBound (U X) (p3cgSectorCut root b n) r := by
  intro G hG
  apply TreeR.le_trans _ (ht G hG)
  apply SComplex.sumRL_le
  intro e _
  dsimp only
  cases hB : memB e (p3cgSectorCut root b n) with
  | true =>
    have hz : omegaRealPrimitiveExteriorCost (U X) (p3cgSectorCut root b n) e = 𝟘 := by
      unfold omegaRealPrimitiveExteriorCost
      rw [hB] <;> rfl
    rw [hz]
    exact omegaRealExteriorCost_nonneg (U X) F e
  | false =>
    unfold omegaRealPrimitiveExteriorCost
    rw [hB]
    cases hF : memB e F with
    | false => exact TreeR.le_refl _
    | true =>
      skip
      have hnS : ¬ P3cgSectorEdge root b e := fun h =>
        (memB_false_iff e _).mp hB (p3cg_depth_cover root b F n hn e ((memB_iff e F).mp hF) h)
      unfold omegaRealEdgeCost
      rw [← r164EdgeCoord_drop p X e,hS e hnS,zero_mul]
      exact TreeR.le_refl _

def p3cgNamedSectorModulus (A : OmegaHaarNamedEnergyCauchy p) (k : TreeN) : TreeN :=
  p3cgDepthBound root (omegaHaarNamedEnergyLimit_cut p A k)

theorem p3cg_named_sector_cut_error (A : OmegaHaarNamedEnergyCauchy p) (k n : TreeN)
    (hS : P3cgSupported p root b (omegaHaarNamedEnergy_class p A))
    (hn : TreeN.PathLE (p3cgNamedSectorModulus p root A k) n) :
    let X := omegaHaarNamedEnergy_class p A
    r73HaarSqDist p X (r164EdgeProjection p (p3cgSectorCut root b n) X) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  dsimp only
  apply p3bc_edge_projection_error p _ (p3cg_sector_cut_nodup root b n)
  exact p3cg_sector_exterior_bound p root b _ hS _ n hn _ (omegaHaarNamedEnergyLimit_cut_tail p A k)

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3cgSectorCut
#print axioms LocalStar.Rootless.p3cg_sector_cut_nodup
#print axioms LocalStar.Rootless.p3cgDepthBound
#print axioms LocalStar.Rootless.p3cg_depth_cover
#print axioms LocalStar.Rootless.p3cg_sector_exterior_bound
#print axioms LocalStar.Rootless.p3cgNamedSectorModulus
#print axioms LocalStar.Rootless.p3cg_named_sector_cut_error
