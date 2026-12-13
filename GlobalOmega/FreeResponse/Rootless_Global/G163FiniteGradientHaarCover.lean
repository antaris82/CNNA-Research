import Rootless_Global.G151OmegaFiniteHaarForest
import Rootless_Global.G112FiniteGradientFreeResponse

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- One genuine primitive oriented edge becomes a one-child star.
No new primitive edge, height axis, ground or local degree is introduced. -/
def omegaAtomicHaarStars
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    List (OmegaNode TreeN.zero × List TreeN) :=
  mapL (fun e => (e.1, [e.2])) F

/-- Atomic charts recover precisely the original primitive edge list,
including its order and multiplicities. -/
theorem omegaAtomicHaarStars_edges
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    omegaHaarForestEdges (omegaAtomicHaarStars F) = F := by
  induction F with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | mk v c =>
          change (v, c) :: omegaHaarForestEdges (omegaAtomicHaarStars es) =
            (v, c) :: es
          exact congrArg (List.cons (v, c)) ih

/-- Each atomic primitive star contains its selected child. -/
theorem omegaAtomicHaarStars_nonempty
    (F : List (OmegaOrientedEdge TreeN.zero)) :
    ∀ p, InL p (omegaAtomicHaarStars F) → ∃ c, InL c p.2 := by
  intro p hp
  obtain ⟨e, _, he⟩ := inL_mapL_inv hp
  rw [he]
  exact ⟨e.2, Or.inl rfl⟩

/-- Every duplicate-free finite oriented Ω-edge family has a legitimate
finite primitive Haar-star presentation. -/
def omegaAtomicHaarFiniteCover
    (F : List (OmegaOrientedEdge TreeN.zero)) (hF : NodupL F) :
    OmegaHaarFiniteCover :=
  { stars := omegaAtomicHaarStars F
    edges_nodup := by
      rw [omegaAtomicHaarStars_edges]
      exact hF
    stars_nonempty := omegaAtomicHaarStars_nonempty F }

/-- Every finitely supported rational Ω-gradient admits a finite,
duplicate-free, primitive Haar cover on which all remaining gradients vanish.
The cover is constructed from the existing edge support; it does not assume
that Ω has a finite degree or that the chosen cover is canonical. -/
theorem omegaFiniteGradient_has_haar_cover
    (U : OmegaNode TreeN.zero → QStar)
    (hfinite : omegaFiniteGradient TreeN.zero U) :
    ∃ C : OmegaHaarFiniteCover,
      ∀ e, ¬ InL e (omegaHaarForestEdges C.stars) →
        omegaEdgeDrop TreeN.zero U e = 𝟘 := by
  obtain ⟨F, hF⟩ := hfinite
  let D := FTree.dedupL F
  let C := omegaAtomicHaarFiniteCover D (FTree.nodup_dedupL F)
  refine ⟨C, ?_⟩
  intro e he
  apply hF e
  intro hmem
  apply he
  change InL e (omegaHaarForestEdges (omegaAtomicHaarStars D))
  rw [omegaAtomicHaarStars_edges]
  exact (FTree.mem_dedupL F e).mpr hmem

/-- The finite Haar-cover description is EXACTLY the finitely supported
primitive-gradient class, with no prior designation of a physical root. -/
theorem omegaFiniteGradient_iff_has_haar_cover
    (U : OmegaNode TreeN.zero → QStar) :
    omegaFiniteGradient TreeN.zero U ↔
      ∃ C : OmegaHaarFiniteCover,
        ∀ e, ¬ InL e (omegaHaarForestEdges C.stars) →
          omegaEdgeDrop TreeN.zero U e = 𝟘 := by
  constructor
  · exact omegaFiniteGradient_has_haar_cover U
  · intro h
    obtain ⟨C, hC⟩ := h
    exact ⟨omegaHaarForestEdges C.stars, hC⟩

/-- Together with G112, a rational primitive global free finite-terminal
response is equivalent to possession of a finite Haar edge cover. The
anchor is only a witness ensuring nonempty terminal data. -/
theorem omegaFiniteHaarCover_iff_nonemptyFreeResponse
    (anchor : OmegaNode TreeN.zero)
    (U : OmegaNode TreeN.zero → QStar) :
    (∃ C : OmegaHaarFiniteCover,
      ∀ e, ¬ InL e (omegaHaarForestEdges C.stars) →
        omegaEdgeDrop TreeN.zero U e = 𝟘) ↔
    (∃ vs E, InL anchor vs ∧ OmegaFiniteFreeResponse vs U U E) := by
  exact (omegaFiniteGradient_iff_has_haar_cover U).symm.trans
    (omegaFiniteGradient_iff_primitiveNonemptyResponse anchor U)

/-- Consequently the complete finite primitive support of any rational
finite-gradient Ω-potential has an exact Haar-energy decomposition. -/
theorem omegaFiniteGradient_haar_energy_presentation
    (U : OmegaNode TreeN.zero → QStar)
    (hfinite : omegaFiniteGradient TreeN.zero U) :
    ∃ C : OmegaHaarFiniteCover,
      (∀ e, ¬ InL e (omegaHaarForestEdges C.stars) →
        omegaEdgeDrop TreeN.zero U e = 𝟘) ∧
      omegaEnergyOn TreeN.zero U (omegaHaarForestEdges C.stars) =
        sumL C.stars (fun p =>
          omegaHaarVariance p.2 (omegaMarkedHaarTrace p.1 U) +
          omegaHaarLongEnergy p.2 (omegaMarkedHaarTrace p.1 U) (U p.1)) := by
  obtain ⟨C, hC⟩ := omegaFiniteGradient_has_haar_cover U hfinite
  exact ⟨C, hC, omegaHaarFiniteCover_energy C U⟩

end Rootless
end LocalStar
