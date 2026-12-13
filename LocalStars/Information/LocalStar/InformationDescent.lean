module

public import LocalStar.HistoryInformation
public import LocalStar.PathInformation
public import LocalStar.NumberRepresentations

@[expose] public section

/-!
# Task 23 — Information descent and the common-source hypothesis (M6, §12, §13, §17)

A *candidate common source* for a family of observables on a carrier `X` is modelled as a map
`σ : X → Y` (no algebraic structure is assumed); an observable `O : X → Z` is *recovered from*
`σ` iff `Factors σ O` (the existing `Info.Factors`).

**Generic descent obstruction** (`collision_blocks_coarser_source`).  If a projection `F` has a
proven collision for `O`, then every candidate source `σ` that is itself reconstructible from `F`
(`Factors F σ`) cannot recover `O`.  Equivalently (`common_source_finer`), any source that recovers
`O` and from which `F` is recovered must *not* be reconstructible from `F`: it must retain strictly
more information than `F`.  `factors_trans` is the composition law of reconstructibility.

**Instances** (all reuse existing collisions):
* histories (M6): `static_source_no_omega` — no source determined by the final static response
  recovers `Ω` (from `HistInfo.omega_collision`); `history_source_finer`; `pair_source_recovers` —
  the explicit pair `(final response, Ω)` recovers both, while the response alone does not (this
  pairing is a *construction retaining extra data*, not an explanatory algebra);
* addresses (§17): `length_source_no_address` — no source determined by the path length recovers
  the address when two distinct letters exist (from `PathInfo.branch_collision`);
* signed pairs (§17): `integer_source_no_pair` — no source determined by the integer value
  `mkZP` recovers the raw pair representation (from `NumRep.pair_collision`).
-/

namespace LocalStar
namespace Origin

open Info

variable {X Y Z W : Type}

/-- Reconstructibility composes. -/
theorem factors_trans {F : X → Y} {G : X → W} {O : X → Z} (h₁ : Factors F G) (h₂ : Factors G O) :
    Factors F O := fun x x' e => h₂ x x' (h₁ x x' e)

/-- **Generic descent obstruction.**  A collision of `F` for `O` prevents every source that is
reconstructible from `F` from recovering `O`. -/
theorem collision_blocks_coarser_source {F : X → Y} {O : X → Z} (c : Collision F O)
    (σ : X → W) (hσ : Factors F σ) : ¬ Factors σ O :=
  fun h => c.not_factors (factors_trans hσ h)

/-- **A common source must be strictly finer.**  If `σ` recovers both `F` and `O` and `F` has a
collision for `O`, then `σ` is not reconstructible from `F`. -/
theorem common_source_finer {F : X → Y} {O : X → Z} (c : Collision F O) (σ : X → W)
    (hO : Factors σ O) : ¬ Factors F σ :=
  fun h => collision_blocks_coarser_source c σ h hO

/-! ## Histories and final static responses (M6) -/

variable {b : TreeN}

/-- **M6.**  No candidate source determined by the final static response recovers the
second-order historical observable `Ω` (any `b`, any center, two distinct children). -/
theorem static_source_no_omega (v : Word (Child b)) {i j : Child b} (hij : i ≠ j)
    (σ : LocalHistory b → W) (hσ : Factors (HistInfo.respMap (b := b)) σ) :
    ¬ Factors σ HistInfo.omegaObs :=
  collision_blocks_coarser_source (HistInfo.omega_collision v hij) σ hσ

/-- **M6.**  Every source recovering `Ω` carries information beyond the final static response. -/
theorem history_source_finer (v : Word (Child b)) {i j : Child b} (hij : i ≠ j)
    (σ : LocalHistory b → W) (hO : Factors σ HistInfo.omegaObs) :
    ¬ Factors (HistInfo.respMap (b := b)) σ :=
  common_source_finer (HistInfo.omega_collision v hij) σ hO

/-- The explicit larger source `(final response, Ω)` recovers both observables, whereas the
response alone does not recover `Ω`. -/
theorem pair_source_recovers (v : Word (Child b)) {i j : Child b} (hij : i ≠ j) :
    Factors (pairMap HistInfo.respMap HistInfo.omegaObs) (HistInfo.respMap (b := b)) ∧
      Factors (pairMap HistInfo.respMap HistInfo.omegaObs) (HistInfo.omegaObs (b := b)) ∧
      ¬ Factors (HistInfo.respMap (b := b)) HistInfo.omegaObs :=
  ⟨fun _ _ e => congrArg Prod.fst e, fun _ _ e => congrArg Prod.snd e,
   HistInfo.omega_not_descend v hij⟩

/-! ## Addresses and numbers (§17) -/

/-- No source determined by the unit path length recovers the address, as soon as two distinct
letters exist. -/
theorem length_source_no_address {α : Type} {a c : α} (h : a ≠ c) (σ : Word α → W)
    (hσ : Factors (Word.pathSum (α := α)) σ) : ¬ Factors σ (fun w => w) :=
  collision_blocks_coarser_source (PathInfo.branch_collision h) σ hσ

/-- No source determined by the signed-integer value recovers the raw pair representation. -/
theorem integer_source_no_pair (σ : TreeN × TreeN → W) (hσ : Factors NumRep.mkZP σ) :
    ¬ Factors σ (fun p => p.1) :=
  collision_blocks_coarser_source NumRep.pair_collision σ hσ

end Origin
end LocalStar
end
