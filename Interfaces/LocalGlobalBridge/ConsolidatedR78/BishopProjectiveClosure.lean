import ConsolidatedR76.ProjectiveImage
import ConsolidatedR67.HaarCompletenessSandwich
import TreeAnalysis.PathMax
import Rootless_Global.G548HaarCompletionDiagonal

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

-- R77 mathematical candidate 1: projection energy is monotone along the *actual* anchor order.
theorem r77_projection_energy_monotone (p : OmegaNode TreeN.zero)
    (x : R75ProjectionLimit p) (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) :
    omegaHaarCompletion_energy p (x.components a).val ≤
      omegaHaarCompletion_energy p (x.components d).val := by
  have he := congrArg Subtype.val (x.compatible a d h)
  change omegaHaarCompletion_reminimize p a (x.components d).val =
    (x.components a).val at he
  rw [← he]
  exact omegaHaarCompletion_reminimize_energy_le p a (x.components d).val

-- R77 mathematical candidate 2: the directed Cauchy modulus ALONE implies a global bound.
-- Uses G555 Pythagoras and G537 common upper anchors, no division, square root or choice.
theorem r77_modulated_implies_bounded (p : OmegaNode TreeN.zero)
    (x : R75ProjectionLimit p) (h : R76EnergyModulated p x) :
    ∃ M : TreeR QStar, R76EnergyBounded p x M := by
  obtain ⟨a, ha⟩ := h TreeN.zero
  let M := omegaHaarCompletion_energy p (x.components a).val +
    TreeR.ofQ (eps (K := QStar) TreeN.zero)
  refine ⟨M, ?_⟩
  intro d
  obtain ⟨s, hds, has⟩ := omegaHaarAnchorLE_common d a
  have hp : omegaHaarCompletion_reminimize p a (x.components s).val =
      (x.components a).val := by
    have hc := congrArg Subtype.val (x.compatible a s has)
    exact hc
  have hg : omegaHaarCompletion_energy p
      (omegaHaarCompletion_residual p a (x.components s).val) ≤
        TreeR.ofQ (eps (K := QStar) TreeN.zero) := by
    change omegaHaarCompletion_energy p
      (omegaHaarCompletion_difference p (x.components s).val
        (omegaHaarCompletion_reminimize p a (x.components s).val)) ≤ _
    rw [hp]
    exact ha a s (omegaHaarAnchorLE_refl a) has
  have hs : omegaHaarCompletion_energy p (x.components s).val ≤ M := by
    rw [omegaHaarCompletion_reminimize_pythagoras p a (x.components s).val, hp]
    exact TreeR.add_le_add_left
      (omegaHaarCompletion_energy p (x.components a).val) hg
  exact TreeR.le_trans (r77_projection_energy_monotone p x d s hds) hs

/-! ## R77C – Bedingte Surjektivität von Ψ_p (Claude)

Unter der ausdrücklich angenommenen Klassenfolgen-Vollständigkeit `r67C_HaarClassComplete`
und einer konstruktiv gegebenen monotonen kofinalen Stufenfolge mit gegebenem
Sequenz-Modulus liegt eine kompatible Familie im Bild von Ψ_p. Keine Auswahl, keine Division,
keine Wurzel. Die Vollständigkeit ist Voraussetzung, nicht Ergebnis. -/

/-- Eine monotone, kofinale Stufenfolge als *Datum* (nicht aus `omegaHaarAnchorLE_common` gewählt). -/
structure R77CofinalSchedule where
  stage : TreeN → OmegaHaarAnchorIndex
  mono : ∀ n m : TreeN, TreeN.PathLE n m → OmegaHaarAnchorLE (stage n) (stage m)
  cofinal : ∀ a : OmegaHaarAnchorIndex, ∃ n : TreeN, OmegaHaarAnchorLE a (stage n)

/-- Gleichheit aus beliebig kleinem quadratischem Energieabstand (positive Definitheit). -/
theorem r77C_eq_of_sqDist_small (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (hsmall : ∀ k : TreeN, r73HaarSqDist p A B ≤ TreeR.ofQ (eps (K := QStar) k)) :
    A = B := by
  let D := omegaHaarCompletion_difference p A B
  have hle : omegaHaarCompletion_energy p D ≤ 𝟘 := by
    rw [TreeR.le_def]
    apply TreeR.rnonneg_of_forall_add_eps
    intro k
    have hk := hsmall k
    unfold r73HaarSqDist at hk
    rw [TreeR.le_def] at hk
    rw [zero_add, add_comm]
    exact hk
  have hE : omegaHaarCompletion_energy p D = 𝟘 :=
    TreeR.le_antisymm hle (omegaHaarCompletion_energy_nonneg p D)
  have hz := (omegaHaarCompletion_energy_zero_iff p D).mp hE
  apply omegaHaarNamedEnergyCompletion_pinned_injective p
  apply omegaPinnedReal_ext
  intro v
  have hv := congrArg (fun X : OmegaPinnedRealEnergyCarrier p => X.potential v) hz
  change (omegaHaarNamedEnergyCompletion_pinned p
    (omegaHaarCompletion_difference p A B)).potential v = 𝟘 at hv
  rw [omegaHaarCompletion_difference_pinned] at hv
  change (omegaHaarNamedEnergyCompletion_pinned p A).potential v +
    -(omegaHaarNamedEnergyCompletion_pinned p B).potential v = 𝟘 at hv
  rw [← add_zero ((omegaHaarNamedEnergyCompletion_pinned p A).potential v),
    ← neg_add_cancel ((omegaHaarNamedEnergyCompletion_pinned p B).potential v),
    ← add_assoc, hv, zero_add]

/-- Grenzwert-Identifikation: Konvergiert die Stufenfolge gegen `L`, so hat `L`
genau die Projektionswerte der Familie. -/
theorem r77C_limit_has_projections (p : OmegaNode TreeN.zero)
    (c : R77CofinalSchedule) (x : R75ProjectionLimit p)
    (L : OmegaHaarNamedEnergyCompletion p)
    (hL : OmegaHaarCompletionConverges p (fun n => (x.components (c.stage n)).val) L) :
    r75D_globalToProjective p L = x := by
  apply r76C_projectionLimit_ext
  intro a
  change omegaHaarCompletion_reminimize p a L = (x.components a).val
  obtain ⟨n0, hn0⟩ := c.cofinal a
  have hconv := (r73_haarConverges_iff_sqDist p _ L).1 hL
  apply r77C_eq_of_sqDist_small
  intro k
  obtain ⟨N, hN⟩ := hconv k
  let n := TreeN.maxN N n0
  have han : OmegaHaarAnchorLE a (c.stage n) :=
    omegaHaarAnchorLE_trans a (c.stage n0) (c.stage n) hn0
      (c.mono n0 n (TreeN.le_maxN_right N n0))
  have hcomp : omegaHaarCompletion_reminimize p a (x.components (c.stage n)).val =
      (x.components a).val :=
    congrArg Subtype.val (x.compatible a (c.stage n) han)
  rw [← hcomp]
  exact TreeR.le_trans (r73_sqDist_reminimize_le p a L (x.components (c.stage n)).val)
    (hN n (TreeN.le_maxN_left N n0))

/-- **Bedingte Surjektivität**: Unter `r67C_HaarClassComplete` liegt jede kompatible
Familie mit monotoner kofinaler Stufenfolge und gegebenem Sequenz-Modulus im Bild von Ψ_p. -/
theorem r77C_conditional_surjective (p : OmegaNode TreeN.zero)
    (H : r67C_HaarClassComplete p) (c : R77CofinalSchedule) (x : R75ProjectionLimit p)
    (μ : TreeN → TreeN)
    (hμ : ∀ k n m : TreeN, TreeN.PathLE (μ k) n → TreeN.PathLE (μ k) m →
      r73HaarSqDist p (x.components (c.stage n)).val (x.components (c.stage m)).val
        ≤ TreeR.ofQ (eps (K := QStar) k)) :
    ∃ L : OmegaHaarNamedEnergyCompletion p, r75D_globalToProjective p L = x := by
  have hC := (r73_haarCauchy_iff_sqDist p (fun n => (x.components (c.stage n)).val) μ).2 hμ
  obtain ⟨L, hL⟩ := H _ μ hC
  exact ⟨L, r77C_limit_has_projections p c x L hL⟩

/-- Korollar: unter `ChoiceNN` (R58-Oberschranke). -/
theorem r77C_conditional_surjective_of_choice (hc : TreeR.ChoiceNN) (p : OmegaNode TreeN.zero)
    (c : R77CofinalSchedule) (x : R75ProjectionLimit p) (μ : TreeN → TreeN)
    (hμ : ∀ k n m : TreeN, TreeN.PathLE (μ k) n → TreeN.PathLE (μ k) m →
      r73HaarSqDist p (x.components (c.stage n)).val (x.components (c.stage m)).val
        ≤ TreeR.ofQ (eps (K := QStar) k)) :
    ∃ L : OmegaHaarNamedEnergyCompletion p, r75D_globalToProjective p L = x :=
  r77C_conditional_surjective p (r67C_haarClassComplete_of_choice hc p) c x μ hμ

/-- Eindeutigkeit des Urbilds (aus R75D): das Urbild ist eindeutig, die Rekonstruktion
ist also eine Bijektion auf die so beschriebenen Familien. -/
theorem r77C_preimage_unique (p : OmegaNode TreeN.zero) (x : R75ProjectionLimit p)
    (L L' : OmegaHaarNamedEnergyCompletion p)
    (h : r75D_globalToProjective p L = x) (h' : r75D_globalToProjective p L' = x) : L = L' :=
  r75D_globalToProjective_injective p (h.trans h'.symm)

/-! ## R78C – Offizieller Vollständigkeitsbegriff: benannte Vertreter (Bishop) (Claude)

Projektentscheidung R78: Die Haar-Vervollständigung gilt als vollständig im Sinn von
Bishop — Folgen, deren Vertreter mitgeführt werden, besitzen mit Modulus einen Grenzwert.
Das ist auswahlfrei (G548). Die Vollständigkeit für reine Klassenfolgen
(`r67C_HaarClassComplete`) bleibt als Grenze markiert; sie ist mindestens UC (R67C)
und folgt aus `ChoiceNN` (R58) — Future-ToDo „Auswahl“. -/

/-- Offizieller Begriff: Vollständigkeit für Folgen mit benannten Vertretern. -/
def R78HaarCompleteWithRepresentatives (p : OmegaNode TreeN.zero) : Prop :=
  ∀ (B : TreeN → OmegaHaarNamedEnergyCauchy p) (μ : TreeN → TreeN),
    OmegaPinnedRealEnergyCauchy
      (fun n => omegaHaarNamedEnergyCompletion_pinned p (omegaHaarNamedEnergy_class p (B n))) μ →
    ∃ L : OmegaHaarNamedEnergyCompletion p,
      OmegaHaarCompletionConverges p (fun n => omegaHaarNamedEnergy_class p (B n)) L

/-- **Auswahlfrei bewiesen**: Die Haar-Vervollständigung ist vollständig mit benannten Vertretern. -/
theorem r78C_haarComplete_withRepresentatives (p : OmegaNode TreeN.zero) :
    R78HaarCompleteWithRepresentatives p := by
  intro B μ h
  exact omegaHaarCompletion_complete_of_named p (fun n => omegaHaarNamedEnergy_class p (B n))
    μ h B (fun _ => rfl)

/-- Eine kompatible Familie mit Stufenfolge, deren Stufenwerte *benannte Vertreter* tragen. -/
structure R78RepresentedFamily (p : OmegaNode TreeN.zero) where
  family : R75ProjectionLimit p
  schedule : R77CofinalSchedule
  rep : TreeN → OmegaHaarNamedEnergyCauchy p
  rep_spec : ∀ n, omegaHaarNamedEnergy_class p (rep n) = (family.components (schedule.stage n)).val
  modulus : TreeN → TreeN
  modulus_spec : ∀ k n m : TreeN, TreeN.PathLE (modulus k) n → TreeN.PathLE (modulus k) m →
    r73HaarSqDist p (family.components (schedule.stage n)).val
      (family.components (schedule.stage m)).val ≤ TreeR.ofQ (eps (K := QStar) k)

/-- **Unbedingte, auswahlfreie Rekonstruktion**: Jede kompatible Familie mit monotoner
kofinaler Stufenfolge, benannten Vertretern und Modulus liegt im Bild von Ψ_p. -/
theorem r78C_surjective_of_represented (p : OmegaNode TreeN.zero) (R : R78RepresentedFamily p) :
    ∃ L : OmegaHaarNamedEnergyCompletion p, r75D_globalToProjective p L = R.family := by
  have hC := (r73_haarCauchy_iff_sqDist p
    (fun n => (R.family.components (R.schedule.stage n)).val) R.modulus).2 R.modulus_spec
  obtain ⟨L, hL⟩ := omegaHaarCompletion_complete_of_named p
    (fun n => (R.family.components (R.schedule.stage n)).val) R.modulus hC R.rep R.rep_spec
  exact ⟨L, r77C_limit_has_projections p R.schedule R.family L hL⟩

/-- Das Urbild ist eindeutig: Rekonstruktion ist eine Bijektion auf die vertretenen Familien. -/
theorem r78C_represented_preimage_unique (p : OmegaNode TreeN.zero) (R : R78RepresentedFamily p)
    (L L' : OmegaHaarNamedEnergyCompletion p)
    (h : r75D_globalToProjective p L = R.family) (h' : r75D_globalToProjective p L' = R.family) :
    L = L' :=
  r77C_preimage_unique p R.family L L' h h'

#print axioms LocalStar.Rootless.r77C_conditional_surjective
#print axioms LocalStar.Rootless.r77C_limit_has_projections
#print axioms LocalStar.Rootless.r78C_haarComplete_withRepresentatives
#print axioms LocalStar.Rootless.r78C_surjective_of_represented
#print axioms LocalStar.Rootless.r78C_represented_preimage_unique

end Rootless
end LocalStar
