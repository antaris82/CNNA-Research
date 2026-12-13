import LocalStar.ResponsePLieTransport
import LocalStar.ZornDerivationLie

/-!
# G769 (Kandidat): Komposition PCarrier → LinT → Der(Zorn)

Zusammensetzung zweier vorhandener Sätze:
`LocalStar.PLie.linT_iso` (PCarrier ≅ LinT als Algebra) und
`LocalStar.Zorn.derivZ_lie_hom` (spurfreie LinT ↪ Derivationen der Zorn-Algebra).
Keine neuen Voraussetzungen, keine Wahlprinzipien.
-/

open CSR CRing TField

namespace LocalStar
namespace PLie

/-- Der spurfreie Teil des P-Trägers wirkt treu als Lie-Algebra von Derivationen
der Zorn-Vektormatrixalgebra; genau die spurfreien Elemente liefern Derivationen. -/
theorem r40PCarrier_zornDerivation :
    (∀ X : Op four, PCarrier X →
        (Zorn.IsDerivation (Zorn.derivZ (PhiT X)) ↔ Zorn.TraceZero (PhiT X))) ∧
    (∀ X Y : Op four, PCarrier X → PCarrier Y →
        Zorn.derivZ (PhiT (comm X Y)) =
          Zorn.commD (Zorn.derivZ (PhiT X)) (Zorn.derivZ (PhiT Y))) ∧
    (∀ X Y : Op four, PCarrier X → PCarrier Y →
        Zorn.derivZ (PhiT X) = Zorn.derivZ (PhiT Y) → X = Y) := by
  obtain ⟨hDer, hHom, hInj, hTr⟩ := Zorn.derivZ_lie_hom
  obtain ⟨_, hComm, _, _⟩ := linT_iso
  refine ⟨?_, ?_, ?_⟩
  · intro X _
    exact ⟨hTr _, hDer _⟩
  · intro X Y hX hY
    rw [hComm X Y hX hY]
    exact hHom _ _
  · intro X Y hX hY h
    exact PhiT_injective hX hY (hInj _ _ h)

end PLie
end LocalStar
