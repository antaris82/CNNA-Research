import Rootless_Global.G652HaarMarkedLieClassification
import Rootless_Global.G614MarkedShellConformalTransport

/-!
# G770 (Kandidat): konformer Schalentransport ⇔ erzeugte Lie-Algebra vom Typ u(2)

Zusammensetzung zweier vorhandener Sätze mit demselben arithmetischen Kriterium
`a*m + m*z = 1`:
`r168Marked_conformalGain_iff` (T40, konformer Gewinn der markierten Zielprojektion) und
`r176Marked_generated_classification` (T41, Klassifikation der von zwei markierten
einfachen Rotationen erzeugten Bivektor-Lie-Algebra). Die beiden einfachen Rotationen
werden im gelieferten Rahmen F als Bivektorwirkungen dargestellt.
Keine neuen Voraussetzungen.
-/

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

theorem r41MarkedConformal_iff_u2Generation (p v : OmegaNode TreeN.zero) (c d : TreeN)
    (cs ds es : List TreeN)
    (hc : NodupL cs) (hd : NodupL ds) (he : NodupL es) (hv : InL c cs) (hm : InL d ds)
    (hb : TreeN.PathLT TreeN.zero (countL cs)) (hmid : TreeN.PathLT TreeN.zero (countL ds))
    (hlast : TreeN.PathLT TreeN.zero (countL es))
    (hmore : TreeN.PathLT TreeN.one (countL ds)) :
    let w := omegaStep TreeN.zero v c
    let a := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal cs
    let B := r164MarkedShellProjector p w ds (r163EdgeUnit p (v,c))
    let X := r168Residual p (r165ShellMode p v c cs) B a
    let z := (𝟙 : TreeR QStar) + -r164MarkedShellReciprocal es
    let C := r165ShellMode p w d ds
    let Y := r168Residual p (r164MarkedShellProjector p (omegaStep TreeN.zero w d) es (r163EdgeUnit p (w,d))) C z
    let PB := r168MarkedTargetProjection p w d ds es B
    let PX := r168MarkedTargetProjection p w d ds es X
    ∃ F : R175Frame p, ∃ r s t j k l n : R175Scalar,
      (∀ U, r175SimpleAction p (omegaHaarCompletion_scale p r B) (omegaHaarCompletion_scale p s X) U =
        r175BivAction p F r175E12 U) ∧
      (∀ U, r175SimpleAction p (omegaHaarCompletion_scale p r C)
          (omegaHaarCompletion_neg p (omegaHaarCompletion_scale p t Y)) U =
        r175BivAction p F (r175Second (j*k) (j*n) (-(l*k)) (l*n)) U) ∧
      (omegaHaarCompletion_pair p PB PB * omegaHaarCompletion_pair p X X =
          omegaHaarCompletion_pair p PX PX * omegaHaarCompletion_pair p B B →
        ∀ L, r176Generated r175E12 (r175Second (j*k) (j*n) (-(l*k)) (l*n)) L ↔ r175U2Member L) ∧
      (¬ (omegaHaarCompletion_pair p PB PB * omegaHaarCompletion_pair p X X =
          omegaHaarCompletion_pair p PX PX * omegaHaarCompletion_pair p B B) →
        ∀ L, r176Generated r175E12 (r175Second (j*k) (j*n) (-(l*k)) (l*n)) L) := by
  intro w a B X z C Y PB PX
  obtain ⟨F, r, s, t, j, k, l, n, hA, hB, h1, h2⟩ :=
    r176Marked_generated_classification p v c d cs ds es hc hd he hv hm hb hmid hlast hmore
  have hiff := r168Marked_conformalGain_iff p v c d cs ds es hc hd he hv hm hb hmid hlast
  exact ⟨F, r, s, t, j, k, l, n, hA, hB, fun h => h1 (hiff.mp h), fun h => h2 (fun e => h (hiff.mpr e))⟩

end Rootless
end LocalStar
