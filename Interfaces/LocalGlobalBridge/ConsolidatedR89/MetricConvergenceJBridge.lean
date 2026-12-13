import ConsolidatedR87.MetricComplexRoot
import ConsolidatedR78.BishopProjectiveClosure
import Rootless_Global.G571HaarComplexSpectralFiber
import Rootless_Global.G567HaarSkewOperatorBracket

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar
namespace Rootless

/-! R88 Forschungsbeweis – kandidatisch, NICHT kernelgeprüft.
Die geklärte, kleinste Brücke ist punktweise und erfordert keine neue Vollständigkeit.
Die dyadische Folgerung benutzt eps_add und TreeR.ofQ_mul. -/

/-- Punktweise Energietoleranz ⇔ normmetrische Toleranz zum Quadrat (δ ≥ 0). -/
theorem r88C_metric_sq_threshold (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) (δ : TreeR QStar)
    (hδ : (𝟘 : TreeR QStar) ≤ δ) :
    r86C_haarDist p A B ≤ δ ↔ r73HaarSqDist p A B ≤ δ * δ := by
  constructor
  · intro h
    rw [← r86C_haarDist_square p A B]
    have hsum : (𝟘 : TreeR QStar) ≤ δ + r86C_haarDist p A B := by
      have := TreeR.add_le_add hδ (r86C_haarDist_nonneg p A B)
      rw [add_zero] at this
      exact this
    have hp := r84C_mul_nonneg hsum (r87C_nonneg_of_le h)
    rw [r87C_idDiff, TreeR.le_def, neg_zero, add_zero] at hp
    rw [TreeR.le_def]
    exact hp
  · intro h
    apply r67C_le_of_sq_le _ _ hδ
    rw [r86C_haarDist_square p A B]
    exact h

/-- Exakter dyadischer Schwellwertvergleich, ohne Wurzelapproximation. -/
theorem r88C_metric_dyadic_threshold (p : OmegaNode TreeN.zero)
    (A B : OmegaHaarNamedEnergyCompletion p) (k : TreeN) :
    r86C_haarDist p A B ≤ TreeR.ofQ (eps (K := QStar) k) ↔
    r73HaarSqDist p A B ≤ TreeR.ofQ (eps (K := QStar) (k + k)) := by
  have h := r88C_metric_sq_threshold p A B (TreeR.ofQ (eps (K := QStar) k))
    (TreeR.ofQ_le_ofQ (eps_nonneg k))
  rw [eps_add, TreeR.ofQ_mul]
  exact h


/-! ## R89C – Konvergenz in der Normmetrik und J-Modenbrücke (Claude)

Teil A (Träger G546): Normmetrik-Konvergenz ⇔ R73-Energiekonvergenz; Cauchy mit Modulus in
beiden Formen mit expliziter Umindizierung; Bishop-Vollständigkeit (R78) in Metrikform.
Teil B (Träger G546, **nur** auf einem Vektor `U` mit den G571-Modenvoraussetzungen):
`W_{s,t} = s·I + t·J` erfüllt `W(W U) = (s²−t²)·U + (ts+st)·J U`; mit R87C folgt
`W_{S(z)}(W_{S(z)} U) = a·U + |b|·J U`. Keine globale komplexe Struktur (G708 unberührt). -/

/-! ### Teil A -/

/-- **Konvergenz-Äquivalenz** (H-B17): R73-Energiekonvergenz ⇔ Konvergenz in der Normmetrik. -/
theorem r89C_converges_iff_metric (p : OmegaNode TreeN.zero)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p) (L : OmegaHaarNamedEnergyCompletion p) :
    OmegaHaarCompletionConverges p A L ↔
      ∀ k : TreeN, ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
        r86C_haarDist p L (A n) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  rw [r73_haarConverges_iff_sqDist]
  constructor
  · intro h k
    obtain ⟨N, hN⟩ := h (k + k)
    exact ⟨N, fun n hn => (r88C_metric_dyadic_threshold p L (A n) k).mpr (hN n hn)⟩
  · intro h k
    obtain ⟨N, hN⟩ := h k
    exact ⟨N, fun n hn => TreeR.le_trans ((r88C_metric_dyadic_threshold p L (A n) k).mp (hN n hn))
      (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_add k k)))⟩

/-- Metrischer Cauchy-Modulus ⇒ R73-Energie-Cauchy mit demselben Modulus. -/
theorem r89C_cauchy_of_metric (p : OmegaNode TreeN.zero)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p) (ν : TreeN → TreeN)
    (h : ∀ k n m, TreeN.PathLE (ν k) n → TreeN.PathLE (ν k) m →
      r86C_haarDist p (A n) (A m) ≤ TreeR.ofQ (eps (K := QStar) k)) :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) ν :=
  (r73_haarCauchy_iff_sqDist p A ν).mpr (fun k n m hn hm =>
    TreeR.le_trans ((r88C_metric_dyadic_threshold p (A n) (A m) k).mp (h k n m hn hm))
      (TreeR.ofQ_le_ofQ (eps_le_eps (TreeN.le_add k k))))

/-- R73-Energie-Cauchy mit Modulus μ ⇒ metrischer Cauchy-Modulus `k ↦ μ(k+k)`. -/
theorem r89C_metric_of_cauchy (p : OmegaNode TreeN.zero)
    (A : TreeN → OmegaHaarNamedEnergyCompletion p) (μ : TreeN → TreeN)
    (h : OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (A n)) μ) :
    ∀ k n m, TreeN.PathLE (μ (k + k)) n → TreeN.PathLE (μ (k + k)) m →
      r86C_haarDist p (A n) (A m) ≤ TreeR.ofQ (eps (K := QStar) k) :=
  fun k n m hn hm => (r88C_metric_dyadic_threshold p (A n) (A m) k).mpr
    ((r73_haarCauchy_iff_sqDist p A μ).mp h (k + k) n m hn hm)

/-- **Bishop-Vollständigkeit in Metrikform** (R78-Rahmen): metrische Cauchy-Folgen mit
benannten Vertretern und Modulus konvergieren in der Normmetrik. -/
theorem r89C_metric_complete_withRepresentatives (p : OmegaNode TreeN.zero)
    (B : TreeN → OmegaHaarNamedEnergyCauchy p) (ν : TreeN → TreeN)
    (h : ∀ k n m, TreeN.PathLE (ν k) n → TreeN.PathLE (ν k) m →
      r86C_haarDist p (omegaHaarNamedEnergy_class p (B n)) (omegaHaarNamedEnergy_class p (B m))
        ≤ TreeR.ofQ (eps (K := QStar) k)) :
    ∃ L : OmegaHaarNamedEnergyCompletion p, ∀ k : TreeN, ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n →
      r86C_haarDist p L (omegaHaarNamedEnergy_class p (B n)) ≤ TreeR.ofQ (eps (K := QStar) k) := by
  obtain ⟨L, hL⟩ := r78C_haarComplete_withRepresentatives p B ν
    (r89C_cauchy_of_metric p (fun n => omegaHaarNamedEnergy_class p (B n)) ν h)
  exact ⟨L, (r89C_converges_iff_metric p _ L).mp hL⟩

/-! ### Teil B -/

section R89Identities
open PolyId
def r89C_S : PE := PE.var TreeN.zero
def r89C_T : PE := PE.var (TreeN.succ TreeN.zero)
def r89C_Xv : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
def r89C_Yv : PE := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
theorem r89C_cW : polyCheck (r89C_S * (r89C_S * r89C_Xv + r89C_T * r89C_Yv) +
      r89C_T * (r89C_S * r89C_Yv + r89C_T * -r89C_Xv))
    ((r89C_S * r89C_S + -(r89C_T * r89C_T)) * r89C_Xv + (r89C_T * r89C_S + r89C_S * r89C_T) * r89C_Yv) = true := by
  decide +kernel
theorem r89C_idW {K : Type} [CRing K] (s t x y : K) :
    s * (s * x + t * y) + t * (s * y + t * -x) =
      (s * s + -(t * t)) * x + (t * s + s * t) * y :=
  polyCheck_sound (lookup [s, t, x, y]) r89C_cW
end R89Identities

/-- `W_{s,t} X = s·X + t·J X` mit dem G571-Operator `J`. -/
def r89C_W (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex) (r s t : TreeR QStar)
    (X : OmegaHaarNamedEnergyCompletion p) : OmegaHaarNamedEnergyCompletion p :=
  omegaHaarCompletion_add p (omegaHaarCompletion_scale p s X)
    (omegaHaarCompletion_scale p t (omegaHaarSpectralComplex p a d r X))

/-- **Modenbrücke**: auf einer G571-Mode gilt `W(W U) = (s²−t²)·U + (ts+st)·J U`. -/
theorem r89C_W_square (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r * r) * ((𝟙 + -l) * l) = 𝟙) (s t : TreeR QStar) :
    r89C_W p a d r s t (r89C_W p a d r s t U) =
      omegaHaarCompletion_add p (omegaHaarCompletion_scale p (s * s + -(t * t)) U)
        (omegaHaarCompletion_scale p (t * s + s * t) (omegaHaarSpectralComplex p a d r U)) := by
  have hJ := omegaHaarSpectralComplex_skew p a d r
  have hJJ := omegaHaarSpectralComplex_square p a d r l U h hr
  have hJW : omegaHaarSpectralComplex p a d r (r89C_W p a d r s t U) =
      omegaHaarCompletion_add p (omegaHaarCompletion_scale p s (omegaHaarSpectralComplex p a d r U))
        (omegaHaarCompletion_scale p t (omegaHaarCompletion_neg p U)) := by
    unfold r89C_W
    rw [omegaHaarSkewOperator_add p _ hJ, omegaHaarSkewOperator_scale p _ hJ,
      omegaHaarSkewOperator_scale p _ hJ, hJJ]
  apply omegaHaarCompletion_pair_ext p
  intro C
  have e1 : r89C_W p a d r s t (r89C_W p a d r s t U) =
      omegaHaarCompletion_add p (omegaHaarCompletion_scale p s (r89C_W p a d r s t U))
        (omegaHaarCompletion_scale p t (omegaHaarSpectralComplex p a d r (r89C_W p a d r s t U))) := rfl
  rw [e1, hJW]
  unfold r89C_W
  rw [omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_neg_right,
    omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right]
  exact r89C_idW _ _ _ _

/-- **Verbindung zur komplexen Hauptwurzel**: auf einer G571-Mode gilt mit `(u,v) = S(z)`
`W_{u,v}(W_{u,v} U) = a·U + |b|·J U`. -/
theorem r89C_W_upperRoot (p : OmegaNode TreeN.zero) (a d : OmegaHaarAnchorIndex)
    (r l : TreeR QStar) (U : OmegaHaarNamedEnergyCompletion p)
    (h : OmegaHaarAngleMode p a d l U) (hr : (r * r) * ((𝟙 + -l) * l) = 𝟙) (z : r173RotationCoord) :
    r89C_W p a d r (r86D_upperCandidate z).1 (r86D_upperCandidate z).2
        (r89C_W p a d r (r86D_upperCandidate z).1 (r86D_upperCandidate z).2 U) =
      omegaHaarCompletion_add p (omegaHaarCompletion_scale p z.1 U)
        (omegaHaarCompletion_scale p (SComplex.absR z.2) (omegaHaarSpectralComplex p a d r U)) := by
  rw [r89C_W_square p a d r l U h hr]
  have hu := r87C_upper_square z
  have h1 : (r86D_upperCandidate z).1 * (r86D_upperCandidate z).1 +
      -((r86D_upperCandidate z).2 * (r86D_upperCandidate z).2) = z.1 := congrArg Prod.fst hu
  have h2 : (r86D_upperCandidate z).2 * (r86D_upperCandidate z).1 +
      (r86D_upperCandidate z).1 * (r86D_upperCandidate z).2 = SComplex.absR z.2 := congrArg Prod.snd hu
  rw [h1, h2]

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r88C_metric_sq_threshold
#print axioms LocalStar.Rootless.r88C_metric_dyadic_threshold
#print axioms LocalStar.Rootless.r89C_converges_iff_metric
#print axioms LocalStar.Rootless.r89C_cauchy_of_metric
#print axioms LocalStar.Rootless.r89C_metric_of_cauchy
#print axioms LocalStar.Rootless.r89C_metric_complete_withRepresentatives
#print axioms LocalStar.Rootless.r89C_W_square
#print axioms LocalStar.Rootless.r89C_W_upperRoot
