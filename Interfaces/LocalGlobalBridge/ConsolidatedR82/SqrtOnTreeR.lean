import ConsolidatedR81.SqrtBracketHolder
import LocalStar.ScalarStrength

/-! R81D — Falsifizierbare Lean-Kandidaten, NICHT kernelgeprüft.
Verwendet bestehendes Scalar.clampQ aus LocalStar.ScalarStrength; keine zweite Abschneideoperation.
Der erste Abschnitt ist Schritt 1 des Bauplans; der zweite gibt die rationale
Cauchy-Folge samt Quadratidentität (auch r=0) an. Quotientenunabhängigkeit für
beliebige TreeR-Eingaben wird hier ausdrücklich NICHT behauptet. -/

open CSR CRing TField TOField ListOps TreeR
open TreeN (PathLE PathLT succ)

namespace LocalStar
namespace Rootless

/-- Die bereits vorhandene rationale Intervallabschneidung, auf [0,1] spezialisiert. -/
def r81D_clamp01 (q : QStar) : QStar :=
  Scalar.clampQ (𝟘 : QStar) 𝟙 q

/-- Der beschnittene Wert liegt konstruktiv in [0,1]. -/
theorem r81D_clamp01_range (q : QStar) :
    𝟘 ≤ r81D_clamp01 q ∧ r81D_clamp01 q ≤ 𝟙 := by
  have h : (𝟘 : QStar) ≤ 𝟙 := zero_le_one (K := QStar)
  exact ⟨Scalar.clampQ_ge h q, Scalar.clampQ_le h q⟩

/-- Die benötigte 1-Lipschitz-Abschätzung ist bereits Scalar.abs_clampQ_sub. -/
theorem r81D_clamp01_lipschitz (a b : QStar) :
    abs (r81D_clamp01 a + -r81D_clamp01 b) ≤ abs (a + -b) := by
  exact Scalar.abs_clampQ_sub (zero_le_one (K := QStar)) a b

/-- Totale rationale Näherung, einschließlich negativer Argumente nach Abschneidung. -/
def r81D_sqrtApprox (q : QStar) (n : TreeN) : QStar :=
  (r172RootBracket (r81D_clamp01 q) n).1

/-- Hölder-Abschätzung der Funktion q ↦ sqrtApprox(q,n), quadratischer Eingangsmodulus. -/
theorem r81D_sqrtApprox_holder (a b d : QStar) (hd : 𝟘 ≤ d)
    (hab : abs (a + -b) ≤ d * d) (n : TreeN) :
    abs (r81D_sqrtApprox a n + -r81D_sqrtApprox b n) ≤ eps n + d := by
  obtain ⟨ha0,ha1⟩ := r81D_clamp01_range a
  obtain ⟨hb0,hb1⟩ := r81D_clamp01_range b
  exact r81C_bracket_holder (r81D_clamp01 a) (r81D_clamp01 b)
    ha0 ha1 hb0 hb1 d hd
    (le_trans (r81D_clamp01_lipschitz a b) hab) n

/-- Die G632-Fehlerschranke benötigt für 0 ≤ r ≤ 1 keine strikte Positivität. -/
theorem r81D_root_squareError (r : QStar) (h0 : 𝟘 ≤ r) (h1 : r ≤ 𝟙) (n : TreeN) :
    abs ((r172RootBracket r n).1 * (r172RootBracket r n).1 + -r) ≤ eps n + eps n := by
  obtain ⟨hlo,hle,hhi,hsl,hsh,hw⟩ := r81C_bracket_inv r h0 h1 n
  let x := (r172RootBracket r n).1
  let y := (r172RootBracket r n).2
  have hx : 𝟘 ≤ x := le_trans h0 hlo
  have hy : 𝟘 ≤ y := le_trans hx hle
  have hs : 𝟘 ≤ y+x := TOField.zero_le_of_nonneg
    (TOField.nonneg_add _ _ (TOField.nonneg_of_zero_le hy) (TOField.nonneg_of_zero_le hx))
  have hd : (𝟘 : QStar) ≤ y + -x := TOField.zero_le_of_nonneg hle
  have hsum : y+x ≤ 𝟙+𝟙 := add_le_add hhi (le_trans hle hhi)
  have herr : (y+x)*(y + -x) ≤ (𝟙+𝟙)*eps n := mul_le_mul hs hsum hd hw
  rw [omegaQ_diff_squares,right_distrib] at herr
  simp only [one_mul] at herr
  change abs (x*x + -r) ≤ eps n + eps n
  have hpos : (𝟘 : QStar) ≤ r + -(x*x) := TOField.zero_le_of_nonneg hsl
  rw [abs_sub_comm,abs_of_zero_le hpos]
  exact le_trans (add_le_add_right (-(x*x)) hsh) herr

/-- Quadratfehler für alle rationalen Eingaben nach Abschneiden. -/
theorem r81D_sqrtApprox_squareError (q : QStar) (n : TreeN) :
    abs (r81D_sqrtApprox q n * r81D_sqrtApprox q n + -r81D_clamp01 q)
      ≤ eps n + eps n := by
  obtain ⟨h0,h1⟩ := r81D_clamp01_range q
  exact r81D_root_squareError (r81D_clamp01 q) h0 h1 n

/-- Untere Bisektionsschranken wachsen (einschließlich r=0). -/
theorem r81D_root_lo_step (r : QStar) (h0 : 𝟘 ≤ r) (h1 : r ≤ 𝟙) (n : TreeN) :
    (r172RootBracket r n).1 ≤ (r172RootBracket r (succ n)).1 :=
  (r172RootBracketStep_spec r n _ (r81C_bracket_inv r h0 h1 n)).2.1

/-- Obere Bisektionsschranken fallen (einschließlich r=0). -/
theorem r81D_root_hi_step (r : QStar) (h0 : 𝟘 ≤ r) (h1 : r ≤ 𝟙) (n : TreeN) :
    (r172RootBracket r (succ n)).2 ≤ (r172RootBracket r n).2 :=
  (r172RootBracketStep_spec r n _ (r81C_bracket_inv r h0 h1 n)).2.2

/-- Cauchy-Fenster der unteren Bisektionsschranke. -/
theorem r81D_root_window (r : QStar) (h0 : 𝟘 ≤ r) (h1 : r ≤ 𝟙)
    {n m : TreeN} (hnm : PathLE n m) :
    𝟘 ≤ (r172RootBracket r m).1 + -(r172RootBracket r n).1 ∧
    (r172RootBracket r m).1 + -(r172RootBracket r n).1 ≤ eps n := by
  obtain ⟨j,hj⟩ := TreeN.exists_of_le hnm
  rw [hj]
  have hlo := omegaQ_mono_of_step (fun i => (r172RootBracket r i).1)
    (r81D_root_lo_step r h0 h1) n j
  have hneg := omegaQ_mono_of_step (fun i => -(r172RootBracket r i).2)
    (fun i => neg_le_neg (r81D_root_hi_step r h0 h1 i)) n j
  have hhi := neg_le_neg hneg
  rw [neg_neg,neg_neg] at hhi
  have hb := le_trans (r81C_bracket_inv r h0 h1 (n+j)).2.1 hhi
  exact ⟨TOField.zero_le_of_nonneg hlo,
    le_trans (add_le_add_right (-(r172RootBracket r n).1) hb)
      (r81C_bracket_inv r h0 h1 n).2.2.2.2.2⟩

/-- Gleichmäßig reguläre rationale Bisektionsfolge auch für r = 0. -/
theorem r81D_root_regular (r : QStar) (h0 : 𝟘 ≤ r) (h1 : r ≤ 𝟙) :
    IsRegular (fun n => (r172RootBracket r n).1) := by
  intro m n
  cases TreeN.le_or_lt m n with
  | inl hmn =>
    obtain ⟨hzero,hone⟩ := r81D_root_window r h0 h1 hmn
    rw [abs_sub_comm,abs_of_zero_le hzero]
    exact le_trans hone (le_add_of_nonneg_right (eps_nonneg n))
  | inr hnm =>
    obtain ⟨hzero,hone⟩ := r81D_root_window r h0 h1 (TreeN.le_of_lt hnm)
    rw [abs_of_zero_le hzero,add_comm (eps (K := QStar) m)]
    exact le_trans hone (le_add_of_nonneg_right (eps_nonneg m))

/-- Die rationale Bisektionsfolge ist ein explizites CSeq-Datum. -/
def r81D_rootCSeq (r : QStar) (h0 : 𝟘 ≤ r) (h1 : r ≤ 𝟙) : CSeq QStar :=
  ⟨fun n => (r172RootBracket r n).1, succ,
    isModulus_of_isRegular (r81D_root_regular r h0 h1)⟩

/-- Die explizite rationale Wurzel erfüllt die Quadratidentität in TreeR, auch bei r=0. -/
theorem r81D_rootUnit_square (r : QStar) (h0 : 𝟘 ≤ r) (h1 : r ≤ 𝟙) :
    mkR (r81D_rootCSeq r h0 h1) * mkR (r81D_rootCSeq r h0 h1) = TreeR.ofQ r := by
  change mkR (mulSeq (r81D_rootCSeq r h0 h1) (r81D_rootCSeq r h0 h1)) = mkR (constSeq r)
  apply mkR_sound
  intro k
  refine ⟨succ k,?_⟩
  intro n hn
  change abs ((r172RootBracket r n).1*(r172RootBracket r n).1 + -r) ≤ eps k
  exact le_trans (r81D_root_squareError r h0 h1 n) (eps_add_eps_le_of_le hn hn)

-- R81D does NOT assert a total sqrt on TreeR.
-- Pending step 2: representative-independent CSeq-valued lift from TreeR to TreeR.


/-! ## R82C – Schritt 2/3: Wurzel auf `TreeR`, repräsentantenunabhängig (Claude)

`r82C_sqrt01R x = √(clamp₀₁ x)` für **jedes** `x : TreeR QStar`, als `lift1` über den Quotienten.
Konstruktion: regularisierte Darstellung `reg c` (CauchyData), Abtastung an
`idx n = (n+1) + (n+2)`, Bisektion auf Tiefe `n+1`. Die Hölder-Abschätzung R81C liefert
Regularität und Repräsentantenunabhängigkeit; die Quadratfehlerschranke liefert
`(√x)² = clamp₀₁ x`. Keine Auswahl, keine Division, keine neue Abschneidung. -/

section R82Identities
open PolyId
def r82C_X0 : PE := PE.var TreeN.zero
def r82C_X1 : PE := PE.var (TreeN.succ TreeN.zero)
theorem r82C_cR : polyCheck ((r82C_X0 + r82C_X1) + (r82C_X1 + r82C_X0))
    ((r82C_X0 + r82C_X0) + (r82C_X1 + r82C_X1)) = true := by decide +kernel
theorem r82C_idR {K : Type} [CRing K] (x y : K) : (x + y) + (y + x) = (x + x) + (y + y) :=
  polyCheck_sound (lookup [x, y]) r82C_cR
end R82Identities

/-- Abtastindex `idx n = (n+1) + (n+2)`. -/
def r82C_idx (n : TreeN) : TreeN := succ n + succ (succ n)

theorem r82C_succ_mono {n m : TreeN} (h : PathLE n m) : PathLE (succ n) (succ m) :=
  TreeN.succ_le_of_lt (TreeN.lt_succ_of_le h)

theorem r82C_idx_mono {n m : TreeN} (h : PathLE n m) : PathLE (r82C_idx n) (r82C_idx m) :=
  TreeN.le_trans (TreeN.add_le_add_right (succ (succ n)) (r82C_succ_mono h))
    (TreeN.add_le_add_left (succ m) (r82C_succ_mono (r82C_succ_mono h)))

theorem r82C_le_idx (n : TreeN) : PathLE n (r82C_idx n) :=
  TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self n)) (TreeN.le_add (succ n) _)

/-- `2·ε(idx n) = ε(n+1)²`. -/
theorem r82C_eps_idx (n : TreeN) :
    eps (K := QStar) (r82C_idx n) + eps (r82C_idx n) = eps (succ n) * eps (succ n) := by
  unfold r82C_idx
  rw [eps_add, ← left_distrib, eps_succ_add]

/-- Abtastwerte einer regulären Folge liegen für `n ≤ m` im Quadratabstand `ε(n+1)²`. -/
theorem r82C_sample_close (y : TreeN → QStar) (hy : IsRegular y) {n m : TreeN} (h : PathLE n m) :
    abs (y (r82C_idx n) + -y (r82C_idx m)) ≤ eps (succ n) * eps (succ n) := by
  have h1 := hy (r82C_idx n) (r82C_idx m)
  have h2 : eps (K := QStar) (r82C_idx m) ≤ eps (r82C_idx n) := eps_le_eps (r82C_idx_mono h)
  rw [← r82C_eps_idx]
  exact le_trans h1 (add_le_add_left _ h2)

/-- Die Wurzelnäherung einer regulären Folge. -/
def r82C_S (y : TreeN → QStar) (n : TreeN) : QStar :=
  r81D_sqrtApprox (y (r82C_idx n)) (succ n)

theorem r82C_S_close_le (y : TreeN → QStar) (hy : IsRegular y) {n m : TreeN} (h : PathLE n m) :
    abs (r82C_S y n + -r82C_S y m) ≤ eps n + eps m := by
  let a := y (r82C_idx n)
  let b := y (r82C_idx m)
  obtain ⟨ha0, ha1⟩ := r81D_clamp01_range a
  have h1 : abs (r81D_sqrtApprox a (succ n) + -r81D_sqrtApprox a (succ m)) ≤ eps (succ n) + eps (succ m) :=
    r81D_root_regular (r81D_clamp01 a) ha0 ha1 (succ n) (succ m)
  have h2 : abs (r81D_sqrtApprox a (succ m) + -r81D_sqrtApprox b (succ m)) ≤ eps (succ m) + eps (succ n) :=
    r81D_sqrtApprox_holder a b (eps (succ n)) (eps_nonneg _) (r82C_sample_close y hy h) (succ m)
  have h3 := le_trans (abs_sub_le _ (r81D_sqrtApprox a (succ m)) _) (add_le_add h1 h2)
  rw [r82C_idR, eps_succ_add, eps_succ_add] at h3
  exact h3

/-- **Regularität** der Wurzelnäherung. -/
theorem r82C_S_regular (y : TreeN → QStar) (hy : IsRegular y) : IsRegular (r82C_S y) := by
  intro n m
  cases TreeN.le_total n m with
  | inl h => exact r82C_S_close_le y hy h
  | inr h =>
    rw [abs_sub_comm, add_comm (eps (K := QStar) n)]
    exact r82C_S_close_le y hy h

/-- **Repräsentantenunabhängigkeit** in Bishop-Form. -/
theorem r82C_S_resp (y z : TreeN → QStar) (h : ∀ i, abs (y i + -z i) ≤ eps i + eps i) (n : TreeN) :
    abs (r82C_S y n + -r82C_S z n) ≤ eps n + eps n := by
  have hc : abs (y (r82C_idx n) + -z (r82C_idx n)) ≤ eps (succ n) * eps (succ n) := by
    rw [← r82C_eps_idx]; exact h _
  have := r81D_sqrtApprox_holder _ _ (eps (succ n)) (eps_nonneg _) hc (succ n)
  rw [eps_succ_add] at this
  exact le_trans this (le_add_of_nonneg_right (eps_nonneg n))

def r82C_sqrtSeq (c : CSeq QStar) : CSeq QStar :=
  CSeq.ofRegular (r82C_S (reg c)) (r82C_S_regular _ (isRegular_reg c))

theorem r82C_sqrtSeq_resp (c d : CSeq QStar) (h : SeqEquiv c.seq d.seq) :
    SeqEquiv (r82C_sqrtSeq c).seq (r82C_sqrtSeq d).seq :=
  seqEquiv_of_bishop (r82C_S_resp (reg c) (reg d)
    (bishop_of_seqEquiv (isRegular_reg c) (isRegular_reg d) (reg_resp h)))

/-- **Totale Wurzel**: `r82C_sqrt01R x = √(clamp₀₁ x)`, auf Klassen, ohne Vertreterwahl. -/
def r82C_sqrt01R : TreeR QStar → TreeR QStar :=
  lift1 r82C_sqrtSeq r82C_sqrtSeq_resp

theorem r82C_sqrt01R_mk (c : CSeq QStar) : r82C_sqrt01R (mkR c) = mkR (r82C_sqrtSeq c) := rfl

/-- Abschneiden respektiert Cauchy-Äquivalenz von Funktionen. -/
theorem r82C_clamp_resp {s t : TreeN → QStar} (h : SeqEquiv s t) :
    SeqEquiv (fun n => r81D_clamp01 (s n)) (fun n => r81D_clamp01 (t n)) := fun k => by
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => le_trans (r81D_clamp01_lipschitz _ _) (hN n hn)⟩

/-- **Quadratidentität**: `(√x)² = clamp₀₁ x` für alle `x : TreeR QStar`. -/
theorem r82C_sqrt01R_square (x : TreeR QStar) :
    r82C_sqrt01R x * r82C_sqrt01R x = Scalar.clampR (zero_le_one (K := QStar)) x := by
  induction x using ind_mkR with
  | h c =>
    change mkR (mulSeq (r82C_sqrtSeq c) (r82C_sqrtSeq c)) = mkR (Scalar.clampSeq (zero_le_one (K := QStar)) c)
    apply mkR_sound
    have E1 : SeqEquiv (fun n => r82C_S (reg c) n * r82C_S (reg c) n)
        (fun n => r81D_clamp01 (reg c (r82C_idx n))) := by
      apply seqEquiv_of_bishop
      intro n
      have := r81D_sqrtApprox_squareError (reg c (r82C_idx n)) (succ n)
      rw [eps_succ_add] at this
      exact le_trans this (le_add_of_nonneg_right (eps_nonneg n))
    have E2 : SeqEquiv (fun n => reg c (r82C_idx n)) (reg c) := by
      apply seqEquiv_of_bishop
      intro n
      exact le_trans (isRegular_reg c (r82C_idx n) n)
        (add_le_add_right _ (eps_le_eps (r82C_le_idx n)))
    exact seqEquiv_trans E1 (r82C_clamp_resp (seqEquiv_trans E2 (reg_equiv c)))

/-- Die Näherungswerte sind nichtnegativ. -/
theorem r82C_S_nonneg (y : TreeN → QStar) (n : TreeN) : 𝟘 ≤ r82C_S y n := by
  obtain ⟨h0, h1⟩ := r81D_clamp01_range (y (r82C_idx n))
  exact le_trans h0 (r81C_bracket_inv _ h0 h1 (succ n)).1

/-- **Nichtnegativität**: `0 ≤ r82C_sqrt01R x`. -/
theorem r82C_sqrt01R_nonneg (x : TreeR QStar) : (𝟘 : TreeR QStar) ≤ r82C_sqrt01R x := by
  induction x using ind_mkR with
  | h c =>
    exact rnonneg_mk (c := addSeq (r82C_sqrtSeq c) (negSeq (constSeq 𝟘)))
      (seqNonneg_of_eventually_nonneg TreeN.zero
        (fun n _ => sub_nonneg_of_le (r82C_S_nonneg (reg c) n)))

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r81D_rootUnit_square
#print axioms LocalStar.Rootless.r82C_sample_close
#print axioms LocalStar.Rootless.r82C_S_regular
#print axioms LocalStar.Rootless.r82C_S_resp
#print axioms LocalStar.Rootless.r82C_sqrtSeq_resp
#print axioms LocalStar.Rootless.r82C_sqrt01R
#print axioms LocalStar.Rootless.r82C_sqrt01R_square
#print axioms LocalStar.Rootless.r82C_sqrt01R_nonneg
