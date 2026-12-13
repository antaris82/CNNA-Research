import ConsolidatedR82.SqrtOnTreeR
import ConsolidatedR67.HaarCompletenessSandwich

/-! R83C: Kleiner Host-Prüfkandidat. Keine Behauptung eines bereits geprüften Beweises.
Die Fixpunkteigenschaft der bestehenden Scalar.clampR wird aus der Dichte der
rationalen Vergleichspunkte und den vorhandenen Schrankenlemmas abgeleitet.
Die Eindeutigkeit wiederverwendet ausdrücklich r67C_le_of_sq_le. -/

open CSR CRing TField TOField TreeR

namespace LocalStar
namespace Rootless

/-- Im konstruktiven reellen Einheitsintervall ist die vorhandene Abschneidung die Identität. -/
theorem r83C_clamp01_fixed (x : TreeR QStar)
    (hx0 : (𝟘 : TreeR QStar) ≤ x) (hx1 : x ≤ 𝟙) :
    Scalar.clampR (zero_le_one (K := QStar)) x = x := by
  have hp : (𝟘 : QStar) ≤ 𝟙 := zero_le_one (K := QStar)
  apply TreeR.le_antisymm
  · apply TreeR.le_of_not_lt
    intro h
    obtain ⟨q, hxq, hqc⟩ := TreeR.exists_rat_between h
    have hq0 : (𝟘 : QStar) ≤ q := by
      apply TreeR.le_of_ofQ_le
      exact TreeR.le_trans hx0 (TreeR.le_of_lt hxq)
    have hc := Scalar.clampR_le_of hp hq0 (TreeR.le_of_lt hxq)
    exact (TreeR.not_lt_of_le hc) hqc
  · apply TreeR.le_of_not_lt
    intro h
    obtain ⟨q, hcq, hqx⟩ := TreeR.exists_rat_between h
    have hq1 : q ≤ (𝟙 : QStar) := by
      apply TreeR.le_of_ofQ_le
      exact TreeR.le_trans (TreeR.le_of_lt hqx) hx1
    have hc := Scalar.le_clampR_of hp hq1 (TreeR.le_of_lt hqx)
    exact (TreeR.not_lt_of_le hc) hcq

/-- Die R82C-Wurzel erfüllt nun im Einheitsintervall die ungeklammerte Quadratidentität. -/
theorem r83C_sqrt01_square_on_unit (x : TreeR QStar)
    (hx0 : (𝟘 : TreeR QStar) ≤ x) (hx1 : x ≤ 𝟙) :
    r82C_sqrt01R x * r82C_sqrt01R x = x := by
  rw [r82C_sqrt01R_square, r83C_clamp01_fixed x hx0 hx1]

/-- Nichtnegative Quadratwurzeln sind eindeutig; vorhandenes R67C-Quadratvergleichslemma. -/
theorem r83C_nonneg_square_root_unique (s t : TreeR QStar)
    (hs : (𝟘 : TreeR QStar) ≤ s) (ht : (𝟘 : TreeR QStar) ≤ t)
    (heq : s * s = t * t) : s = t := by
  apply TreeR.le_antisymm
  · apply r67C_le_of_sq_le s t ht
    rw [heq]
    exact TreeR.le_refl _
  · apply r67C_le_of_sq_le t s hs
    rw [← heq]
    exact TreeR.le_refl _

/-- Die Wurzel in [0,1] ist die eindeutig bestimmte nichtnegative Lösung. -/
theorem r83C_sqrt01_characterization (x s : TreeR QStar)
    (hx0 : (𝟘 : TreeR QStar) ≤ x) (hx1 : x ≤ 𝟙)
    (hs : (𝟘 : TreeR QStar) ≤ s) (h2 : s * s = x) :
    s = r82C_sqrt01R x := by
  apply r83C_nonneg_square_root_unique s (r82C_sqrt01R x) hs
    (r82C_sqrt01R_nonneg x)
  rw [h2, r83C_sqrt01_square_on_unit x hx0 hx1]

/-! ## R84C – Totale Quadratwurzel `√ : TreeR QStar → TreeR QStar` (Claude)

`r84C_sqrtR x = √(x⁺)` für jedes reelle `x`; für `x ≥ 0` gilt `√x ≥ 0`, `(√x)² = x`, und
`√x` ist die eindeutige nichtnegative Lösung. Skalierung mit einer aus der Darstellung
**berechneten** Schranke `B = |c(μ0)| + 1` und `A = 4^k ≥ B`. Die Vertreterunabhängigkeit
wird **vorzeichenfrei** bewiesen: Für jede Schranke `A ≥ x` ist `(√-Kandidat)² = clamp_[0,A] x`,
und `clamp_[0,A] x` hängt nicht von `A` ab. Keine Auswahl, keine Division auf `TreeR`. -/

section R84Identities
open PolyId
def r84C_X0 : PE := PE.var TreeN.zero
def r84C_X1 : PE := PE.var (TreeN.succ TreeN.zero)
theorem r84C_cS : polyCheck r84C_X0 ((r84C_X0 + -r84C_X1) + r84C_X1) = true := by decide +kernel
theorem r84C_cP : polyCheck ((r84C_X0 * r84C_X0) * (r84C_X1 * r84C_X1))
    ((r84C_X0 * r84C_X1) * (r84C_X0 * r84C_X1)) = true := by decide +kernel
theorem r84C_idS {K : Type} [CRing K] (n m : K) : n = (n + -m) + m :=
  polyCheck_sound (lookup [n, m]) r84C_cS
theorem r84C_idP {K : Type} [CRing K] (a b : K) : (a * a) * (b * b) = (a * b) * (a * b) :=
  polyCheck_sound (lookup [a, b]) r84C_cP
end R84Identities

/-- Rationale Skalierung der Abschneidung: `A·e = 1`, `e > 0` ⇒ `A·clamp₀₁(e q) = clamp_[0,A] q`. -/
theorem r84C_clampQ_scale (A e q : QStar) (he : 𝟘 < e) (hAe : A * e = 𝟙) :
    A * Scalar.clampQ 𝟘 𝟙 (e * q) = Scalar.clampQ 𝟘 A q := by
  have hA : (𝟘 : QStar) < A := by
    intro hA0
    have := mul_le_mul_of_nonneg_right (le_of_lt he) hA0
    rw [zero_mul, hAe] at this
    exact (TOField.zero_lt_one (K := QStar)) this
  cases TOField.le_or_lt q 𝟘 with
  | inl hq =>
    have heq : e * q ≤ 𝟘 := by
      have := mul_le_mul_of_nonneg_left (le_of_lt he) hq
      rw [mul_zero] at this
      exact this
    rw [Scalar.clampQ_of_le heq, mul_zero, Scalar.clampQ_of_le hq]
  | inr hq =>
    have h0 : (𝟘 : QStar) < e * q := mul_pos he hq
    cases TOField.le_or_lt A q with
    | inl hAq =>
      have h1 : (𝟙 : QStar) ≤ e * q := by
        have := mul_le_mul_of_nonneg_left (le_of_lt he) hAq
        rw [mul_comm e A, hAe] at this
        exact this
      rw [Scalar.clampQ_of_ge h0 h1, mul_one, Scalar.clampQ_of_ge hq hAq]
    | inr hqA =>
      have h1 : e * q < (𝟙 : QStar) := by
        intro h1
        apply hqA
        have := mul_le_mul_of_nonneg_left (le_of_lt hA) h1
        rw [mul_one, ← mul_assoc, hAe, one_mul] at this
        exact this
      rw [Scalar.clampQ_of_mid h0 h1, ← mul_assoc, hAe, one_mul, Scalar.clampQ_of_mid hq hqA]

/-- Reelle Form der Skalierung. -/
theorem r84C_scale_clampR (A e : QStar) (he : 𝟘 < e) (hAe : A * e = 𝟙) (hA : 𝟘 ≤ A)
    (x : TreeR QStar) :
    TreeR.ofQ A * Scalar.clampR (zero_le_one (K := QStar)) (TreeR.ofQ e * x) = Scalar.clampR hA x := by
  induction x using ind_mkR with
  | h c =>
    change mkR (mulSeq (constSeq A) (Scalar.clampSeq (zero_le_one (K := QStar)) (mulSeq (constSeq e) c)))
      = mkR (Scalar.clampSeq hA c)
    apply mkR_sound
    apply seqEquiv_of_eq
    intro n
    exact r84C_clampQ_scale A e (c.seq n) he hAe

/-- Für `x ≤ A ≤ A'` hängt `clamp_[0,A] x` nicht von der Schranke ab. -/
theorem r84C_clampR_indep (A A' : QStar) (hA : 𝟘 ≤ A) (hA' : 𝟘 ≤ A') (hAA : A ≤ A')
    (x : TreeR QStar) (hx : x ≤ TreeR.ofQ A) : Scalar.clampR hA x = Scalar.clampR hA' x := by
  apply TreeR.le_antisymm
  · apply TreeR.le_of_not_lt
    intro h
    obtain ⟨q, h1, h2⟩ := TreeR.exists_rat_between h
    have hq0 : (𝟘 : QStar) ≤ q :=
      TreeR.le_of_ofQ_le (TreeR.le_trans (Scalar.ofQ_le_clampR hA' x) (TreeR.le_of_lt h1))
    have hqx := Scalar.lt_of_lt_clampR hA hq0 h2
    have hqA : q ≤ A :=
      TreeR.le_of_ofQ_le (TreeR.le_trans (TreeR.le_of_lt h2) (Scalar.clampR_le_ofQ hA x))
    have hxq := Scalar.lt_of_clampR_lt hA' (TOField.le_trans hqA hAA) h1
    exact TreeR.not_lt_of_le (TreeR.le_of_lt hqx) hxq
  · apply TreeR.le_of_not_lt
    intro h
    obtain ⟨q, h1, h2⟩ := TreeR.exists_rat_between h
    have hq0 : (𝟘 : QStar) ≤ q :=
      TreeR.le_of_ofQ_le (TreeR.le_trans (Scalar.ofQ_le_clampR hA x) (TreeR.le_of_lt h1))
    have hqx := Scalar.lt_of_lt_clampR hA' hq0 h2
    have hqA : q ≤ A :=
      TreeR.le_of_ofQ_le (TreeR.le_trans (TreeR.le_of_lt h2) (Scalar.clampR_le_of hA' hA hx))
    have hxq := Scalar.lt_of_clampR_lt hA hqA h1
    exact TreeR.not_lt_of_le (TreeR.le_of_lt hqx) hxq

/-- Fixpunkt: `0 ≤ x ≤ A` ⇒ `clamp_[0,A] x = x`. -/
theorem r84C_clampR_fixed (A : QStar) (hA : 𝟘 ≤ A) (x : TreeR QStar)
    (hx0 : (𝟘 : TreeR QStar) ≤ x) (hx1 : x ≤ TreeR.ofQ A) : Scalar.clampR hA x = x := by
  apply TreeR.le_antisymm
  · apply TreeR.le_of_not_lt
    intro h
    obtain ⟨q, hxq, hqc⟩ := TreeR.exists_rat_between h
    have hq0 : (𝟘 : QStar) ≤ q :=
      TreeR.le_of_ofQ_le (TreeR.le_trans hx0 (TreeR.le_of_lt hxq))
    have hc := Scalar.clampR_le_of hA hq0 (TreeR.le_of_lt hxq)
    exact (TreeR.not_lt_of_le hc) hqc
  · apply TreeR.le_of_not_lt
    intro h
    obtain ⟨q, hcq, hqx⟩ := TreeR.exists_rat_between h
    have hq1 : q ≤ A :=
      TreeR.le_of_ofQ_le (TreeR.le_trans (TreeR.le_of_lt hqx) hx1)
    have hc := Scalar.le_clampR_of hA hq1 (TreeR.le_of_lt hqx)
    exact (TreeR.not_lt_of_le hc) hcq

/-- Aus der Darstellung berechnete Schranke. -/
def r84C_bound (c : CSeq QStar) : QStar := abs (c.seq (c.mod TreeN.zero)) + 𝟙

theorem r84C_bound_pos (c : CSeq QStar) : (𝟘 : QStar) < r84C_bound c := by
  have h : (𝟙 : QStar) ≤ r84C_bound c := by
    have := add_le_add_right (𝟙 : QStar) (abs_nonneg (c.seq (c.mod TreeN.zero)))
    rw [zero_add] at this
    exact this
  exact lt_of_lt_of_le (zero_lt_one (K := QStar)) h

theorem r84C_le_bound (c : CSeq QStar) : mkR c ≤ TreeR.ofQ (r84C_bound c) := by
  apply rnonneg_mk (c := addSeq (constSeq (r84C_bound c)) (negSeq c))
  apply seqNonneg_of_eventually_nonneg (c.mod TreeN.zero)
  intro n hn
  apply sub_nonneg_of_le
  let m0 := c.mod TreeN.zero
  have habs : abs (c.seq n + -c.seq m0) ≤ 𝟙 := by
    have := c.isMod TreeN.zero n m0 hn (TreeN.le_refl _)
    rw [eps_zero] at this
    exact this
  have h1 : c.seq n + -c.seq m0 ≤ 𝟙 := le_trans (le_abs_self _) habs
  have h2 := add_le_add h1 (le_abs_self (c.seq m0))
  rw [← r84C_idS, add_comm] at h2
  exact h2

/-- Skalierungskonstanten: `T = 2^k`, `E = 4^{-k}`, `A = 4^k`. -/
def r84C_T (k : TreeN) : QStar := TField.inv (eps k)
def r84C_E (k : TreeN) : QStar := eps k * eps k
def r84C_A (k : TreeN) : QStar := r84C_T k * r84C_T k

theorem r84C_E_pos (k : TreeN) : (𝟘 : QStar) < r84C_E k := mul_pos (eps_pos k) (eps_pos k)

theorem r84C_AE (k : TreeN) : r84C_A k * r84C_E k = 𝟙 := by
  unfold r84C_A r84C_E r84C_T
  rw [r84C_idP, inv_mul_cancel' (LocalStar.ne_zero_of_pos (eps_pos k)), mul_one]

theorem r84C_T_ge_one (k : TreeN) : (𝟙 : QStar) ≤ r84C_T k := by
  have := inv_le_inv (eps_pos (K := QStar) k) (eps_le_one k)
  rw [inv_one] at this
  exact this

theorem r84C_A_nonneg (k : TreeN) : (𝟘 : QStar) ≤ r84C_A k := by
  have hT := le_trans (le_of_lt (zero_lt_one (K := QStar))) (r84C_T_ge_one k)
  exact mul_nonneg hT hT

/-- Index der Viererpotenz, aus der Darstellung berechnet. -/
def r84C_k (c : CSeq QStar) : TreeN := epsIndex (TField.inv (r84C_bound c))

theorem r84C_bound_le_A (c : CSeq QStar) : r84C_bound c ≤ r84C_A (r84C_k c) := by
  have hB := r84C_bound_pos c
  have h1 : eps (K := QStar) (r84C_k c) < TField.inv (r84C_bound c) := eps_epsIndex_lt (inv_pos hB)
  have h2 := inv_lt_inv (eps_pos (K := QStar) (r84C_k c)) h1
  rw [inv_inv' (LocalStar.ne_zero_of_pos hB)] at h2
  have hT := r84C_T_ge_one (r84C_k c)
  have hT0 : (𝟘 : QStar) ≤ r84C_T (r84C_k c) := le_trans (le_of_lt (zero_lt_one (K := QStar))) hT
  have h3 : r84C_T (r84C_k c) ≤ r84C_A (r84C_k c) := by
    have := mul_le_mul_of_nonneg_left hT0 hT
    rw [mul_one] at this
    exact this
  exact le_trans (le_of_lt h2) h3

theorem r84C_mk_le_A (c : CSeq QStar) : mkR c ≤ TreeR.ofQ (r84C_A (r84C_k c)) :=
  TreeR.le_trans (r84C_le_bound c) (TreeR.ofQ_le_ofQ (r84C_bound_le_A c))

/-- Nichtnegativität von Produkten in `TreeR`. -/
theorem r84C_mul_nonneg {a b : TreeR QStar} (ha : (𝟘 : TreeR QStar) ≤ a) (hb : (𝟘 : TreeR QStar) ≤ b) :
    (𝟘 : TreeR QStar) ≤ a * b := by
  rw [TreeR.le_def, neg_zero, add_zero] at ha hb ⊢
  exact rnonneg_mul ha hb

/-- Skalierter Wurzelkandidat zur Stufe `k`. -/
def r84C_sqk (k : TreeN) (x : TreeR QStar) : TreeR QStar :=
  TreeR.ofQ (r84C_T k) * r82C_sqrt01R (TreeR.ofQ (r84C_E k) * x)

theorem r84C_sqk_nonneg (k : TreeN) (x : TreeR QStar) : (𝟘 : TreeR QStar) ≤ r84C_sqk k x := by
  have hT : (𝟘 : QStar) ≤ r84C_T k := le_trans (le_of_lt (zero_lt_one (K := QStar))) (r84C_T_ge_one k)
  exact r84C_mul_nonneg (TreeR.ofQ_le_ofQ hT) (r82C_sqrt01R_nonneg _)

/-- **Vorzeichenfrei**: `(sqk k x)² = clamp_[0,4^k] x` für jedes `x`. -/
theorem r84C_sqk_square (k : TreeN) (x : TreeR QStar) :
    r84C_sqk k x * r84C_sqk k x = Scalar.clampR (r84C_A_nonneg k) x := by
  unfold r84C_sqk
  rw [← r84C_idP, r82C_sqrt01R_square, ← TreeR.ofQ_mul]
  exact r84C_scale_clampR (r84C_A k) (r84C_E k) (r84C_E_pos k) (r84C_AE k) (r84C_A_nonneg k) x

/-- Unabhängigkeit von der Stufe, sobald beide Schranken gelten (beliebiges Vorzeichen von x). -/
theorem r84C_sqk_indep (k k' : TreeN) (x : TreeR QStar)
    (h : x ≤ TreeR.ofQ (r84C_A k)) (h' : x ≤ TreeR.ofQ (r84C_A k')) :
    r84C_sqk k x = r84C_sqk k' x := by
  apply r83C_nonneg_square_root_unique _ _ (r84C_sqk_nonneg k x) (r84C_sqk_nonneg k' x)
  rw [r84C_sqk_square, r84C_sqk_square]
  cases TOField.le_total (r84C_A k) (r84C_A k') with
  | inl hle => exact r84C_clampR_indep _ _ _ _ hle x h
  | inr hle => exact (r84C_clampR_indep _ _ _ _ hle x h').symm

/-- **Die totale Quadratwurzel** auf `TreeR QStar`, ohne Vertreterwahl. -/
def r84C_sqrtR : TreeR QStar → TreeR QStar :=
  Quot.lift (fun c => r84C_sqk (r84C_k c) (mkR c)) (fun c d h => by
    have hcd : mkR c = mkR d := mkR_sound h
    show r84C_sqk (r84C_k c) (mkR c) = r84C_sqk (r84C_k d) (mkR d)
    rw [← hcd]
    apply r84C_sqk_indep _ _ _ (r84C_mk_le_A c)
    rw [hcd]
    exact r84C_mk_le_A d)

theorem r84C_sqrtR_mk (c : CSeq QStar) : r84C_sqrtR (mkR c) = r84C_sqk (r84C_k c) (mkR c) := rfl

/-- `√x ≥ 0` für jedes x. -/
theorem r84C_sqrtR_nonneg (x : TreeR QStar) : (𝟘 : TreeR QStar) ≤ r84C_sqrtR x := by
  induction x using ind_mkR with
  | h c => exact r84C_sqk_nonneg _ _

/-- **`(√x)² = x` für `x ≥ 0`.** -/
theorem r84C_sqrtR_square (x : TreeR QStar) (hx : (𝟘 : TreeR QStar) ≤ x) :
    r84C_sqrtR x * r84C_sqrtR x = x := by
  revert hx
  induction x using ind_mkR with
  | h c =>
    intro hx
    rw [r84C_sqrtR_mk, r84C_sqk_square]
    exact r84C_clampR_fixed _ _ _ hx (r84C_mk_le_A c)

/-- **Eindeutigkeit**: jede nichtnegative Lösung von `s² = x` ist `√x`. -/
theorem r84C_sqrtR_unique (x s : TreeR QStar) (hx : (𝟘 : TreeR QStar) ≤ x)
    (hs : (𝟘 : TreeR QStar) ≤ s) (h : s * s = x) : s = r84C_sqrtR x := by
  apply r83C_nonneg_square_root_unique s (r84C_sqrtR x) hs (r84C_sqrtR_nonneg x)
  rw [h, r84C_sqrtR_square x hx]

/-- Verträglichkeit mit der R82C-Wurzel auf [0,1]. -/
theorem r84C_sqrtR_eq_sqrt01 (x : TreeR QStar) (hx0 : (𝟘 : TreeR QStar) ≤ x) (hx1 : x ≤ 𝟙) :
    r84C_sqrtR x = r82C_sqrt01R x :=
  (r83C_sqrt01_characterization x (r84C_sqrtR x) hx0 hx1 (r84C_sqrtR_nonneg x)
    (r84C_sqrtR_square x hx0))

end Rootless
end LocalStar

#print axioms LocalStar.Rootless.r83C_clamp01_fixed
#print axioms LocalStar.Rootless.r83C_sqrt01_square_on_unit
#print axioms LocalStar.Rootless.r83C_nonneg_square_root_unique
#print axioms LocalStar.Rootless.r83C_sqrt01_characterization
#print axioms LocalStar.Rootless.r84C_clampQ_scale
#print axioms LocalStar.Rootless.r84C_clampR_indep
#print axioms LocalStar.Rootless.r84C_le_bound
#print axioms LocalStar.Rootless.r84C_bound_le_A
#print axioms LocalStar.Rootless.r84C_sqk_square
#print axioms LocalStar.Rootless.r84C_sqk_indep
#print axioms LocalStar.Rootless.r84C_sqrtR
#print axioms LocalStar.Rootless.r84C_sqrtR_nonneg
#print axioms LocalStar.Rootless.r84C_sqrtR_square
#print axioms LocalStar.Rootless.r84C_sqrtR_unique
#print axioms LocalStar.Rootless.r84C_sqrtR_eq_sqrt01
