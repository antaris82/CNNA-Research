import Rootless_Global.G632HaarPositiveRationalSquareRoot
import LocalStar.PolyIdentity

/-! # R81C – Erster Baustein der totalen Wurzel auf `TreeR`: Hölder-Stetigkeit der Bisektion (Claude)

Die Bisektion `r172RootBracket` aus G632 ist bereits für alle `0 ≤ r ≤ 1` gültig (auch `r = 0`);
G632 verlangt nur `0 < r`, weil dort die Positivität der Wurzel mitbewiesen wird.

Hauptsatz: Für `a, b ∈ [0,1]` und `|a - b| ≤ δ²` gilt auf jeder Stufe `n`
`|lo_a(n) - lo_b(n)| ≤ ε_n + δ`. Das ist die rationale Form von `|√a - √b| ≤ √|a - b|`
und liefert den Stetigkeitsmodulus `ε ↦ ε²`, mit dem die Wurzel später auf `TreeR`
fortgesetzt wird. Keine Division, keine Wurzel, keine Auswahl. -/

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

section R81Identities
open PolyId

def r81C_X0 : PE := PE.var TreeN.zero
def r81C_X1 : PE := PE.var (TreeN.succ TreeN.zero)
def r81C_X2 : PE := PE.var (TreeN.succ (TreeN.succ TreeN.zero))

theorem r81C_cA : polyCheck ((r81C_X0 + -r81C_X1 + -r81C_X2) + r81C_X2) (r81C_X0 + -r81C_X1) = true := by
  decide +kernel
theorem r81C_cB : polyCheck (r81C_X0 + -(r81C_X0 + -r81C_X1 + -r81C_X2)) (r81C_X1 + r81C_X2) = true := by
  decide +kernel
theorem r81C_cC : polyCheck (r81C_X0 * r81C_X0 + -((r81C_X0 + -r81C_X1) * (r81C_X0 + -r81C_X1)))
    (r81C_X1 * r81C_X1 + (r81C_X1 + r81C_X1) * (r81C_X0 + -r81C_X1)) = true := by
  decide +kernel
theorem r81C_cD : polyCheck (r81C_X0 * (r81C_X0 + -r81C_X1)) (r81C_X0 * r81C_X0 + -(r81C_X0 * r81C_X1)) = true := by
  decide +kernel
theorem r81C_cE : polyCheck ((r81C_X0 + -r81C_X1) + r81C_X1) r81C_X0 = true := by
  decide +kernel
theorem r81C_cF : polyCheck (-(r81C_X1 + -r81C_X0)) (r81C_X0 + -r81C_X1) = true := by
  decide +kernel

theorem r81C_idA {K : Type} [CRing K] (x y e : K) : (x + -y + -e) + e = x + -y :=
  polyCheck_sound (lookup [x, y, e]) r81C_cA
theorem r81C_idB {K : Type} [CRing K] (x y e : K) : x + -(x + -y + -e) = y + e :=
  polyCheck_sound (lookup [x, y, e]) r81C_cB
theorem r81C_idC {K : Type} [CRing K] (x t : K) :
    x * x + -((x + -t) * (x + -t)) = t * t + (t + t) * (x + -t) :=
  polyCheck_sound (lookup [x, t]) r81C_cC
theorem r81C_idD {K : Type} [CRing K] (t d : K) : t * (t + -d) = t * t + -(t * d) :=
  polyCheck_sound (lookup [t, d]) r81C_cD
theorem r81C_idE {K : Type} [CRing K] (h y : K) : (h + -y) + y = h :=
  polyCheck_sound (lookup [h, y]) r81C_cE
theorem r81C_idF {K : Type} [CRing K] (x y : K) : -(y + -x) = x + -y :=
  polyCheck_sound (lookup [x, y]) r81C_cF

end R81Identities

/-- Die G632-Bisektion ist für alle `0 ≤ r ≤ 1` gültig, einschließlich `r = 0`. -/
theorem r81C_bracket_inv (r : QStar) (h0 : 𝟘 ≤ r) (h1 : r ≤ 𝟙) :
    ∀ n : TreeN, r172RootBracketInv r n (r172RootBracket r n)
  | [] => by
    have hsq := mul_le_mul_of_nonneg_left h0 h1
    rw [mul_one] at hsq
    have hw := add_le_add_left (𝟙 : QStar) (neg_le_neg h0)
    rw [neg_zero,add_zero] at hw
    change r ≤ r ∧ r ≤ 𝟙 ∧ (𝟙 : QStar) ≤ 𝟙 ∧ r*r ≤ r ∧ r ≤ 𝟙*𝟙 ∧ 𝟙 + -r ≤ eps TreeN.zero
    exact ⟨le_refl _,h1,le_refl _,hsq,by rw [one_mul]; exact h1,by rw [eps_zero]; exact hw⟩
  | _ :: n => (r172RootBracketStep_spec r n _ (r81C_bracket_inv r h0 h1 n)).1

/-- Quadratlücke: `h ≤ x - t`, `b ≤ h²`, `x² ≤ a`, `0 ≤ h`, `0 ≤ t` ⇒ `t² ≤ a - b`. -/
theorem r81C_gap_sq (a b x h t : QStar) (hh : 𝟘 ≤ h) (hht : h ≤ x + -t)
    (hb : b ≤ h * h) (ha : x * x ≤ a) (ht : 𝟘 ≤ t) : t * t ≤ a + -b := by
  have hsq : h * h ≤ (x + -t) * (x + -t) := mul_le_mul hh hht hh hht
  have hxt : (𝟘 : QStar) ≤ x + -t := le_trans hh hht
  have hdiff : x * x + -((x + -t) * (x + -t)) ≤ a + -b :=
    add_le_add ha (neg_le_neg (le_trans hb hsq))
  rw [r81C_idC] at hdiff
  have htt : (𝟘 : QStar) ≤ t + t := by
    have := add_le_add ht ht
    rw [zero_add] at this
    exact this
  have hpos : t * t ≤ t * t + (t + t) * (x + -t) := by
    have := add_le_add_left (t * t) (mul_nonneg htt hxt)
    rw [add_zero] at this
    exact this
  exact le_trans hpos hdiff

/-- Aus `δ < t`, `0 ≤ δ` und `t² ≤ δ²` folgt ein Widerspruch. -/
theorem r81C_sq_contra (t d : QStar) (hd : 𝟘 ≤ d) (hlt : d < t) (hsq : t * t ≤ d * d) : False := by
  have ht : (𝟘 : QStar) < t := lt_of_le_of_lt hd hlt
  have hdt : d * d ≤ t * d := by
    rw [mul_comm t d]
    exact mul_le_mul_of_nonneg_left hd (le_of_lt hlt)
  have hpos : (𝟘 : QStar) < t + -d := by
    intro hle
    apply hlt
    have := add_le_add_right d hle
    rw [r81C_idE, zero_add] at this
    exact this
  have hprod := mul_pos ht hpos
  apply hprod
  rw [r81C_idD]
  have := add_le_add_right (-(t * d)) (le_trans hsq hdt)
  rw [add_neg_cancel] at this
  exact this

/-- Einseitige Hölder-Abschätzung der Bisektion. -/
theorem r81C_bracket_holder_le (a b : QStar) (ha0 : 𝟘 ≤ a) (ha1 : a ≤ 𝟙)
    (hb0 : 𝟘 ≤ b) (hb1 : b ≤ 𝟙) (d : QStar) (hd : 𝟘 ≤ d) (hab : a + -b ≤ d * d) (n : TreeN) :
    (r172RootBracket a n).1 + -(r172RootBracket b n).1 ≤ eps n + d := by
  obtain ⟨hlo_a, _, _, hsl_a, _, _⟩ := r81C_bracket_inv a ha0 ha1 n
  obtain ⟨hlo_b, hle_b, _, _, hsh_b, hw_b⟩ := r81C_bracket_inv b hb0 hb1 n
  let x := (r172RootBracket a n).1
  let y := (r172RootBracket b n).1
  let h := (r172RootBracket b n).2
  let e := eps (K := QStar) n
  change x + -y ≤ e + d
  cases le_or_lt (x + -y + -e) d with
  | inl hle =>
    have := add_le_add_right e hle
    rw [r81C_idA, add_comm d e] at this
    exact this
  | inr hlt =>
    exfalso
    let t := x + -y + -e
    have ht : (𝟘 : QStar) ≤ t := le_trans hd (le_of_lt hlt)
    have hh : (𝟘 : QStar) ≤ h := le_trans hb0 (le_trans hlo_b hle_b)
    have hhy : h ≤ y + e := by
      have := add_le_add_right y hw_b
      rw [r81C_idE, add_comm e y] at this
      exact this
    have hht : h ≤ x + -t := by
      change h ≤ x + -(x + -y + -e)
      rw [r81C_idB]
      exact hhy
    have hgap := r81C_gap_sq a b x h t hh hht hsh_b hsl_a ht
    exact r81C_sq_contra t d hd hlt (le_trans hgap hab)

/-- **Hölder-Stetigkeit der Bisektion**: `|a - b| ≤ δ²` ⇒ `|lo_a(n) - lo_b(n)| ≤ ε_n + δ`. -/
theorem r81C_bracket_holder (a b : QStar) (ha0 : 𝟘 ≤ a) (ha1 : a ≤ 𝟙)
    (hb0 : 𝟘 ≤ b) (hb1 : b ≤ 𝟙) (d : QStar) (hd : 𝟘 ≤ d) (hab : abs (a + -b) ≤ d * d) (n : TreeN) :
    abs ((r172RootBracket a n).1 + -(r172RootBracket b n).1) ≤ eps n + d := by
  have h1 := r81C_bracket_holder_le a b ha0 ha1 hb0 hb1 d hd (le_of_abs_le hab) n
  have hba : b + -a ≤ d * d := by
    rw [abs_sub_comm] at hab
    exact le_of_abs_le hab
  have h2 := r81C_bracket_holder_le b a hb0 hb1 ha0 ha1 d hd hba n
  apply abs_le_of _ h1
  have := neg_le_neg h2
  rw [r81C_idF] at this
  exact this

#print axioms LocalStar.Rootless.r81C_bracket_inv
#print axioms LocalStar.Rootless.r81C_gap_sq
#print axioms LocalStar.Rootless.r81C_sq_contra
#print axioms LocalStar.Rootless.r81C_bracket_holder_le
#print axioms LocalStar.Rootless.r81C_bracket_holder

end Rootless
end LocalStar
