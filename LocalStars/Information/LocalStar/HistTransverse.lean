module

public import LocalStar.QuaternionLie
public import LocalStar.ZornDerivationCompleteness

@[expose] public section

/-!
# Task 38, Phase A — the actual historical response operators in the transverse Lie algebra

Carrier: the transverse space `TT = {x : CV four | Σ x = 0}` with the coordinate pairing `gT`
(Gram `I + J` in the basis `fT`), its `QStar`-linear endomorphisms `LinT` and the skew-adjoint ones
`SkewT` (`so(TT, gT)`).  Arity `b = four` is fixed throughout.

* `histT i j := ttT (histJ i j)` for the **actual** two-birth history commutator
  `histJ i j = comp [R_{i,j}, R_i]` (unweighted primitive responses `respR`; no free skew operators).
  It is skew (`histT_skew`) and trace-free (`histT_traceZero`).
* **Bridge** (`histT_eq_adQ`): `histJ i j = 1_{i,j} ∧ 1_i` (`histJ_cwedge`), the transverse block of a
  wedge only sees the projected vectors (`ttT_cwedge_projS`), hence
  `H(i,j) = adQ 1 (projS e_i × projS(e_i + e_j))` at the fixed orientation `σ = +1`.
* **Explicit vectors** (orthonormal coordinates `pc`): `x₁₂ = (−½, ½, 0)`, `x₁₃ = (0, −½, ½)`,
  `x₂₃ = (−½, 0, −½)`, `x₁₄ = (½, 0, −½)`, `x₂₄ = (0, ½, ½)`, `x₃₄ = (−½, −½, 0)`
  (`histT_q12` … `histT_q34`).
* **Controls**: `H(j,i) = −H(i,j)` for `i ≠ j` (`histT_opposite`, from the actual history orientation
  `histJ_opposite`); `H(i,i) = 0` (`histT_self`); exact vanishing table `H(i,j) = 0 ↔ i = j`
  (`histT_eq_zero_iff`).  No individual off-diagonal history vanishes.
* **Basis**: `H(q1,q2), H(q1,q3), H(q2,q3)` span `so(TT, gT)` with the explicit inverse
  `a = −p₁ + p₂ + p₃`, `b = −p₁ − p₂ + p₃`, `c = −p₁ − p₂ − p₃` (`p = pc (vecOf 1 S)`, `hist_span`),
  the coordinates are unique (`hist_coeff_unique`, `hist_basis`) and the triple is independent
  (`hist_independent`).  The choice of triple is basis-dependent: e.g. `H(q1,q2) + H(q1,q3) + H(q1,q4) = 0`
  (`histT_q14_hcomb`).
* **Image equality** (`histSpan_iff`): `HistSpan S ↔ SkewT S`, where `HistSpan` is the inductive
  `QStar`-span of all sixteen `H(i,j)`; this is kept separate from the image of *all* skew child
  operators (`Quat.ttT_image_eq_skew`).
* **Concrete matrices** in the `fT` basis (`mat_histT_q12`, `mat_histT_q13`, `mat_histT_q23`):
  `H(q1,q2) = ¼[[−2,−3,−3],[2,1,1],[2,1,1]]`, `H(q1,q3) = ¼[[1,2,1],[−3,−2,−3],[1,2,1]]`,
  `H(q2,q3) = ¼[[−1,−3,0],[3,1,0],[−1,1,0]]`.
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace HistLie

open Zorn Quat PolyId

/-! ## Phase A — the actual historical transverse operators -/

/-- `H(i,j) = ttT (histJ i j)`. -/
def histT (i j : Child four) : LinT := ttT (histJ i j)

theorem histT_skew (i j : Child four) : SkewT (histT i j) := ttT_skew (histJ_skew i j)

theorem histT_traceZero (i j : Child four) : TraceZero (histT i j) := trace_zero_of_skew (histT_skew i j)

theorem histJ_cwedge (i j : Child four) : histJ i j = cwedge (ind1 (pairSel i j)) (ind1 (single i)) :=
  comp_RR_eq (single i) (pairSel i j)

/-- The transverse projection `projS p` of a child vector, as an element of `TT`. -/
def tP (p : CV four) : TT := ⟨projS p, projS_inS lt04' p⟩

theorem dot_projS_inS (p : CV four) (x : TT) : dot (projS p) x.1 = dot p x.1 := by
  rw [dot_comm, dot_inS_projS x.2, dot_comm]

theorem ttT_cwedge_projS (p q : CV four) : ttT (cwedge p q) = ttT (cwedge (tP p).1 (tP q).1) := by
  apply LinT_ext
  intro x
  apply Subtype.ext
  show projS (cact (cwedge p q) (projS x.1)) = projS (cact (cwedge (projS p) (projS q)) (projS x.1))
  rw [projS_of_inS lt04' x.2]
  have e1 : cact (cwedge p q) x.1 = addV (smul (dot q x.1) p) (smul (-dot p x.1) q) :=
    funext fun i => by
      rw [cact_cwedge]
      show _ = dot q x.1 * p i + -dot p x.1 * q i
      rw [neg_mul, mul_comm (p i), mul_comm (q i)]
  have e2 : cact (cwedge (projS p) (projS q)) x.1 =
      addV (smul (dot q x.1) (projS p)) (smul (-dot p x.1) (projS q)) :=
    funext fun i => by
      rw [cact_cwedge, dot_projS_inS q x, dot_projS_inS p x]
      show _ = dot q x.1 * projS p i + -dot p x.1 * projS q i
      rw [neg_mul, mul_comm (projS p i), mul_comm (projS q i)]
  rw [e1, e2, projS_addV, projS_addV, projS_smul, projS_smul, projS_smul, projS_smul,
    projS_idem lt04', projS_idem lt04']

/-- **Bridge**: `H(i,j) = adQ 1 (projS e_i × projS(e_i + e_j))`. -/
theorem histT_eq_adQ (i j : Child four) :
    histT i j = adQ 𝟙 (crossO 𝟙 (tP (ind1 (single i))) (tP (ind1 (pairSel i j)))) := by
  unfold histT
  rw [histJ_cwedge, ttT_cwedge_projS]
  exact ttT_cwedge_adQ one_sq (tP _) (tP _)

/-! ### Orthonormal coordinates of projected child vectors -/

/-- Generic linear form `h · ((v₁+v₂+v₃) a₁ + (−v₁−v₂+v₃) a₂ + (v₁−v₂−v₃) a₃ + (−v₁+v₂−v₃) a₄)`. -/
def lin4 {α : Type} [Add α] [Mul α] [Neg α] (h v1 v2 v3 a1 a2 a3 a4 : α) : α :=
  h * ((v1 + v2 + v3) * a1 + (-v1 + -v2 + v3) * a2 + (v1 + -v2 + -v3) * a3 + (-v1 + v2 + -v3) * a4)

def hlH : PE := vv i0

theorem c_dot_ofP : polyCheck
    (PE.zero + -(vv i0 * (-vv i1 + -vv i2 + vv i3) + vv i0 * (vv i1 + -vv i2 + -vv i3) +
        vv i0 * (-vv i1 + vv i2 + -vv i3)) * vv i4 +
      vv i0 * (-vv i1 + -vv i2 + vv i3) * vv i5 + vv i0 * (vv i1 + -vv i2 + -vv i3) * vv i6 +
      vv i0 * (-vv i1 + vv i2 + -vv i3) * vv i7)
    (lin4 (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7)) = true := by decide +kernel

/-- The coordinate pairing of `ofP v₁ v₂ v₃` with an arbitrary child vector. -/
theorem dot_ofP (v1 v2 v3 : QStar) (p : CV four) :
    dot (ofP v1 v2 v3).1 p = lin4 h2 v1 v2 v3 (p q1) (p q2) (p q3) (p q4) := by
  rw [dot4, TT_q1]
  show 𝟘 + -(cx (ofP v1 v2 v3) t3a + cx (ofP v1 v2 v3) t3b + cx (ofP v1 v2 v3) t3c) * p q1 +
    cx (ofP v1 v2 v3) t3a * p q2 + cx (ofP v1 v2 v3) t3b * p q3 + cx (ofP v1 v2 v3) t3c * p q4 = _
  unfold ofP
  rw [cx_mkT_a, cx_mkT_b, cx_mkT_c]
  exact polyCheck_sound (lookup [h2, v1, v2, v3, p q1, p q2, p q3, p q4]) c_dot_ofP

theorem pc1_tP (p : CV four) : pc1 (tP p) = lin4 h2 𝟙 𝟘 𝟘 (p q1) (p q2) (p q3) (p q4) := by
  rw [(pc_gT _).1]
  show dot (projS p) u1.1 = _
  rw [dot_projS_inS p u1, dot_comm]
  exact dot_ofP 𝟙 𝟘 𝟘 p

theorem pc2_tP (p : CV four) : pc2 (tP p) = lin4 h2 𝟘 𝟙 𝟘 (p q1) (p q2) (p q3) (p q4) := by
  rw [(pc_gT _).2.1]
  show dot (projS p) u2.1 = _
  rw [dot_projS_inS p u2, dot_comm]
  exact dot_ofP 𝟘 𝟙 𝟘 p

theorem pc3_tP (p : CV four) : pc3 (tP p) = lin4 h2 𝟘 𝟘 𝟙 (p q1) (p q2) (p q3) (p q4) := by
  rw [(pc_gT _).2.2]
  show dot (projS p) u3.1 = _
  rw [dot_projS_inS p u3, dot_comm]
  exact dot_ofP 𝟘 𝟘 𝟙 p

/-! ### The three historical vectors -/

/-- `x₁₂`, `x₁₃`, `x₂₃` in orthonormal coordinates: `(−½, ½, 0)`, `(0, −½, ½)`, `(−½, 0, −½)`. -/
def x12 : TT := ofP (-h2) h2 𝟘
def x13 : TT := ofP 𝟘 (-h2) h2
def x23 : TT := ofP (-h2) 𝟘 (-h2)

/-- Certificate shape: the `pc_k` coordinate of `crossO 1 (tP A) (tP B)` (with `A`, `B` given by
their four child values) equals `(h + h) · t`. -/
def crG1 (o z a1 a2 a3 a4 b1 b2 b3 b4 : PE) : PE :=
  (-o) * crs (lin4 hlH z o z a1 a2 a3 a4) (lin4 hlH z z o a1 a2 a3 a4)
    (lin4 hlH z o z b1 b2 b3 b4) (lin4 hlH z z o b1 b2 b3 b4)
def crG2 (o z a1 a2 a3 a4 b1 b2 b3 b4 : PE) : PE :=
  (-o) * crs (lin4 hlH z z o a1 a2 a3 a4) (lin4 hlH o z z a1 a2 a3 a4)
    (lin4 hlH z z o b1 b2 b3 b4) (lin4 hlH o z z b1 b2 b3 b4)
def crG3 (o z a1 a2 a3 a4 b1 b2 b3 b4 : PE) : PE :=
  (-o) * crs (lin4 hlH o z z a1 a2 a3 a4) (lin4 hlH z o z a1 a2 a3 a4)
    (lin4 hlH o z z b1 b2 b3 b4) (lin4 hlH z o z b1 b2 b3 b4)

theorem pc1_cross_tP (A B : CV four) : pc1 (crossO 𝟙 (tP A) (tP B)) =
    (-𝟙) * crs (lin4 h2 𝟘 𝟙 𝟘 (A q1) (A q2) (A q3) (A q4)) (lin4 h2 𝟘 𝟘 𝟙 (A q1) (A q2) (A q3) (A q4))
      (lin4 h2 𝟘 𝟙 𝟘 (B q1) (B q2) (B q3) (B q4)) (lin4 h2 𝟘 𝟘 𝟙 (B q1) (B q2) (B q3) (B q4)) := by
  rw [pc1_crossO, pc2_tP, pc3_tP, pc2_tP, pc3_tP]

theorem pc2_cross_tP (A B : CV four) : pc2 (crossO 𝟙 (tP A) (tP B)) =
    (-𝟙) * crs (lin4 h2 𝟘 𝟘 𝟙 (A q1) (A q2) (A q3) (A q4)) (lin4 h2 𝟙 𝟘 𝟘 (A q1) (A q2) (A q3) (A q4))
      (lin4 h2 𝟘 𝟘 𝟙 (B q1) (B q2) (B q3) (B q4)) (lin4 h2 𝟙 𝟘 𝟘 (B q1) (B q2) (B q3) (B q4)) := by
  rw [pc2_crossO, pc3_tP, pc1_tP, pc3_tP, pc1_tP]

theorem pc3_cross_tP (A B : CV four) : pc3 (crossO 𝟙 (tP A) (tP B)) =
    (-𝟙) * crs (lin4 h2 𝟙 𝟘 𝟘 (A q1) (A q2) (A q3) (A q4)) (lin4 h2 𝟘 𝟙 𝟘 (A q1) (A q2) (A q3) (A q4))
      (lin4 h2 𝟙 𝟘 𝟘 (B q1) (B q2) (B q3) (B q4)) (lin4 h2 𝟘 𝟙 𝟘 (B q1) (B q2) (B q3) (B q4)) := by
  rw [pc3_crossO, pc1_tP, pc2_tP, pc1_tP, pc2_tP]

section Certs
local notation "o" => PE.one
local notation "z" => PE.zero

theorem c12_1 : polyCheck (crG1 o z o z z z o o z z) ((hlH + hlH) * -hlH) = true := by decide +kernel
theorem c12_2 : polyCheck (crG2 o z o z z z o o z z) ((hlH + hlH) * hlH) = true := by decide +kernel
theorem c12_3 : polyCheck (crG3 o z o z z z o o z z) ((hlH + hlH) * z) = true := by decide +kernel
theorem c13_1 : polyCheck (crG1 o z o z z z o z o z) ((hlH + hlH) * z) = true := by decide +kernel
theorem c13_2 : polyCheck (crG2 o z o z z z o z o z) ((hlH + hlH) * -hlH) = true := by decide +kernel
theorem c13_3 : polyCheck (crG3 o z o z z z o z o z) ((hlH + hlH) * hlH) = true := by decide +kernel
theorem c23_1 : polyCheck (crG1 o z z o z z z o o z) ((hlH + hlH) * -hlH) = true := by decide +kernel
theorem c23_2 : polyCheck (crG2 o z z o z z z o o z) ((hlH + hlH) * z) = true := by decide +kernel
theorem c23_3 : polyCheck (crG3 o z z o z z z o o z) ((hlH + hlH) * -hlH) = true := by decide +kernel

end Certs

def valH : TreeN → QStar := lookup [h2]

theorem hvec12 : crossO 𝟙 (tP (ind1 (single q1))) (tP (ind1 (pairSel q1 q2))) = x12 := by
  apply pc_ext
  · rw [pc1_cross_tP, x12, pc1_ofP]; exact half2 (polyCheck_sound valH c12_1)
  · rw [pc2_cross_tP, x12, pc2_ofP]; exact half2 (polyCheck_sound valH c12_2)
  · rw [pc3_cross_tP, x12, pc3_ofP]; exact half2 (polyCheck_sound valH c12_3)

theorem hvec13 : crossO 𝟙 (tP (ind1 (single q1))) (tP (ind1 (pairSel q1 q3))) = x13 := by
  apply pc_ext
  · rw [pc1_cross_tP, x13, pc1_ofP]; exact half2 (polyCheck_sound valH c13_1)
  · rw [pc2_cross_tP, x13, pc2_ofP]; exact half2 (polyCheck_sound valH c13_2)
  · rw [pc3_cross_tP, x13, pc3_ofP]; exact half2 (polyCheck_sound valH c13_3)

theorem hvec23 : crossO 𝟙 (tP (ind1 (single q2))) (tP (ind1 (pairSel q2 q3))) = x23 := by
  apply pc_ext
  · rw [pc1_cross_tP, x23, pc1_ofP]; exact half2 (polyCheck_sound valH c23_1)
  · rw [pc2_cross_tP, x23, pc2_ofP]; exact half2 (polyCheck_sound valH c23_2)
  · rw [pc3_cross_tP, x23, pc3_ofP]; exact half2 (polyCheck_sound valH c23_3)

/-- **The three actual histories as cross-product actions** (`σ = +1`). -/
theorem histT_q12 : histT q1 q2 = adQ 𝟙 x12 := by rw [histT_eq_adQ, hvec12]
theorem histT_q13 : histT q1 q3 = adQ 𝟙 x13 := by rw [histT_eq_adQ, hvec13]
theorem histT_q23 : histT q2 q3 = adQ 𝟙 x23 := by rw [histT_eq_adQ, hvec23]

/-! ### The remaining three unordered pairs (completeness of the individual table) -/

def x14 : TT := ofP h2 𝟘 (-h2)
def x24 : TT := ofP 𝟘 h2 h2
def x34 : TT := ofP (-h2) (-h2) 𝟘

section Certs2
local notation "o" => PE.one
local notation "z" => PE.zero

theorem c14_1 : polyCheck (crG1 o z o z z z o z z o) ((hlH + hlH) * hlH) = true := by decide +kernel
theorem c14_2 : polyCheck (crG2 o z o z z z o z z o) ((hlH + hlH) * z) = true := by decide +kernel
theorem c14_3 : polyCheck (crG3 o z o z z z o z z o) ((hlH + hlH) * -hlH) = true := by decide +kernel
theorem c24_1 : polyCheck (crG1 o z z o z z z o z o) ((hlH + hlH) * z) = true := by decide +kernel
theorem c24_2 : polyCheck (crG2 o z z o z z z o z o) ((hlH + hlH) * hlH) = true := by decide +kernel
theorem c24_3 : polyCheck (crG3 o z z o z z z o z o) ((hlH + hlH) * hlH) = true := by decide +kernel
theorem c34_1 : polyCheck (crG1 o z z z o z z z o o) ((hlH + hlH) * -hlH) = true := by decide +kernel
theorem c34_2 : polyCheck (crG2 o z z z o z z z o o) ((hlH + hlH) * -hlH) = true := by decide +kernel
theorem c34_3 : polyCheck (crG3 o z z z o z z z o o) ((hlH + hlH) * z) = true := by decide +kernel

end Certs2

theorem hvec14 : crossO 𝟙 (tP (ind1 (single q1))) (tP (ind1 (pairSel q1 q4))) = x14 := by
  apply pc_ext
  · rw [pc1_cross_tP, x14, pc1_ofP]; exact half2 (polyCheck_sound valH c14_1)
  · rw [pc2_cross_tP, x14, pc2_ofP]; exact half2 (polyCheck_sound valH c14_2)
  · rw [pc3_cross_tP, x14, pc3_ofP]; exact half2 (polyCheck_sound valH c14_3)

theorem hvec24 : crossO 𝟙 (tP (ind1 (single q2))) (tP (ind1 (pairSel q2 q4))) = x24 := by
  apply pc_ext
  · rw [pc1_cross_tP, x24, pc1_ofP]; exact half2 (polyCheck_sound valH c24_1)
  · rw [pc2_cross_tP, x24, pc2_ofP]; exact half2 (polyCheck_sound valH c24_2)
  · rw [pc3_cross_tP, x24, pc3_ofP]; exact half2 (polyCheck_sound valH c24_3)

theorem hvec34 : crossO 𝟙 (tP (ind1 (single q3))) (tP (ind1 (pairSel q3 q4))) = x34 := by
  apply pc_ext
  · rw [pc1_cross_tP, x34, pc1_ofP]; exact half2 (polyCheck_sound valH c34_1)
  · rw [pc2_cross_tP, x34, pc2_ofP]; exact half2 (polyCheck_sound valH c34_2)
  · rw [pc3_cross_tP, x34, pc3_ofP]; exact half2 (polyCheck_sound valH c34_3)

theorem histT_q14 : histT q1 q4 = adQ 𝟙 x14 := by rw [histT_eq_adQ, hvec14]
theorem histT_q24 : histT q2 q4 = adQ 𝟙 x24 := by rw [histT_eq_adQ, hvec24]
theorem histT_q34 : histT q3 q4 = adQ 𝟙 x34 := by rw [histT_eq_adQ, hvec34]

/-! ### Orientation reversal and the diagonal control -/

/-- **Orientation reversal**: `H(j,i) = −H(i,j)` for `i ≠ j` (from `histJ_opposite`). -/
theorem histT_opposite {i j : Child four} (hij : i ≠ j) : histT j i = negL (histT i j) := by
  apply LinT_ext
  intro x
  apply Subtype.ext
  show ttS (histJ j i) x.1 = negV (ttS (histJ i j) x.1)
  rw [hist_ttS_opposite hij]
  funext l
  show -𝟙 * ttS (histJ i j) x.1 l = -ttS (histJ i j) x.1 l
  rw [neg_mul, one_mul]

theorem pairSel_self (i : Child four) (l : Child four) : pairSel i i l = single i l := Bool.or_self _

/-- **Diagonal control**: `i = j` gives the zero child commutator. -/
theorem histJ_self (i : Child four) (l m : Child four) : histJ i i l m = 𝟘 := by
  rw [histJ_cwedge]
  show ind (pairSel i i l) * ind (single i m) + -(ind (single i l) * ind (pairSel i i m)) = 𝟘
  rw [pairSel_self, pairSel_self]
  exact add_neg_cancel _

theorem histT_self (i : Child four) : histT i i = zeroL := by
  apply LinT_ext
  intro x
  apply Subtype.ext
  show projS (cact (histJ i i) (projS x.1)) = zeroV
  have e : cact (histJ i i) (projS x.1) = zeroV :=
    funext fun l => sumC_eq_zero fun m => by rw [histJ_self, zero_mul]
  rw [e]
  exact projS_of_inS lt04' inS_zero

/-! ### Nonvanishing of every off-diagonal history -/

theorem vecOf_zeroL_pc1 : pc1 (vecOf 𝟙 zeroL) = 𝟘 := by
  show pc1 (ofP _ _ _) = 𝟘
  rw [pc1_ofP]
  show (-𝟙) * pc3 zeroT = 𝟘
  rw [pc3_zero, mul_zero]

theorem vecOf_zeroL_pc2 : pc2 (vecOf 𝟙 zeroL) = 𝟘 := by
  show pc2 (ofP _ _ _) = 𝟘
  rw [pc2_ofP]
  show 𝟙 * pc3 zeroT = 𝟘
  rw [pc3_zero, mul_zero]

theorem adQ_ne_zeroL {x : TT} (h : pc1 x ≠ 𝟘 ∨ pc2 x ≠ 𝟘) : adQ 𝟙 x ≠ zeroL := by
  intro e
  have v := vecOf_adQ one_sq x
  rw [e] at v
  rcases h with h | h
  · exact h (v ▸ vecOf_zeroL_pc1)
  · exact h (v ▸ vecOf_zeroL_pc2)

theorem h2_ne_zero : h2 ≠ 𝟘 := inv_ne_zero two_ne_zero'

theorem neg_h2_ne_zero : -h2 ≠ 𝟘 := fun e => h2_ne_zero (neg_eq_zero' e)

theorem negL_ne_zeroL {S : LinT} (h : S ≠ zeroL) : negL S ≠ zeroL := by
  intro e
  apply h
  apply LinT_ext
  intro x
  apply TT_ext
  intro l
  have e1 : -(S.fn x).1 l = 𝟘 := congrArg (fun U : LinT => (U.fn x).1 l) e
  exact neg_eq_zero' e1

theorem histT_q12_ne : histT q1 q2 ≠ zeroL := by
  rw [histT_q12]; exact adQ_ne_zeroL (Or.inl (by rw [x12, pc1_ofP]; exact neg_h2_ne_zero))
theorem histT_q13_ne : histT q1 q3 ≠ zeroL := by
  rw [histT_q13]; exact adQ_ne_zeroL (Or.inr (by rw [x13, pc2_ofP]; exact neg_h2_ne_zero))
theorem histT_q14_ne : histT q1 q4 ≠ zeroL := by
  rw [histT_q14]; exact adQ_ne_zeroL (Or.inl (by rw [x14, pc1_ofP]; exact h2_ne_zero))
theorem histT_q23_ne : histT q2 q3 ≠ zeroL := by
  rw [histT_q23]; exact adQ_ne_zeroL (Or.inl (by rw [x23, pc1_ofP]; exact neg_h2_ne_zero))
theorem histT_q24_ne : histT q2 q4 ≠ zeroL := by
  rw [histT_q24]; exact adQ_ne_zeroL (Or.inr (by rw [x24, pc2_ofP]; exact h2_ne_zero))
theorem histT_q34_ne : histT q3 q4 ≠ zeroL := by
  rw [histT_q34]; exact adQ_ne_zeroL (Or.inl (by rw [x34, pc1_ofP]; exact neg_h2_ne_zero))

theorem histT_ne_zeroL {i j : Child four} (hij : i ≠ j) : histT i j ≠ zeroL := by
  rcases four_cases i with rfl | rfl | rfl | rfl <;> rcases four_cases j with rfl | rfl | rfl | rfl
  · exact absurd rfl hij
  · exact histT_q12_ne
  · exact histT_q13_ne
  · exact histT_q14_ne
  · rw [histT_opposite hij.symm]; exact negL_ne_zeroL histT_q12_ne
  · exact absurd rfl hij
  · exact histT_q23_ne
  · exact histT_q24_ne
  · rw [histT_opposite hij.symm]; exact negL_ne_zeroL histT_q13_ne
  · rw [histT_opposite hij.symm]; exact negL_ne_zeroL histT_q23_ne
  · exact absurd rfl hij
  · exact histT_q34_ne
  · rw [histT_opposite hij.symm]; exact negL_ne_zeroL histT_q14_ne
  · rw [histT_opposite hij.symm]; exact negL_ne_zeroL histT_q24_ne
  · rw [histT_opposite hij.symm]; exact negL_ne_zeroL histT_q34_ne
  · exact absurd rfl hij

/-- **Exact vanishing table**: `H(i,j) = 0 ↔ i = j` (all sixteen ordered pairs). -/
theorem histT_eq_zero_iff (i j : Child four) : histT i j = zeroL ↔ i = j :=
  ⟨fun h => Decidable.byContradiction fun hij => histT_ne_zeroL hij h, fun h => h ▸ histT_self i⟩

/-! ### Spanning and unique coordinates for the triple `H(q1,q2), H(q1,q3), H(q2,q3)` -/

/-- `a • H(q1,q2) + b • H(q1,q3) + c • H(q2,q3)` (existing `addL`, `smulL`). -/
def hcomb (a b c : QStar) : LinT :=
  addL (addL (smulL a (histT q1 q2)) (smulL b (histT q1 q3))) (smulL c (histT q2 q3))

/-- The corresponding vector `a x₁₂ + b x₁₃ + c x₂₃`. -/
def vcomb (a b c : QStar) : TT := addT (addT (smulT a x12) (smulT b x13)) (smulT c x23)

theorem hcomb_eq (a b c : QStar) : hcomb a b c = adQ 𝟙 (vcomb a b c) := by
  unfold hcomb vcomb
  rw [histT_q12, histT_q13, histT_q23, adQ_add, adQ_add, adQ_smul, adQ_smul, adQ_smul]

theorem pc1_vcomb (a b c : QStar) : pc1 (vcomb a b c) = a * -h2 + b * 𝟘 + c * -h2 := by
  unfold vcomb x12 x13 x23
  rw [pc1_add, pc1_add, pc1_smul, pc1_smul, pc1_smul, pc1_ofP, pc1_ofP, pc1_ofP]

theorem pc2_vcomb (a b c : QStar) : pc2 (vcomb a b c) = a * h2 + b * -h2 + c * 𝟘 := by
  unfold vcomb x12 x13 x23
  rw [pc2_add, pc2_add, pc2_smul, pc2_smul, pc2_smul, pc2_ofP, pc2_ofP, pc2_ofP]

theorem pc3_vcomb (a b c : QStar) : pc3 (vcomb a b c) = a * 𝟘 + b * h2 + c * -h2 := by
  unfold vcomb x12 x13 x23
  rw [pc3_add, pc3_add, pc3_smul, pc3_smul, pc3_smul, pc3_ofP, pc3_ofP, pc3_ofP]

/-- The explicit coordinate inverse: with `p = vecOf 1 S`,
`a = −p₁ + p₂ + p₃`, `b = −p₁ − p₂ + p₃`, `c = −p₁ − p₂ − p₃`. -/
def coefA (S : LinT) : QStar := -pc1 (vecOf 𝟙 S) + pc2 (vecOf 𝟙 S) + pc3 (vecOf 𝟙 S)
def coefB (S : LinT) : QStar := -pc1 (vecOf 𝟙 S) + -pc2 (vecOf 𝟙 S) + pc3 (vecOf 𝟙 S)
def coefC (S : LinT) : QStar := -pc1 (vecOf 𝟙 S) + -pc2 (vecOf 𝟙 S) + -pc3 (vecOf 𝟙 S)

section Certs3
local notation "z" => PE.zero
local notation "pA" => vv i1
local notation "pB" => vv i2
local notation "pC" => vv i3

theorem cs_1 : polyCheck ((-pA + pB + pC) * -hlH + (-pA + -pB + pC) * z + (-pA + -pB + -pC) * -hlH)
    ((hlH + hlH) * pA) = true := by decide +kernel
theorem cs_2 : polyCheck ((-pA + pB + pC) * hlH + (-pA + -pB + pC) * -hlH + (-pA + -pB + -pC) * z)
    ((hlH + hlH) * pB) = true := by decide +kernel
theorem cs_3 : polyCheck ((-pA + pB + pC) * z + (-pA + -pB + pC) * hlH + (-pA + -pB + -pC) * -hlH)
    ((hlH + hlH) * pC) = true := by decide +kernel
theorem cu_a : polyCheck (-(pA * -hlH + pB * z + pC * -hlH) + (pA * hlH + pB * -hlH + pC * z) +
    (pA * z + pB * hlH + pC * -hlH)) ((hlH + hlH) * pA) = true := by decide +kernel
theorem cu_b : polyCheck (-(pA * -hlH + pB * z + pC * -hlH) + -(pA * hlH + pB * -hlH + pC * z) +
    (pA * z + pB * hlH + pC * -hlH)) ((hlH + hlH) * pB) = true := by decide +kernel
theorem cu_c : polyCheck (-(pA * -hlH + pB * z + pC * -hlH) + -(pA * hlH + pB * -hlH + pC * z) +
    -(pA * z + pB * hlH + pC * -hlH)) ((hlH + hlH) * pC) = true := by decide +kernel

end Certs3

/-- **Spanning** (explicit inverse formulas): every `gT`-skew `S` is
`coefA S • H(q1,q2) + coefB S • H(q1,q3) + coefC S • H(q2,q3)`. -/
theorem hist_span {S : LinT} (hS : SkewT S) : S = hcomb (coefA S) (coefB S) (coefC S) := by
  rw [hcomb_eq]
  conv => lhs; rw [← adQ_vecOf one_sq hS]
  apply congrArg
  apply pc_ext
  · rw [pc1_vcomb]
    exact (half2 (polyCheck_sound (lookup [h2, pc1 (vecOf 𝟙 S), pc2 (vecOf 𝟙 S), pc3 (vecOf 𝟙 S)]) cs_1)).symm
  · rw [pc2_vcomb]
    exact (half2 (polyCheck_sound (lookup [h2, pc1 (vecOf 𝟙 S), pc2 (vecOf 𝟙 S), pc3 (vecOf 𝟙 S)]) cs_2)).symm
  · rw [pc3_vcomb]
    exact (half2 (polyCheck_sound (lookup [h2, pc1 (vecOf 𝟙 S), pc2 (vecOf 𝟙 S), pc3 (vecOf 𝟙 S)]) cs_3)).symm

/-- **Uniqueness**: any representation `S = a • H(q1,q2) + b • H(q1,q3) + c • H(q2,q3)` has exactly the
coefficients `coefA S`, `coefB S`, `coefC S`. -/
theorem hist_coeff_unique {S : LinT} {a b c : QStar} (h : S = hcomb a b c) :
    a = coefA S ∧ b = coefB S ∧ c = coefC S := by
  have v : vecOf 𝟙 S = vcomb a b c := by rw [h, hcomb_eq, vecOf_adQ one_sq]
  unfold coefA coefB coefC
  rw [v, pc1_vcomb, pc2_vcomb, pc3_vcomb]
  exact ⟨(half2 (polyCheck_sound (lookup [h2, a, b, c]) cu_a)).symm,
    (half2 (polyCheck_sound (lookup [h2, a, b, c]) cu_b)).symm,
    (half2 (polyCheck_sound (lookup [h2, a, b, c]) cu_c)).symm⟩

theorem hcomb_skew (a b c : QStar) : SkewT (hcomb a b c) := by
  rw [hcomb_eq]
  exact adQ_skew 𝟙 _

/-- **Basis theorem** for the actual-history triple: every skew `S` has unique coordinates. -/
theorem hist_basis {S : LinT} (hS : SkewT S) :
    S = hcomb (coefA S) (coefB S) (coefC S) ∧
      ∀ a b c : QStar, S = hcomb a b c → a = coefA S ∧ b = coefB S ∧ c = coefC S :=
  ⟨hist_span hS, fun _ _ _ h => hist_coeff_unique h⟩

theorem coef_zeroL : coefA zeroL = 𝟘 ∧ coefB zeroL = 𝟘 ∧ coefC zeroL = 𝟘 := by
  have h3 : pc3 (vecOf 𝟙 zeroL) = 𝟘 := by
    show pc3 (ofP _ _ _) = 𝟘
    rw [pc3_ofP]
    show (-𝟙) * pc2 zeroT = 𝟘
    rw [pc2_zero, mul_zero]
  unfold coefA coefB coefC
  rw [vecOf_zeroL_pc1, vecOf_zeroL_pc2, h3, neg_zero, add_zero, add_zero]
  exact ⟨rfl, rfl, rfl⟩

/-- **Linear independence** of the three actual histories. -/
theorem hist_independent {a b c : QStar} (h : hcomb a b c = zeroL) : a = 𝟘 ∧ b = 𝟘 ∧ c = 𝟘 := by
  obtain ⟨ha, hb, hc⟩ := hist_coeff_unique h.symm
  obtain ⟨za, zb, zc⟩ := coef_zeroL
  exact ⟨ha.trans za, hb.trans zb, hc.trans zc⟩

/-! ### The quantified image `HistSpan` -/

/-- Finite `QStar`-linear combinations of the actual historical operators `H(i,j)` (all ordered
child pairs). -/
inductive HistSpan : LinT → Prop
  | gen (i j : Child four) : HistSpan (histT i j)
  | zero : HistSpan zeroL
  | add {S U : LinT} : HistSpan S → HistSpan U → HistSpan (addL S U)
  | smul (c : QStar) {S : LinT} : HistSpan S → HistSpan (smulL c S)

theorem skewT_zeroL : SkewT zeroL := fun x y => by
  show dot zeroV y.1 = -dot x.1 zeroV
  rw [dot_zeroV_left, dot_zeroV_right, neg_zero]

theorem skewT_addL {S U : LinT} (hS : SkewT S) (hU : SkewT U) : SkewT (addL S U) := fun x y => by
  show dot (addV (S.fn x).1 (U.fn x).1) y.1 = -dot x.1 (addV (S.fn y).1 (U.fn y).1)
  rw [dot_addV_left, dot_addV_right, hS x y, hU x y, neg_add]

theorem skewT_smulL (c : QStar) {S : LinT} (hS : SkewT S) : SkewT (smulL c S) := fun x y => by
  show dot (smul c (S.fn x).1) y.1 = -dot x.1 (smul c (S.fn y).1)
  rw [dot_smul_left, dot_smul_right, hS x y, mul_neg]

theorem histSpan_skew {S : LinT} (h : HistSpan S) : SkewT S := by
  induction h with
  | gen i j => exact histT_skew i j
  | zero => exact skewT_zeroL
  | add _ _ hS hU => exact skewT_addL hS hU
  | smul c _ hS => exact skewT_smulL c hS

theorem histSpan_hcomb (a b c : QStar) : HistSpan (hcomb a b c) :=
  HistSpan.add (HistSpan.add (HistSpan.smul a (HistSpan.gen q1 q2)) (HistSpan.smul b (HistSpan.gen q1 q3)))
    (HistSpan.smul c (HistSpan.gen q2 q3))

/-- **Full image equality**: the span of the actual historical transverse operators is exactly
`so(TT, gT)`. -/
theorem histSpan_iff (S : LinT) : HistSpan S ↔ SkewT S :=
  ⟨histSpan_skew, fun hS => (hist_span hS).symm ▸ histSpan_hcomb _ _ _⟩

/-! ### Concrete matrices in the `fT` coordinates -/

theorem pc1_fTa : pc1 (fT t3a) = -(𝟙 + 𝟘) := by unfold pc1; rw [cx_fT_aa, cx_fT_ac]
theorem pc2_fTa : pc2 (fT t3a) = -(𝟙 + 𝟘) := by unfold pc2; rw [cx_fT_aa, cx_fT_ab]
theorem pc3_fTa : pc3 (fT t3a) = -(𝟘 + 𝟘) := by unfold pc3; rw [cx_fT_ab, cx_fT_ac]
theorem pc1_fTb : pc1 (fT t3b) = -(𝟘 + 𝟘) := by unfold pc1; rw [cx_fT_ba, cx_fT_bc]
theorem pc2_fTb : pc2 (fT t3b) = -(𝟘 + 𝟙) := by unfold pc2; rw [cx_fT_ba, cx_fT_bb]
theorem pc3_fTb : pc3 (fT t3b) = -(𝟙 + 𝟘) := by unfold pc3; rw [cx_fT_bb, cx_fT_bc]
theorem pc1_fTc : pc1 (fT t3c) = -(𝟘 + 𝟙) := by unfold pc1; rw [cx_fT_ca, cx_fT_cc]
theorem pc2_fTc : pc2 (fT t3c) = -(𝟘 + 𝟘) := by unfold pc2; rw [cx_fT_ca, cx_fT_cb]
theorem pc3_fTc : pc3 (fT t3c) = -(𝟘 + 𝟙) := by unfold pc3; rw [cx_fT_cb, cx_fT_cc]

/-- Generic: the `fT`-coordinates of `ofP w₁ w₂ w₃`. -/
def cxa {α : Type} [Add α] [Mul α] [Neg α] (h w1 w2 w3 : α) : α := h * (-w1 + -w2 + w3)
def cxb {α : Type} [Add α] [Mul α] [Neg α] (h w1 w2 w3 : α) : α := h * (w1 + -w2 + -w3)
def cxc {α : Type} [Add α] [Mul α] [Neg α] (h w1 w2 w3 : α) : α := h * (-w1 + w2 + -w3)

/-- Generic: `pc(crossO 1 v f)` for `pc v = (v₁,v₂,v₃)`, `pc f = (f₁,f₂,f₃)`. -/
def cw1 {α : Type} [Add α] [Mul α] [Neg α] (o v2 v3 f2 f3 : α) : α := (-o) * crs v2 v3 f2 f3
def cw2 {α : Type} [Add α] [Mul α] [Neg α] (o v3 v1 f3 f1 : α) : α := (-o) * crs v3 v1 f3 f1
def cw3 {α : Type} [Add α] [Mul α] [Neg α] (o v1 v2 f1 f2 : α) : α := (-o) * crs v1 v2 f1 f2

/-- Generic matrix entry `(r, col)` of `adQ 1 v` with column constants `f`. -/
def entG {α : Type} [Add α] [Mul α] [Neg α] (sel : α → α → α → α → α) (h o v1 v2 v3 f1 f2 f3 : α) : α :=
  sel h (cw1 o v2 v3 f2 f3) (cw2 o v3 v1 f3 f1) (cw3 o v1 v2 f1 f2)

/-- Generic matrix of `adQ 1 v` in the `fT` basis. -/
def admG {α : Type} [Add α] [Mul α] [Neg α] (h o z v1 v2 v3 : α) : M3 α :=
  ⟨entG cxa h o v1 v2 v3 (-(o + z)) (-(o + z)) (-(z + z)),
   entG cxa h o v1 v2 v3 (-(z + z)) (-(z + o)) (-(o + z)),
   entG cxa h o v1 v2 v3 (-(z + o)) (-(z + z)) (-(z + o)),
   entG cxb h o v1 v2 v3 (-(o + z)) (-(o + z)) (-(z + z)),
   entG cxb h o v1 v2 v3 (-(z + z)) (-(z + o)) (-(o + z)),
   entG cxb h o v1 v2 v3 (-(z + o)) (-(z + z)) (-(z + o)),
   entG cxc h o v1 v2 v3 (-(o + z)) (-(o + z)) (-(z + z)),
   entG cxc h o v1 v2 v3 (-(z + z)) (-(z + o)) (-(o + z)),
   entG cxc h o v1 v2 v3 (-(z + o)) (-(z + z)) (-(z + o))⟩

theorem cx_crossO_a (v f : TT) : cx (crossO 𝟙 v f) t3a =
    cxa h2 (cw1 𝟙 (pc2 v) (pc3 v) (pc2 f) (pc3 f))
      (cw2 𝟙 (pc3 v) (pc1 v) (pc3 f) (pc1 f)) (cw3 𝟙 (pc1 v) (pc2 v) (pc1 f) (pc2 f)) := by
  unfold crossO ofP
  rw [cx_mkT_a]
  rfl

theorem cx_crossO_b (v f : TT) : cx (crossO 𝟙 v f) t3b =
    cxb h2 (cw1 𝟙 (pc2 v) (pc3 v) (pc2 f) (pc3 f))
      (cw2 𝟙 (pc3 v) (pc1 v) (pc3 f) (pc1 f)) (cw3 𝟙 (pc1 v) (pc2 v) (pc1 f) (pc2 f)) := by
  unfold crossO ofP
  rw [cx_mkT_b]
  rfl

theorem cx_crossO_c (v f : TT) : cx (crossO 𝟙 v f) t3c =
    cxc h2 (cw1 𝟙 (pc2 v) (pc3 v) (pc2 f) (pc3 f))
      (cw2 𝟙 (pc3 v) (pc1 v) (pc3 f) (pc1 f)) (cw3 𝟙 (pc1 v) (pc2 v) (pc1 f) (pc2 f)) := by
  unfold crossO ofP
  rw [cx_mkT_c]
  rfl

/-- The matrix of `adQ 1 v` in the `fT` basis. -/
theorem mat_adQ_one (v : TT) : mat (adQ 𝟙 v) = admG h2 𝟙 𝟘 (pc1 v) (pc2 v) (pc3 v) := by
  apply m3_ext
  · show cx (crossO 𝟙 v (fT t3a)) t3a = _
    rw [cx_crossO_a, pc1_fTa, pc2_fTa, pc3_fTa]; rfl
  · show cx (crossO 𝟙 v (fT t3b)) t3a = _
    rw [cx_crossO_a, pc1_fTb, pc2_fTb, pc3_fTb]; rfl
  · show cx (crossO 𝟙 v (fT t3c)) t3a = _
    rw [cx_crossO_a, pc1_fTc, pc2_fTc, pc3_fTc]; rfl
  · show cx (crossO 𝟙 v (fT t3a)) t3b = _
    rw [cx_crossO_b, pc1_fTa, pc2_fTa, pc3_fTa]; rfl
  · show cx (crossO 𝟙 v (fT t3b)) t3b = _
    rw [cx_crossO_b, pc1_fTb, pc2_fTb, pc3_fTb]; rfl
  · show cx (crossO 𝟙 v (fT t3c)) t3b = _
    rw [cx_crossO_b, pc1_fTc, pc2_fTc, pc3_fTc]; rfl
  · show cx (crossO 𝟙 v (fT t3a)) t3c = _
    rw [cx_crossO_c, pc1_fTa, pc2_fTa, pc3_fTa]; rfl
  · show cx (crossO 𝟙 v (fT t3b)) t3c = _
    rw [cx_crossO_c, pc1_fTb, pc2_fTb, pc3_fTb]; rfl
  · show cx (crossO 𝟙 v (fT t3c)) t3c = _
    rw [cx_crossO_c, pc1_fTc, pc2_fTc, pc3_fTc]; rfl

/-- The quarter `¼ = h2 · h2`. -/
def qtr : QStar := h2 * h2

/-- Integer `3 × 3` matrices scaled by `¼` (generic). -/
def m3q {α : Type} [Mul α] (q : α) (M : M3 α) : M3 α :=
  ⟨q * M.m11, q * M.m12, q * M.m13, q * M.m21, q * M.m22, q * M.m23, q * M.m31, q * M.m32, q * M.m33⟩

def int12 {α : Type} [Add α] [Neg α] (o : α) : M3 α :=
  ⟨-(o + o), -(o + o + o), -(o + o + o), o + o, o, o, o + o, o, o⟩
def int13 {α : Type} [Add α] [Neg α] (o : α) : M3 α :=
  ⟨o, o + o, o, -(o + o + o), -(o + o), -(o + o + o), o, o + o, o⟩
def int23 {α : Type} [Add α] [Neg α] (z o : α) : M3 α :=
  ⟨-o, -(o + o + o), z, o + o + o, o, z, -o, o, z⟩

section Certs4
local notation "o" => PE.one
local notation "z" => PE.zero

theorem cm12 : checkM (admG hlH o z (-hlH) hlH z) (m3q (hlH * hlH) (int12 o)) = true := by decide +kernel
theorem cm13 : checkM (admG hlH o z z (-hlH) hlH) (m3q (hlH * hlH) (int13 o)) = true := by decide +kernel
theorem cm23 : checkM (admG hlH o z (-hlH) z (-hlH)) (m3q (hlH * hlH) (int23 z o)) = true := by decide +kernel

end Certs4

/-- **Concrete matrices** (`fT` basis, rows/columns `t3a, t3b, t3c`):
`H(q1,q2) = ¼ [[-2,-3,-3],[2,1,1],[2,1,1]]`. -/
theorem mat_histT_q12 : mat (histT q1 q2) = m3q qtr (int12 𝟙) := by
  rw [histT_q12, mat_adQ_one, x12, pc1_ofP, pc2_ofP, pc3_ofP]
  exact eqM_of_check valH cm12

/-- `H(q1,q3) = ¼ [[1,2,1],[-3,-2,-3],[1,2,1]]`. -/
theorem mat_histT_q13 : mat (histT q1 q3) = m3q qtr (int13 𝟙) := by
  rw [histT_q13, mat_adQ_one, x13, pc1_ofP, pc2_ofP, pc3_ofP]
  exact eqM_of_check valH cm13

/-- `H(q2,q3) = ¼ [[-1,-3,0],[3,1,0],[-1,1,0]]`. -/
theorem mat_histT_q23 : mat (histT q2 q3) = m3q qtr (int23 𝟘 𝟙) := by
  rw [histT_q23, mat_adQ_one, x23, pc1_ofP, pc2_ofP, pc3_ofP]
  exact eqM_of_check valH cm23

/-! ### Coordinate controls -/

section Certs5
local notation "o" => PE.one
local notation "z" => PE.zero

theorem cc12_1 : polyCheck (o * -hlH + z * z + z * -hlH) (-hlH) = true := by decide +kernel
theorem cc12_2 : polyCheck (o * hlH + z * -hlH + z * z) hlH = true := by decide +kernel
theorem cc12_3 : polyCheck (o * z + z * hlH + z * -hlH) z = true := by decide +kernel
theorem cc14_1 : polyCheck ((-o) * -hlH + (-o) * z + z * -hlH) hlH = true := by decide +kernel
theorem cc14_2 : polyCheck ((-o) * hlH + (-o) * -hlH + z * z) z = true := by decide +kernel
theorem cc14_3 : polyCheck ((-o) * z + (-o) * hlH + z * -hlH) (-hlH) = true := by decide +kernel

end Certs5

/-- **Positive coordinate control**: `H(q1,q2)` has coordinates `(1, 0, 0)`. -/
theorem histT_q12_hcomb : histT q1 q2 = hcomb 𝟙 𝟘 𝟘 := by
  rw [hcomb_eq, histT_q12]
  apply congrArg
  apply pc_ext
  · rw [pc1_vcomb, x12, pc1_ofP]; exact (polyCheck_sound valH cc12_1).symm
  · rw [pc2_vcomb, x12, pc2_ofP]; exact (polyCheck_sound valH cc12_2).symm
  · rw [pc3_vcomb, x12, pc3_ofP]; exact (polyCheck_sound valH cc12_3).symm

theorem coef_histT_q12 : coefA (histT q1 q2) = 𝟙 ∧ coefB (histT q1 q2) = 𝟘 ∧ coefC (histT q1 q2) = 𝟘 := by
  obtain ⟨a, b, c⟩ := hist_coeff_unique histT_q12_hcomb
  exact ⟨a.symm, b.symm, c.symm⟩

/-- **Linear relation among actual histories** (the twelve nonzero `H(i,j)` span only three
dimensions): `H(q1,q4) = −H(q1,q2) − H(q1,q3)`, i.e. `H(q1,q2) + H(q1,q3) + H(q1,q4) = 0`. -/
theorem histT_q14_hcomb : histT q1 q4 = hcomb (-𝟙) (-𝟙) 𝟘 := by
  rw [hcomb_eq, histT_q14]
  apply congrArg
  apply pc_ext
  · rw [pc1_vcomb, x14, pc1_ofP]; exact (polyCheck_sound valH cc14_1).symm
  · rw [pc2_vcomb, x14, pc2_ofP]; exact (polyCheck_sound valH cc14_2).symm
  · rw [pc3_vcomb, x14, pc3_ofP]; exact (polyCheck_sound valH cc14_3).symm

/-- **Negative coordinate control**: `H(q1,q4)` is not a multiple of `H(q1,q2)` alone (its
`H(q1,q3)`-coordinate is `−1 ≠ 0`). -/
theorem histT_q14_not_multiple (c : QStar) : histT q1 q4 ≠ smulL c (histT q1 q2) := by
  intro h
  have e : histT q1 q4 = hcomb c 𝟘 𝟘 := by
    rw [h, hcomb_eq, histT_q12]
    rw [← adQ_smul]
    apply congrArg
    apply pc_ext
    · rw [pc1_vcomb, pc1_smul, x12, pc1_ofP, zero_mul, zero_mul, add_zero, add_zero]
    · rw [pc2_vcomb, pc2_smul, x12, pc2_ofP, zero_mul, zero_mul, add_zero, add_zero]
    · rw [pc3_vcomb, pc3_smul, x12, pc3_ofP, zero_mul, zero_mul, add_zero, add_zero]
  have u1 := (hist_coeff_unique histT_q14_hcomb).2.1
  have u2 := (hist_coeff_unique e).2.1
  exact one_ne_zero' (neg_eq_zero' (u1.trans u2.symm))

end HistLie
end LocalStar
end
