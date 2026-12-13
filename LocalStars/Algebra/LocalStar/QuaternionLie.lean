module

public import LocalStar.TransverseQuaternion
public import LocalStar.ZornDerivationLie

@[expose] public section

/-!
# Task 35, Phase A (and D2/D4 comparisons) — the rational quaternion commutator Lie algebra

**Carrier.**  The existing quaternion carrier `QStar × TT` with the product `qmul σ` of
`LocalStar.TransverseQuaternion` (orientation sign `σ` explicit).  The bracket is
`[q, r]_H = qmul σ q r − qmul σ r q` (`qbr`), built from the existing `qadd`, `qneg`; `qsmul` is the
`QStar`-scaling.

**Laws** (through the bijection `toH` to Hamilton coordinates, where `qmul σ` is `hmulS (−σ)`, and
kernel-checked `PolyId` certificates):
* closed, additive and `QStar`-bilinear in each argument, alternating, antisymmetric
  (`qbr_add_left`, …, `qbr_self`, `qbr_antisymm`);
* **Jacobi** for all elements: `qbr_jacobi_of_assoc` derives it from the established associativity
  `qmul_assoc` (requires `σ² = 1`) through the polynomial identity "Jacobiator = alternating sum of
  six associators" (`c_jac_assoc`); `qbr_jacobi` proves it for **every** `σ` through the explicit
  commutator formula;
* **exact pure bracket**: `[q, r]_H = (0, 2 · crossO σ q.2 r.2)` (`qbr_eq`), in particular the
  scalars are central (`qbr_scalar_left`) and the pure subspace `{(0, x)}` is closed
  (`qbr_pure`); every commutator is pure (`isPure_qbr`);
* noncommutativity on the frame pair `e₁, e₂` (`qbr_e1_e2`, `qbr_e1_e2_ne`).

**Structure constants** in the rational orthonormal frame `u₁, u₂, u₃`:
`crossO σ u₁ u₂ = −σ u₃`, `crossO σ u₂ u₃ = −σ u₁`, `crossO σ u₃ u₁ = −σ u₂` (`crossO_u12`, …), hence
`[(0,u₁),(0,u₂)]_H = (0, −2σ u₃)` etc.; for `σ = +1`: `−2u₃`, for `σ = −1`: `+2u₃`
(`qbr_frame_pos`, `qbr_frame_neg`).  Orientation reversal `θ = qconj` transports the brackets
(`qconj_qbr`), and on pure vectors `x ↦ −x` is a Lie isomorphism `(TT, crossO σ) ≅ (TT, crossO (−σ))`
(`negT_crossO`).

**Action** `adQ σ x = crossO σ x ·` (`QStar`-linear, `LinT`): `gT`-skew (`adQ_skew`), linear in `x`,
a Lie homomorphism `adQ σ (crossO σ x y) = [adQ σ x, adQ σ y]` for every `σ` (`adQ_crossO`), faithful
(`adQ_injective`, `σ² = 1`), and **onto all `gT`-skew endomorphisms** with the explicit inverse
`vecOf σ` (`adQ_vecOf`, `vecOf_adQ`).  Normalisation: the pure part of the quaternion bracket is
`2 crossO σ`, so `ad_H = 2 · adQ σ` (`qbr_pure_ad`); `adQ σ` is a homomorphism for `½ [·,·]_H`
(`adQ_half_bracket`) and **not** for the unscaled bracket (`adQ_unscaled_fails`).  This is the
three-dimensional `QStar`-Lie algebra `(TT, crossO σ) ≅ so(TT, gT)`; no field extension or
involution is introduced, so the name `su(2)` is **not** used.

**D2/D4.** `SkewT` operators form a Lie subalgebra (`skewT_commL`) of the trace-zero operators
(`trace_zero_of_skew`), **strictly** smaller (`sOf_not_skew`, `traceZero_ne_skew`).  Every response
induced transverse derivation generator `ttT M` (`M` skew, e.g. every historical `J_{ij}`) lies in
`adQ σ (TT)` (`ttT_mem_adQ`, `histJ_ttT_mem_adQ`), and conversely every `gT`-skew endomorphism is
such a block: `ttT (a ∧ b) = adQ σ (b × a)` (`ttT_cwedge_adQ`, from the double cross product
`crossO_bac`), so the explicit skew child operator `liftC σ (vecOf σ S)` has block `S`
(`ttT_surjective_skew`); the image of the skew child operators under `ttT` is **exactly**
`so(TT, gT)` (`ttT_image_eq_skew`).
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Quat

open Zorn PolyId

/-! ## Generic Hamilton-coordinate brackets -/

section Generic
variable {α : Type} [Add α] [Mul α] [Neg α]

/-- The commutator `[q, r] = q r − r q` of `hmulS s`. -/
def hbr (s : α) (q r : H4 α) : H4 α := addH (hmulS s q r) (negH (hmulS s r q))

/-- The explicit pure bracket `(0, 2 s · x × y)` (the factor `2` written as a sum). -/
def pbrH (zr s : α) (q r : H4 α) : H4 α :=
  ⟨zr, s * crs q.x2 q.x3 r.x2 r.x3 + s * crs q.x2 q.x3 r.x2 r.x3,
   s * crs q.x3 q.x1 r.x3 r.x1 + s * crs q.x3 q.x1 r.x3 r.x1,
   s * crs q.x1 q.x2 r.x1 r.x2 + s * crs q.x1 q.x2 r.x1 r.x2⟩

/-- The associator `(q r) t − q (r t)`. -/
def assocH (s : α) (q r t : H4 α) : H4 α := addH (hmulS s (hmulS s q r) t) (negH (hmulS s q (hmulS s r t)))

/-- Alternating sum `A₁ − A₂ − A₃ + A₄ + A₅ − A₆`. -/
def sum6 (a1 a2 a3 a4 a5 a6 : H4 α) : H4 α :=
  addH (addH (addH (addH (addH a1 (negH a2)) (negH a3)) a4) a5) (negH a6)

/-- The Jacobiator of a bracket `br`. -/
def jacH (br : H4 α → H4 α → H4 α) (q r t : H4 α) : H4 α :=
  addH (addH (br (br q r) t) (br (br r t) q)) (br (br t q) r)

end Generic

def sC : PE := PE.var i13
def zeroHP : H4 PE := ⟨PE.zero, PE.zero, PE.zero, PE.zero⟩
def scalHP (c : PE) : H4 PE := ⟨c, PE.zero, PE.zero, PE.zero⟩

theorem c_hbr_formula : checkH (hbr sS sQ sR) (pbrH PE.zero sS sQ sR) = true := by decide +kernel
theorem c_pbr_jacobi : checkH (jacH (pbrH PE.zero sS) sQ sR sT) zeroHP = true := by decide +kernel
theorem c_jac_assoc : checkH (jacH (hbr sS) sQ sR sT)
    (sum6 (assocH sS sQ sR sT) (assocH sS sQ sT sR) (assocH sS sR sQ sT) (assocH sS sR sT sQ)
      (assocH sS sT sQ sR) (assocH sS sT sR sQ)) = true := by decide +kernel
theorem c_sum6_zero : checkH (sum6 zeroHP zeroHP zeroHP zeroHP zeroHP zeroHP) zeroHP = true := by decide +kernel
theorem c_hbr_addL : checkH (hbr sS (addH sQ sR) sT) (addH (hbr sS sQ sT) (hbr sS sR sT)) = true := by
  decide +kernel
theorem c_hbr_addR : checkH (hbr sS sQ (addH sR sT)) (addH (hbr sS sQ sR) (hbr sS sQ sT)) = true := by
  decide +kernel
theorem c_hbr_smulL : checkH (hbr sS (smulH sC sQ) sR) (smulH sC (hbr sS sQ sR)) = true := by decide +kernel
theorem c_hbr_smulR : checkH (hbr sS sQ (smulH sC sR)) (smulH sC (hbr sS sQ sR)) = true := by decide +kernel
theorem c_hbr_self : checkH (hbr sS sQ sQ) zeroHP = true := by decide +kernel
theorem c_hbr_anti : checkH (hbr sS sR sQ) (negH (hbr sS sQ sR)) = true := by decide +kernel
theorem c_hbr_scal : checkH (hbr sS (scalHP sC) sQ) zeroHP = true := by decide +kernel
theorem c_hbr_conj : checkH (conjH (hbr sS sQ sR)) (hbr (-sS) (conjH sQ) (conjH sR)) = true := by
  decide +kernel

section Transfer
variable {K : Type} [CRing K]

/-- Valuation of `sQ, sR, sT, sS, sC`. -/
def valB (q r t : H4 K) (s c : K) : TreeN → K := lookup (toLH q ++ (toLH r ++ (toLH t ++ [s, c])))

theorem hbr_formula (s : K) (q r : H4 K) : hbr s q r = pbrH 𝟘 s q r :=
  eqH_of_check (valB q r r s 𝟘) c_hbr_formula

theorem assocH_zero {s : K} (hs : s * s = 𝟙) (q r t : H4 K) : assocH s q r t = ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ := by
  unfold assocH
  rw [hmulS_assoc hs]
  exact h4_ext (add_neg_cancel _) (add_neg_cancel _) (add_neg_cancel _) (add_neg_cancel _)

end Transfer

/-! ## The bracket on `QStar × TT` -/

/-- `QStar`-scaling of quaternions. -/
def qsmul (c : QStar) (q : QStar × TT) : QStar × TT := (c * q.1, smulT c q.2)

/-- **The quaternion commutator** `[q, r]_H = qmul σ q r − qmul σ r q`. -/
def qbr (σ : QStar) (q r : QStar × TT) : QStar × TT := qadd (qmul σ q r) (qneg (qmul σ r q))

/-- Pure quaternions. -/
def IsPure (q : QStar × TT) : Prop := q.1 = 𝟘

theorem toH_qsmul (c : QStar) (q : QStar × TT) : toH (qsmul c q) = smulH c (toH q) := by
  show (⟨c * q.1, pc1 (smulT c q.2), pc2 (smulT c q.2), pc3 (smulT c q.2)⟩ : H4 QStar) = _
  rw [pc1_smul, pc2_smul, pc3_smul]
  rfl

theorem toH_qzero : toH qzero = ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ := toH_scalar 𝟘

theorem toH_qbr (σ : QStar) (q r : QStar × TT) : toH (qbr σ q r) = hbr (-σ) (toH q) (toH r) := by
  unfold qbr
  rw [toH_qadd, toH_qneg, toH_qmul, toH_qmul]
  rfl

/-- Valuation for `toH`-images. -/
def valQ (σ : QStar) (q r t : QStar × TT) (c : QStar) : TreeN → QStar := valB (toH q) (toH r) (toH t) (-σ) c

theorem qbr_add_left (σ : QStar) (q r t : QStar × TT) : qbr σ (qadd q r) t = qadd (qbr σ q t) (qbr σ r t) := by
  apply toH_injective
  rw [toH_qbr, toH_qadd, toH_qadd, toH_qbr, toH_qbr]
  exact eqH_of_check (valQ σ q r t 𝟘) c_hbr_addL

theorem qbr_add_right (σ : QStar) (q r t : QStar × TT) : qbr σ q (qadd r t) = qadd (qbr σ q r) (qbr σ q t) := by
  apply toH_injective
  rw [toH_qbr, toH_qadd, toH_qadd, toH_qbr, toH_qbr]
  exact eqH_of_check (valQ σ q r t 𝟘) c_hbr_addR

theorem qbr_smul_left (σ c : QStar) (q r : QStar × TT) : qbr σ (qsmul c q) r = qsmul c (qbr σ q r) := by
  apply toH_injective
  rw [toH_qbr, toH_qsmul, toH_qsmul, toH_qbr]
  exact eqH_of_check (valQ σ q r r c) c_hbr_smulL

theorem qbr_smul_right (σ c : QStar) (q r : QStar × TT) : qbr σ q (qsmul c r) = qsmul c (qbr σ q r) := by
  apply toH_injective
  rw [toH_qbr, toH_qsmul, toH_qsmul, toH_qbr]
  exact eqH_of_check (valQ σ q r r c) c_hbr_smulR

/-- Alternating. -/
theorem qbr_self (σ : QStar) (q : QStar × TT) : qbr σ q q = qzero := by
  apply toH_injective
  rw [toH_qbr, toH_qzero]
  exact eqH_of_check (valQ σ q q q 𝟘) c_hbr_self

/-- Antisymmetric. -/
theorem qbr_antisymm (σ : QStar) (q r : QStar × TT) : qbr σ r q = qneg (qbr σ q r) := by
  apply toH_injective
  rw [toH_qbr, toH_qneg, toH_qbr]
  exact eqH_of_check (valQ σ q r r 𝟘) c_hbr_anti

/-- The Jacobiator on `QStar × TT`. -/
def qjac (σ : QStar) (q r t : QStar × TT) : QStar × TT :=
  qadd (qadd (qbr σ (qbr σ q r) t) (qbr σ (qbr σ r t) q)) (qbr σ (qbr σ t q) r)

theorem toH_qjac (σ : QStar) (q r t : QStar × TT) :
    toH (qjac σ q r t) = jacH (hbr (-σ)) (toH q) (toH r) (toH t) := by
  unfold qjac
  rw [toH_qadd, toH_qadd, toH_qbr, toH_qbr, toH_qbr, toH_qbr, toH_qbr, toH_qbr]
  rfl

/-- **Jacobi identity derived from associativity** (`σ² = 1`): the Jacobiator is the alternating sum
of six associators, each of which vanishes by `qmul_assoc` (in Hamilton coordinates). -/
theorem qbr_jacobi_of_assoc {σ : QStar} (hσ : σ * σ = 𝟙) (q r t : QStar × TT) : qjac σ q r t = qzero := by
  apply toH_injective
  rw [toH_qjac, toH_qzero]
  have e := eqH_of_check (valQ σ q r t 𝟘) c_jac_assoc
  have e' : jacH (hbr (-σ)) (toH q) (toH r) (toH t) =
      sum6 (assocH (-σ) (toH q) (toH r) (toH t)) (assocH (-σ) (toH q) (toH t) (toH r))
        (assocH (-σ) (toH r) (toH q) (toH t)) (assocH (-σ) (toH r) (toH t) (toH q))
        (assocH (-σ) (toH t) (toH q) (toH r)) (assocH (-σ) (toH t) (toH r) (toH q)) := e
  rw [e']
  repeat rw [assocH_zero (neg_sq_one hσ)]
  exact eqH_of_check (valQ σ q r t 𝟘) c_sum6_zero

/-- **Jacobi identity for every orientation parameter `σ`** (through the explicit bracket). -/
theorem qbr_jacobi (σ : QStar) (q r t : QStar × TT) : qjac σ q r t = qzero := by
  apply toH_injective
  rw [toH_qjac, toH_qzero]
  unfold jacH
  repeat rw [hbr_formula]
  exact eqH_of_check (valQ σ q r t 𝟘) c_pbr_jacobi

/-- **Exact bracket**: `[q, r]_H = (0, 2 · crossO σ q.2 r.2)`. -/
theorem qbr_eq (σ : QStar) (q r : QStar × TT) :
    qbr σ q r = (𝟘, addT (crossO σ q.2 r.2) (crossO σ q.2 r.2)) := by
  apply toH_injective
  rw [toH_qbr, hbr_formula]
  show _ = (⟨𝟘, pc1 (addT (crossO σ q.2 r.2) (crossO σ q.2 r.2)), pc2 (addT (crossO σ q.2 r.2) (crossO σ q.2 r.2)),
    pc3 (addT (crossO σ q.2 r.2) (crossO σ q.2 r.2))⟩ : H4 QStar)
  rw [pc1_add, pc2_add, pc3_add]
  unfold crossO
  rw [pc1_ofP, pc2_ofP, pc3_ofP]
  rfl

/-- Every commutator is pure. -/
theorem isPure_qbr (σ : QStar) (q r : QStar × TT) : IsPure (qbr σ q r) := by
  unfold IsPure
  rw [qbr_eq]

/-- **Pure bracket**: `[(0, x), (0, y)]_H = (0, 2 · crossO σ x y)`; the pure subspace is closed. -/
theorem qbr_pure (σ : QStar) (x y : TT) : qbr σ (𝟘, x) (𝟘, y) = (𝟘, addT (crossO σ x y) (crossO σ x y)) :=
  qbr_eq σ _ _

/-- Scalars are central. -/
theorem qbr_scalar_left (σ c : QStar) (q : QStar × TT) : qbr σ (c, zeroT) q = qzero := by
  apply toH_injective
  rw [toH_qbr, toH_scalar, toH_qzero]
  exact eqH_of_check (valQ σ q q q c) c_hbr_scal

theorem qbr_scalar_right (σ c : QStar) (q : QStar × TT) : qbr σ q (c, zeroT) = qzero := by
  rw [qbr_antisymm, qbr_scalar_left]
  show ((-𝟘, negT zeroT) : QStar × TT) = (𝟘, zeroT)
  rw [neg_zero]
  exact congrArg (Prod.mk 𝟘) (TT_ext fun _ => neg_zero)

/-- **Orientation reversal transports the bracket**: `θ [q, r]_σ = [θ q, θ r]_{−σ}`. -/
theorem qconj_qbr (σ : QStar) (q r : QStar × TT) : qconj (qbr σ q r) = qbr (-σ) (qconj q) (qconj r) := by
  apply toH_injective
  rw [toH_qconj, toH_qbr, toH_qbr, toH_qconj, toH_qconj]
  exact eqH_of_check (valQ σ q r r 𝟘) c_hbr_conj

/-! ## The cross product on `TT` in orthonormal coordinates -/

theorem pc1_crossO (σ : QStar) (x y : TT) : pc1 (crossO σ x y) = (-σ) * crs (pc2 x) (pc3 x) (pc2 y) (pc3 y) := by
  unfold crossO
  rw [pc1_ofP]
theorem pc2_crossO (σ : QStar) (x y : TT) : pc2 (crossO σ x y) = (-σ) * crs (pc3 x) (pc1 x) (pc3 y) (pc1 y) := by
  unfold crossO
  rw [pc2_ofP]
theorem pc3_crossO (σ : QStar) (x y : TT) : pc3 (crossO σ x y) = (-σ) * crs (pc1 x) (pc2 x) (pc1 y) (pc2 y) := by
  unfold crossO
  rw [pc3_ofP]

/-- Symbolic coordinates: `x = (0,1,2)`, `y = (3,4,5)`, `z = (6,7,8)`, `y' = (9,10,11)`, `σ = 12`,
`c = 13`. -/
def vX1 : PE := vv i0
def vX2 : PE := vv i1
def vX3 : PE := vv i2
def vY1 : PE := vv i3
def vY2 : PE := vv i4
def vY3 : PE := vv i5
def vZ1 : PE := vv i6
def vZ2 : PE := vv i7
def vZ3 : PE := vv i8
def vW1 : PE := vv i9
def vW2 : PE := vv i10
def vW3 : PE := vv i11
def vS : PE := vv i12
def vC : PE := vv i13

/-- The generic `−s · (x × y)` in coordinates. -/
def crV (s a1 a2 a3 b1 b2 b3 : PE) : H4 PE :=
  ⟨PE.zero, (-s) * crs a2 a3 b2 b3, (-s) * crs a3 a1 b3 b1, (-s) * crs a1 a2 b1 b2⟩

/-- Valuation `x, y, z, y', σ, c` through orthonormal coordinates. -/
def valT (x y z w : TT) (σ c : QStar) : TreeN → QStar :=
  lookup [pc1 x, pc2 x, pc3 x, pc1 y, pc2 y, pc3 y, pc1 z, pc2 z, pc3 z, pc1 w, pc2 w, pc3 w, σ, c]

theorem c_cr_addR1 : polyCheck ((crV vS vX1 vX2 vX3 (vY1 + vW1) (vY2 + vW2) (vY3 + vW3)).x1)
    ((crV vS vX1 vX2 vX3 vY1 vY2 vY3).x1 + (crV vS vX1 vX2 vX3 vW1 vW2 vW3).x1) = true := by decide +kernel
theorem c_cr_addR2 : polyCheck ((crV vS vX1 vX2 vX3 (vY1 + vW1) (vY2 + vW2) (vY3 + vW3)).x2)
    ((crV vS vX1 vX2 vX3 vY1 vY2 vY3).x2 + (crV vS vX1 vX2 vX3 vW1 vW2 vW3).x2) = true := by decide +kernel
theorem c_cr_addR3 : polyCheck ((crV vS vX1 vX2 vX3 (vY1 + vW1) (vY2 + vW2) (vY3 + vW3)).x3)
    ((crV vS vX1 vX2 vX3 vY1 vY2 vY3).x3 + (crV vS vX1 vX2 vX3 vW1 vW2 vW3).x3) = true := by decide +kernel
theorem c_cr_addL1 : polyCheck ((crV vS (vY1 + vW1) (vY2 + vW2) (vY3 + vW3) vX1 vX2 vX3).x1)
    ((crV vS vY1 vY2 vY3 vX1 vX2 vX3).x1 + (crV vS vW1 vW2 vW3 vX1 vX2 vX3).x1) = true := by decide +kernel
theorem c_cr_addL2 : polyCheck ((crV vS (vY1 + vW1) (vY2 + vW2) (vY3 + vW3) vX1 vX2 vX3).x2)
    ((crV vS vY1 vY2 vY3 vX1 vX2 vX3).x2 + (crV vS vW1 vW2 vW3 vX1 vX2 vX3).x2) = true := by decide +kernel
theorem c_cr_addL3 : polyCheck ((crV vS (vY1 + vW1) (vY2 + vW2) (vY3 + vW3) vX1 vX2 vX3).x3)
    ((crV vS vY1 vY2 vY3 vX1 vX2 vX3).x3 + (crV vS vW1 vW2 vW3 vX1 vX2 vX3).x3) = true := by decide +kernel
theorem c_cr_smulR1 : polyCheck ((crV vS vX1 vX2 vX3 (vC * vY1) (vC * vY2) (vC * vY3)).x1)
    (vC * (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x1) = true := by decide +kernel
theorem c_cr_smulR2 : polyCheck ((crV vS vX1 vX2 vX3 (vC * vY1) (vC * vY2) (vC * vY3)).x2)
    (vC * (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x2) = true := by decide +kernel
theorem c_cr_smulR3 : polyCheck ((crV vS vX1 vX2 vX3 (vC * vY1) (vC * vY2) (vC * vY3)).x3)
    (vC * (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x3) = true := by decide +kernel
theorem c_cr_smulL1 : polyCheck ((crV vS (vC * vY1) (vC * vY2) (vC * vY3) vX1 vX2 vX3).x1)
    (vC * (crV vS vY1 vY2 vY3 vX1 vX2 vX3).x1) = true := by decide +kernel
theorem c_cr_smulL2 : polyCheck ((crV vS (vC * vY1) (vC * vY2) (vC * vY3) vX1 vX2 vX3).x2)
    (vC * (crV vS vY1 vY2 vY3 vX1 vX2 vX3).x2) = true := by decide +kernel
theorem c_cr_smulL3 : polyCheck ((crV vS (vC * vY1) (vC * vY2) (vC * vY3) vX1 vX2 vX3).x3)
    (vC * (crV vS vY1 vY2 vY3 vX1 vX2 vX3).x3) = true := by decide +kernel

theorem crossO_add_right (σ : QStar) (x y w : TT) : crossO σ x (addT y w) = addT (crossO σ x y) (crossO σ x w) := by
  apply pc_ext
  · rw [pc1_add, pc1_crossO, pc1_crossO, pc1_crossO, pc2_add, pc3_add]
    exact polyCheck_sound (valT x y y w σ 𝟘) c_cr_addR1
  · rw [pc2_add, pc2_crossO, pc2_crossO, pc2_crossO, pc3_add, pc1_add]
    exact polyCheck_sound (valT x y y w σ 𝟘) c_cr_addR2
  · rw [pc3_add, pc3_crossO, pc3_crossO, pc3_crossO, pc1_add, pc2_add]
    exact polyCheck_sound (valT x y y w σ 𝟘) c_cr_addR3

theorem crossO_add_left (σ : QStar) (y w x : TT) : crossO σ (addT y w) x = addT (crossO σ y x) (crossO σ w x) := by
  apply pc_ext
  · rw [pc1_add, pc1_crossO, pc1_crossO, pc1_crossO, pc2_add, pc3_add]
    exact polyCheck_sound (valT x y y w σ 𝟘) c_cr_addL1
  · rw [pc2_add, pc2_crossO, pc2_crossO, pc2_crossO, pc3_add, pc1_add]
    exact polyCheck_sound (valT x y y w σ 𝟘) c_cr_addL2
  · rw [pc3_add, pc3_crossO, pc3_crossO, pc3_crossO, pc1_add, pc2_add]
    exact polyCheck_sound (valT x y y w σ 𝟘) c_cr_addL3

theorem crossO_smul_right (σ c : QStar) (x y : TT) : crossO σ x (smulT c y) = smulT c (crossO σ x y) := by
  apply pc_ext
  · rw [pc1_smul, pc1_crossO, pc1_crossO, pc2_smul, pc3_smul]
    exact polyCheck_sound (valT x y y y σ c) c_cr_smulR1
  · rw [pc2_smul, pc2_crossO, pc2_crossO, pc3_smul, pc1_smul]
    exact polyCheck_sound (valT x y y y σ c) c_cr_smulR2
  · rw [pc3_smul, pc3_crossO, pc3_crossO, pc1_smul, pc2_smul]
    exact polyCheck_sound (valT x y y y σ c) c_cr_smulR3

theorem crossO_smul_left (σ c : QStar) (y x : TT) : crossO σ (smulT c y) x = smulT c (crossO σ y x) := by
  apply pc_ext
  · rw [pc1_smul, pc1_crossO, pc1_crossO, pc2_smul, pc3_smul]
    exact polyCheck_sound (valT x y y y σ c) c_cr_smulL1
  · rw [pc2_smul, pc2_crossO, pc2_crossO, pc3_smul, pc1_smul]
    exact polyCheck_sound (valT x y y y σ c) c_cr_smulL2
  · rw [pc3_smul, pc3_crossO, pc3_crossO, pc1_smul, pc2_smul]
    exact polyCheck_sound (valT x y y y σ c) c_cr_smulL3

/-! ## Frame structure constants -/

def e3P : H4 PE := ⟨PE.zero, PE.zero, PE.zero, PE.one⟩
def e1H : H4 PE := ⟨PE.zero, PE.one, PE.zero, PE.zero⟩
def e2H : H4 PE := ⟨PE.zero, PE.zero, PE.one, PE.zero⟩

theorem c_u12 : checkH (crV vS PE.one PE.zero PE.zero PE.zero PE.one PE.zero) (smulH (-vS) e3P) = true := by
  decide +kernel
theorem c_u23 : checkH (crV vS PE.zero PE.one PE.zero PE.zero PE.zero PE.one) (smulH (-vS) e1H) = true := by
  decide +kernel
theorem c_u31 : checkH (crV vS PE.zero PE.zero PE.one PE.one PE.zero PE.zero) (smulH (-vS) e2H) = true := by
  decide +kernel

/-- Valuation with only `σ` (index `12`). -/
def valS1 (σ : QStar) : TreeN → QStar := lookup [𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, σ]

theorem pc1_u1 : pc1 u1 = 𝟙 := pc1_ofP _ _ _
theorem pc2_u1 : pc2 u1 = 𝟘 := pc2_ofP _ _ _
theorem pc3_u1 : pc3 u1 = 𝟘 := pc3_ofP _ _ _
theorem pc1_u2 : pc1 u2 = 𝟘 := pc1_ofP _ _ _
theorem pc2_u2 : pc2 u2 = 𝟙 := pc2_ofP _ _ _
theorem pc3_u2 : pc3 u2 = 𝟘 := pc3_ofP _ _ _
theorem pc1_u3 : pc1 u3 = 𝟘 := pc1_ofP _ _ _
theorem pc2_u3 : pc2 u3 = 𝟘 := pc2_ofP _ _ _
theorem pc3_u3 : pc3 u3 = 𝟙 := pc3_ofP _ _ _

/-- **Structure constants**: `crossO σ u₁ u₂ = −σ u₃`. -/
theorem crossO_u12 (σ : QStar) : crossO σ u1 u2 = smulT (-σ) u3 := by
  have e := eqH_of_check (valS1 σ) c_u12
  apply pc_ext
  · rw [pc1_crossO, pc1_smul, pc2_u1, pc3_u1, pc2_u2, pc3_u2, pc1_u3]
    exact congrArg H4.x1 e
  · rw [pc2_crossO, pc2_smul, pc3_u1, pc1_u1, pc3_u2, pc1_u2, pc2_u3]
    exact congrArg H4.x2 e
  · rw [pc3_crossO, pc3_smul, pc1_u1, pc2_u1, pc1_u2, pc2_u2, pc3_u3]
    exact congrArg H4.x3 e

/-- `crossO σ u₂ u₃ = −σ u₁`. -/
theorem crossO_u23 (σ : QStar) : crossO σ u2 u3 = smulT (-σ) u1 := by
  have e := eqH_of_check (valS1 σ) c_u23
  apply pc_ext
  · rw [pc1_crossO, pc1_smul, pc2_u2, pc3_u2, pc2_u3, pc3_u3, pc1_u1]
    exact congrArg H4.x1 e
  · rw [pc2_crossO, pc2_smul, pc3_u2, pc1_u2, pc3_u3, pc1_u3, pc2_u1]
    exact congrArg H4.x2 e
  · rw [pc3_crossO, pc3_smul, pc1_u2, pc2_u2, pc1_u3, pc2_u3, pc3_u1]
    exact congrArg H4.x3 e

/-- `crossO σ u₃ u₁ = −σ u₂`. -/
theorem crossO_u31 (σ : QStar) : crossO σ u3 u1 = smulT (-σ) u2 := by
  have e := eqH_of_check (valS1 σ) c_u31
  apply pc_ext
  · rw [pc1_crossO, pc1_smul, pc2_u3, pc3_u3, pc2_u1, pc3_u1, pc1_u2]
    exact congrArg H4.x1 e
  · rw [pc2_crossO, pc2_smul, pc3_u3, pc1_u3, pc3_u1, pc1_u1, pc2_u2]
    exact congrArg H4.x2 e
  · rw [pc3_crossO, pc3_smul, pc1_u3, pc2_u3, pc1_u1, pc2_u1, pc3_u2]
    exact congrArg H4.x3 e

/-- Frame brackets: `[(0,u₁),(0,u₂)]_H = (0, −2σ u₃)` (and cyclically). -/
theorem qbr_frame (σ : QStar) :
    qbr σ (𝟘, u1) (𝟘, u2) = (𝟘, addT (smulT (-σ) u3) (smulT (-σ) u3)) ∧
    qbr σ (𝟘, u2) (𝟘, u3) = (𝟘, addT (smulT (-σ) u1) (smulT (-σ) u1)) ∧
    qbr σ (𝟘, u3) (𝟘, u1) = (𝟘, addT (smulT (-σ) u2) (smulT (-σ) u2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [qbr_pure, crossO_u12]
  · rw [qbr_pure, crossO_u23]
  · rw [qbr_pure, crossO_u31]

/-- Structure constants for `σ = +1`: `[(0,u₁),(0,u₂)]_H = (0, −2 u₃)`. -/
theorem qbr_frame_pos : qbr 𝟙 (𝟘, u1) (𝟘, u2) = (𝟘, addT (smulT (-𝟙) u3) (smulT (-𝟙) u3)) := (qbr_frame 𝟙).1

/-- Structure constants for `σ = −1`: `[(0,u₁),(0,u₂)]_H = (0, +2 u₃)`. -/
theorem qbr_frame_neg : qbr (-𝟙) (𝟘, u1) (𝟘, u2) = (𝟘, addT (smulT 𝟙 u3) (smulT 𝟙 u3)) := by
  rw [(qbr_frame (-𝟙)).1, neg_neg]

theorem qbr_e1_e2 (σ : QStar) : qbr σ e1 e2 = (𝟘, addT (smulT (-σ) u3) (smulT (-σ) u3)) := (qbr_frame σ).1

/-- **Noncommutativity** on the frame pair (`σ² = 1`). -/
theorem qbr_e1_e2_ne {σ : QStar} (hσ : σ * σ = 𝟙) : qbr σ e1 e2 ≠ qzero := by
  intro h
  rw [qbr_e1_e2] at h
  have h2 := congrArg (fun q : QStar × TT => pc3 q.2) h
  have h3 : (-σ) * 𝟙 + (-σ) * 𝟙 = 𝟘 := by
    have e : pc3 (addT (smulT (-σ) u3) (smulT (-σ) u3)) = pc3 zeroT := h2
    rw [pc3_add, pc3_smul, pc3_u3, pc3_zero] at e
    exact e
  rw [mul_one] at h3
  have h4 : -σ = -(-σ) := add_eq_zero_iff_eq_neg h3
  exact ne_zero_of_sq_one hσ (neg_eq_zero' (eq_zero_of_eq_neg h4))

/-! ## The cross-product Lie algebra `(TT, crossO σ)` -/

theorem c_cr_anti1 : polyCheck ((crV vS vY1 vY2 vY3 vX1 vX2 vX3).x1) (-(crV vS vX1 vX2 vX3 vY1 vY2 vY3).x1) = true := by
  decide +kernel
theorem c_cr_anti2 : polyCheck ((crV vS vY1 vY2 vY3 vX1 vX2 vX3).x2) (-(crV vS vX1 vX2 vX3 vY1 vY2 vY3).x2) = true := by
  decide +kernel
theorem c_cr_anti3 : polyCheck ((crV vS vY1 vY2 vY3 vX1 vX2 vX3).x3) (-(crV vS vX1 vX2 vX3 vY1 vY2 vY3).x3) = true := by
  decide +kernel

/-- `crossO σ y x = −crossO σ x y`. -/
theorem crossO_anti (σ : QStar) (x y : TT) : crossO σ y x = negT (crossO σ x y) := by
  apply pc_ext
  · rw [pc1_neg, pc1_crossO, pc1_crossO]
    exact polyCheck_sound (valT x y y y σ 𝟘) c_cr_anti1
  · rw [pc2_neg, pc2_crossO, pc2_crossO]
    exact polyCheck_sound (valT x y y y σ 𝟘) c_cr_anti2
  · rw [pc3_neg, pc3_crossO, pc3_crossO]
    exact polyCheck_sound (valT x y y y σ 𝟘) c_cr_anti3

def tX : PE × PE × PE := (vX1, vX2, vX3)
def tY : PE × PE × PE := (vY1, vY2, vY3)
def tZ : PE × PE × PE := (vZ1, vZ2, vZ3)
def tup (h : H4 PE) : PE × PE × PE := (h.x1, h.x2, h.x3)
def crT (s : PE) (a b : PE × PE × PE) : PE × PE × PE := tup (crV s a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2)

theorem c_cr_hom : checkH ⟨PE.zero, (crT vS (crT vS tX tY) tZ).1, (crT vS (crT vS tX tY) tZ).2.1, (crT vS (crT vS tX tY) tZ).2.2⟩
    ⟨PE.zero, (crT vS tX (crT vS tY tZ)).1 + -(crT vS tY (crT vS tX tZ)).1,
      (crT vS tX (crT vS tY tZ)).2.1 + -(crT vS tY (crT vS tX tZ)).2.1,
      (crT vS tX (crT vS tY tZ)).2.2 + -(crT vS tY (crT vS tX tZ)).2.2⟩ = true := by decide +kernel

/-- **Jacobi-type identity** `crossO (crossO x y) z = crossO x (crossO y z) − crossO y (crossO x z)`
(for every `σ`; both sides carry the factor `σ²`). -/
theorem crossO_crossO (σ : QStar) (x y z : TT) :
    crossO σ (crossO σ x y) z = addT (crossO σ x (crossO σ y z)) (negT (crossO σ y (crossO σ x z))) := by
  have e := eqH_of_check (valT x y z z σ 𝟘) c_cr_hom
  apply pc_ext
  · rw [pc1_add, pc1_neg]
    repeat (first | rw [pc1_crossO] | rw [pc2_crossO] | rw [pc3_crossO])
    exact congrArg H4.x1 e
  · rw [pc2_add, pc2_neg]
    repeat (first | rw [pc1_crossO] | rw [pc2_crossO] | rw [pc3_crossO])
    exact congrArg H4.x2 e
  · rw [pc3_add, pc3_neg]
    repeat (first | rw [pc1_crossO] | rw [pc2_crossO] | rw [pc3_crossO])
    exact congrArg H4.x3 e

theorem addT_negT_cancel (x : TT) : addT x (negT x) = zeroT := TT_ext fun _ => add_neg_cancel _

theorem c_cr_jac : checkH ⟨PE.zero,
      (crT vS (crT vS tX tY) tZ).1 + (crT vS (crT vS tY tZ) tX).1 + (crT vS (crT vS tZ tX) tY).1,
      (crT vS (crT vS tX tY) tZ).2.1 + (crT vS (crT vS tY tZ) tX).2.1 + (crT vS (crT vS tZ tX) tY).2.1,
      (crT vS (crT vS tX tY) tZ).2.2 + (crT vS (crT vS tY tZ) tX).2.2 + (crT vS (crT vS tZ tX) tY).2.2⟩
    zeroHP = true := by decide +kernel

/-- The Jacobi identity of `(TT, crossO σ)` (every `σ`). -/
theorem crossO_jacobi (σ : QStar) (x y z : TT) :
    addT (addT (crossO σ (crossO σ x y) z) (crossO σ (crossO σ y z) x)) (crossO σ (crossO σ z x) y) = zeroT := by
  have e := eqH_of_check (valT x y z z σ 𝟘) c_cr_jac
  apply pc_ext
  · rw [pc1_add, pc1_add, pc1_zero]
    repeat (first | rw [pc1_crossO] | rw [pc2_crossO] | rw [pc3_crossO])
    exact congrArg H4.x1 e
  · rw [pc2_add, pc2_add, pc2_zero]
    repeat (first | rw [pc1_crossO] | rw [pc2_crossO] | rw [pc3_crossO])
    exact congrArg H4.x2 e
  · rw [pc3_add, pc3_add, pc3_zero]
    repeat (first | rw [pc1_crossO] | rw [pc2_crossO] | rw [pc3_crossO])
    exact congrArg H4.x3 e

/-! ## The adjoint action on `TT` -/

/-- **The action of pure quaternions**: `adQ σ x = crossO σ x · ∈ LinT`. -/
def adQ (σ : QStar) (x : TT) : LinT where
  fn := fun y => crossO σ x y
  map_add := fun y w => crossO_add_right σ x y w
  map_smul := fun c y => crossO_smul_right σ c x y

theorem c_skew : polyCheck (dot3 (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x1 (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x2
      (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x3 vZ1 vZ2 vZ3)
    (-dot3 vY1 vY2 vY3 (crV vS vX1 vX2 vX3 vZ1 vZ2 vZ3).x1 (crV vS vX1 vX2 vX3 vZ1 vZ2 vZ3).x2
      (crV vS vX1 vX2 vX3 vZ1 vZ2 vZ3).x3) = true := by decide +kernel

/-- **The image is `gT`-skew**: `gT (x × y) z = −gT y (x × z)`. -/
theorem adQ_skew (σ : QStar) (x : TT) : SkewT (adQ σ x) := fun y z => by
  show gT (crossO σ x y) z = -gT y (crossO σ x z)
  rw [gT_pc, gT_pc, pc1_crossO, pc2_crossO, pc3_crossO, pc1_crossO, pc2_crossO, pc3_crossO]
  exact polyCheck_sound (valT x y z z σ 𝟘) c_skew

theorem adQ_add (σ : QStar) (x y : TT) : adQ σ (addT x y) = addL (adQ σ x) (adQ σ y) :=
  LinT_ext fun w => crossO_add_left σ x y w

theorem adQ_smul (σ c : QStar) (x : TT) : adQ σ (smulT c x) = smulL c (adQ σ x) :=
  LinT_ext fun w => crossO_smul_left σ c x w

/-- **Lie homomorphism** (every `σ`): `adQ σ (x × y) = [adQ σ x, adQ σ y]`. -/
theorem adQ_crossO (σ : QStar) (x y : TT) : adQ σ (crossO σ x y) = commL (adQ σ x) (adQ σ y) :=
  LinT_ext fun z => crossO_crossO σ x y z

/-- The explicit inverse on skew operators (orthonormal frame `u₁, u₂, u₃`). -/
def vecOf (σ : QStar) (S : LinT) : TT :=
  ofP ((-σ) * pc3 (S.fn u2)) (σ * pc3 (S.fn u1)) ((-σ) * pc2 (S.fn u1))

theorem c_inv1 : polyCheck ((-vS) * ((-vS) * crs vX1 vX2 PE.zero PE.one)) ((vS * vS) * vX1) = true := by
  decide +kernel
theorem c_inv2 : polyCheck (vS * ((-vS) * crs vX1 vX2 PE.one PE.zero)) ((vS * vS) * vX2) = true := by
  decide +kernel
theorem c_inv3 : polyCheck ((-vS) * ((-vS) * crs vX3 vX1 PE.zero PE.one)) ((vS * vS) * vX3) = true := by
  decide +kernel

/-- `vecOf σ (adQ σ x) = x` (`σ² = 1`). -/
theorem vecOf_adQ {σ : QStar} (hσ : σ * σ = 𝟙) (x : TT) : vecOf σ (adQ σ x) = x := by
  apply pc_ext
  · show pc1 (ofP _ _ _) = _
    rw [pc1_ofP]
    show (-σ) * pc3 (crossO σ x u2) = pc1 x
    rw [pc3_crossO, pc1_u2, pc2_u2]
    have e : (-σ) * ((-σ) * crs (pc1 x) (pc2 x) 𝟘 𝟙) = (σ * σ) * pc1 x :=
      polyCheck_sound (valT x x x x σ 𝟘) c_inv1
    rw [e, hσ, one_mul]
  · show pc2 (ofP _ _ _) = _
    rw [pc2_ofP]
    show σ * pc3 (crossO σ x u1) = pc2 x
    rw [pc3_crossO, pc1_u1, pc2_u1]
    have e : σ * ((-σ) * crs (pc1 x) (pc2 x) 𝟙 𝟘) = (σ * σ) * pc2 x :=
      polyCheck_sound (valT x x x x σ 𝟘) c_inv2
    rw [e, hσ, one_mul]
  · show pc3 (ofP _ _ _) = _
    rw [pc3_ofP]
    show (-σ) * pc2 (crossO σ x u1) = pc3 x
    rw [pc2_crossO, pc3_u1, pc1_u1]
    have e : (-σ) * ((-σ) * crs (pc3 x) (pc1 x) 𝟘 𝟙) = (σ * σ) * pc3 x :=
      polyCheck_sound (valT x x x x σ 𝟘) c_inv3
    rw [e, hσ, one_mul]

/-- **Faithfulness** (`σ² = 1`). -/
theorem adQ_injective {σ : QStar} (hσ : σ * σ = 𝟙) {x y : TT} (h : adQ σ x = adQ σ y) : x = y := by
  rw [← vecOf_adQ hσ x, ← vecOf_adQ hσ y, h]

/-! ## Surjectivity onto `so(TT, gT)` -/

theorem ofP_expand (a b c : QStar) : ofP a b c = addT (addT (smulT a u1) (smulT b u2)) (smulT c u3) := by
  apply pc_ext
  · rw [pc1_ofP, pc1_add, pc1_add, pc1_smul, pc1_smul, pc1_smul, pc1_u1, pc1_u2, pc1_u3, mul_one, mul_zero,
      mul_zero, add_zero, add_zero]
  · rw [pc2_ofP, pc2_add, pc2_add, pc2_smul, pc2_smul, pc2_smul, pc2_u1, pc2_u2, pc2_u3, mul_one, mul_zero,
      mul_zero, add_zero, zero_add]
  · rw [pc3_ofP, pc3_add, pc3_add, pc3_smul, pc3_smul, pc3_smul, pc3_u1, pc3_u2, pc3_u3, mul_one, mul_zero,
      mul_zero, zero_add, zero_add]

/-- A linear map in the orthonormal frame. -/
theorem linT_frame (S : LinT) (y : TT) :
    S.fn y = addT (addT (smulT (pc1 y) (S.fn u1)) (smulT (pc2 y) (S.fn u2))) (smulT (pc3 y) (S.fn u3)) := by
  have e := congrArg S.fn (ofP_expand (pc1 y) (pc2 y) (pc3 y))
  rw [ofP_pc, S.map_add, S.map_add, S.map_smul, S.map_smul, S.map_smul] at e
  exact e

/-- Skewness in the frame: `gT (S a) b = −gT (S b) a`. -/
theorem skew_swap {S : LinT} (hS : SkewT S) (a b : TT) : gT (S.fn a) b = -gT (S.fn b) a := by
  have e : gT (S.fn a) b = -gT a (S.fn b) := hS a b
  rw [e, gT_symm]

theorem skew_diag {S : LinT} (hS : SkewT S) (a : TT) : gT (S.fn a) a = 𝟘 :=
  eq_zero_of_eq_neg (skew_swap hS a a)

/-- Valuation `m₁₂ = pc₁(S u₂)` (index 0), `m₂₃ = pc₂(S u₃)` (1), `y` (3..5), `σ` (12),
`m₁₃ = pc₁(S u₃)` (13). -/
def valFr (S : LinT) (y : TT) (σ : QStar) : TreeN → QStar :=
  lookup [pc1 (S.fn u2), pc2 (S.fn u3), 𝟘, pc1 y, pc2 y, pc3 y, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, σ, pc1 (S.fn u3)]

theorem c_surj1 : polyCheck ((-vS) * crs (vS * -vC) ((-vS) * -vX1) vY2 vY3)
    ((vS * vS) * (vY1 * PE.zero + vY2 * vX1 + vY3 * vC)) = true := by decide +kernel
theorem c_surj2 : polyCheck ((-vS) * crs ((-vS) * -vX1) ((-vS) * -vX2) vY3 vY1)
    ((vS * vS) * (vY1 * -vX1 + vY2 * PE.zero + vY3 * vX2)) = true := by decide +kernel
theorem c_surj3 : polyCheck ((-vS) * crs ((-vS) * -vX2) (vS * -vC) vY1 vY2)
    ((vS * vS) * (vY1 * -vC + vY2 * -vX2 + vY3 * PE.zero)) = true := by decide +kernel

/-- **Surjectivity onto all `gT`-skew endomorphisms** with the explicit inverse `vecOf σ`
(`σ² = 1`): every skew `S` equals `adQ σ (vecOf σ S)`. -/
theorem adQ_vecOf {σ : QStar} (hσ : σ * σ = 𝟙) {S : LinT} (hS : SkewT S) : adQ σ (vecOf σ S) = S := by
  have p11 : pc1 (S.fn u1) = 𝟘 := ((pc_gT (S.fn u1)).1).trans (skew_diag hS u1)
  have p22 : pc2 (S.fn u2) = 𝟘 := ((pc_gT (S.fn u2)).2.1).trans (skew_diag hS u2)
  have p33 : pc3 (S.fn u3) = 𝟘 := ((pc_gT (S.fn u3)).2.2).trans (skew_diag hS u3)
  have p21 : pc2 (S.fn u1) = -pc1 (S.fn u2) := by
    rw [(pc_gT (S.fn u1)).2.1, (pc_gT (S.fn u2)).1]
    exact skew_swap hS u1 u2
  have p31 : pc3 (S.fn u1) = -pc1 (S.fn u3) := by
    rw [(pc_gT (S.fn u1)).2.2, (pc_gT (S.fn u3)).1]
    exact skew_swap hS u1 u3
  have p32 : pc3 (S.fn u2) = -pc2 (S.fn u3) := by
    rw [(pc_gT (S.fn u2)).2.2, (pc_gT (S.fn u3)).2.1]
    exact skew_swap hS u2 u3
  apply LinT_ext
  intro y
  show crossO σ (vecOf σ S) y = S.fn y
  rw [linT_frame S y]
  unfold vecOf
  apply pc_ext
  · rw [pc1_crossO, pc2_ofP, pc3_ofP, pc1_add, pc1_add, pc1_smul, pc1_smul, pc1_smul, p31, p21, p11]
    have e : (-σ) * crs (σ * -pc1 (S.fn u3)) ((-σ) * -pc1 (S.fn u2)) (pc2 y) (pc3 y) =
        (σ * σ) * (pc1 y * 𝟘 + pc2 y * pc1 (S.fn u2) + pc3 y * pc1 (S.fn u3)) :=
      polyCheck_sound (valFr S y σ) c_surj1
    rw [e, hσ, one_mul]
  · rw [pc2_crossO, pc3_ofP, pc1_ofP, pc2_add, pc2_add, pc2_smul, pc2_smul, pc2_smul, p21, p32, p22]
    have e : (-σ) * crs ((-σ) * -pc1 (S.fn u2)) ((-σ) * -pc2 (S.fn u3)) (pc3 y) (pc1 y) =
        (σ * σ) * (pc1 y * -pc1 (S.fn u2) + pc2 y * 𝟘 + pc3 y * pc2 (S.fn u3)) :=
      polyCheck_sound (valFr S y σ) c_surj2
    rw [e, hσ, one_mul]
  · rw [pc3_crossO, pc1_ofP, pc2_ofP, pc3_add, pc3_add, pc3_smul, pc3_smul, pc3_smul, p32, p31, p33]
    have e : (-σ) * crs ((-σ) * -pc2 (S.fn u3)) (σ * -pc1 (S.fn u3)) (pc1 y) (pc2 y) =
        (σ * σ) * (pc1 y * -pc1 (S.fn u3) + pc2 y * -pc2 (S.fn u3) + pc3 y * 𝟘) :=
      polyCheck_sound (valFr S y σ) c_surj3
    rw [e, hσ, one_mul]

/-- **`adQ σ` is a bijection from `TT` onto the `gT`-skew endomorphisms** (`σ² = 1`). -/
theorem adQ_bijective {σ : QStar} (hσ : σ * σ = 𝟙) :
    (∀ x, SkewT (adQ σ x)) ∧ (∀ x y, adQ σ x = adQ σ y → x = y) ∧
    (∀ S : LinT, SkewT S → ∃ x, adQ σ x = S) :=
  ⟨adQ_skew σ, fun _ _ h => adQ_injective hσ h, fun S hS => ⟨vecOf σ S, adQ_vecOf hσ hS⟩⟩

/-! ## Normalisation: `ad_H = 2 · adQ σ` -/

/-- The pure part of the quaternion bracket is twice the action: `[(0,x),(0,y)]_H = (0, 2 adQ σ x y)`. -/
theorem qbr_pure_ad (σ : QStar) (x y : TT) :
    (qbr σ (𝟘, x) (𝟘, y)).2 = addT ((adQ σ x).fn y) ((adQ σ x).fn y) := by
  rw [qbr_pure]
  rfl

theorem h2_double (a : QStar) : h2 * (a + a) = a := by
  rw [left_distrib, ← right_distrib, h2_add, one_mul]

theorem smulT_h2_double (x : TT) : smulT h2 (addT x x) = x := TT_ext fun _ => h2_double _

/-- **`½ ad_H` convention**: `adQ σ (½ [x, y]_H) = [adQ σ x, adQ σ y]` (every `σ`). -/
theorem adQ_half_bracket (σ : QStar) (x y : TT) :
    adQ σ (smulT h2 (qbr σ (𝟘, x) (𝟘, y)).2) = commL (adQ σ x) (adQ σ y) := by
  rw [qbr_pure]
  show adQ σ (smulT h2 (addT (crossO σ x y) (crossO σ x y))) = _
  rw [smulT_h2_double, adQ_crossO]

theorem crossO_u12_ne (σ : QStar) (hσ : σ ≠ 𝟘) : crossO σ u1 u2 ≠ zeroT := by
  intro h
  rw [crossO_u12] at h
  have e := congrArg pc3 h
  rw [pc3_smul, pc3_u3, pc3_zero, mul_one] at e
  exact hσ (neg_eq_zero' e)

/-- **Normalisation gate**: with the *unscaled* bracket the action is **not** a homomorphism:
`adQ σ ([e₁, e₂]_H).2 ≠ [adQ σ u₁, adQ σ u₂]` (`σ² = 1`). -/
theorem adQ_unscaled_fails {σ : QStar} (hσ : σ * σ = 𝟙) :
    adQ σ (qbr σ e1 e2).2 ≠ commL (adQ σ u1) (adQ σ u2) := by
  intro h
  rw [← adQ_crossO, qbr_eq] at h
  have e : addT (crossO σ u1 u2) (crossO σ u1 u2) = crossO σ u1 u2 := adQ_injective hσ h
  apply crossO_u12_ne σ (ne_zero_of_sq_one hσ)
  apply TT_ext
  intro i
  have ei' : (crossO σ u1 u2).1 i + (crossO σ u1 u2).1 i = (crossO σ u1 u2).1 i :=
    congrArg (fun t : TT => t.1 i) e
  exact add_left_cancel (ei'.trans (add_zero _).symm)

/-! ## Orientation reversal on pure vectors -/

theorem c_orient1 : polyCheck ((crV (-vS) (-vX1) (-vX2) (-vX3) (-vY1) (-vY2) (-vY3)).x1)
    (-(crV vS vX1 vX2 vX3 vY1 vY2 vY3).x1) = true := by decide +kernel
theorem c_orient2 : polyCheck ((crV (-vS) (-vX1) (-vX2) (-vX3) (-vY1) (-vY2) (-vY3)).x2)
    (-(crV vS vX1 vX2 vX3 vY1 vY2 vY3).x2) = true := by decide +kernel
theorem c_orient3 : polyCheck ((crV (-vS) (-vX1) (-vX2) (-vX3) (-vY1) (-vY2) (-vY3)).x3)
    (-(crV vS vX1 vX2 vX3 vY1 vY2 vY3).x3) = true := by decide +kernel

/-- **`x ↦ −x` is a Lie isomorphism `(TT, crossO σ) → (TT, crossO (−σ))`**. -/
theorem negT_crossO (σ : QStar) (x y : TT) : negT (crossO σ x y) = crossO (-σ) (negT x) (negT y) := by
  apply pc_ext
  · rw [pc1_neg, pc1_crossO, pc1_crossO, pc2_neg, pc3_neg, pc2_neg, pc3_neg]
    exact (polyCheck_sound (valT x y y y σ 𝟘) c_orient1).symm
  · rw [pc2_neg, pc2_crossO, pc2_crossO, pc3_neg, pc1_neg, pc3_neg, pc1_neg]
    exact (polyCheck_sound (valT x y y y σ 𝟘) c_orient2).symm
  · rw [pc3_neg, pc3_crossO, pc3_crossO, pc1_neg, pc2_neg, pc1_neg, pc2_neg]
    exact (polyCheck_sound (valT x y y y σ 𝟘) c_orient3).symm

theorem negT_negT (x : TT) : negT (negT x) = x := TT_ext fun _ => neg_neg _

/-- The orientation map is an involutive bijection. -/
theorem orient_iso (σ : QStar) :
    (∀ x y, negT (crossO σ x y) = crossO (-σ) (negT x) (negT y)) ∧ (∀ x, negT (negT x) = x) :=
  ⟨negT_crossO σ, negT_negT⟩

/-- The two orientations differ on the frame: `crossO 1 u₁ u₂ ≠ crossO (−1) u₁ u₂`. -/
theorem crossO_orientations_differ : crossO 𝟙 u1 u2 ≠ crossO (-𝟙) u1 u2 := by
  intro h
  rw [crossO_u12, crossO_u12, neg_neg] at h
  have e := congrArg pc3 h
  rw [pc3_smul, pc3_smul, pc3_u3, mul_one, mul_one] at e
  exact ne_neg_self one_ne_zero' e.symm

/-! ## D2: skew operators inside the trace-zero Lie algebra -/

theorem one_sq : (𝟙 : QStar) * 𝟙 = 𝟙 := one_mul _

/-- Skew operators are closed under the commutator. -/
theorem skewT_commL {S U : LinT} (hS : SkewT S) (hU : SkewT U) : SkewT (commL S U) := by
  rw [← adQ_vecOf one_sq hS, ← adQ_vecOf one_sq hU, ← adQ_crossO]
  exact adQ_skew _ _

theorem skewT_traceZero {S : LinT} (hS : SkewT S) : TraceZero S := trace_zero_of_skew hS

theorem c_gTadd : polyCheck (dot3 (vC * vX1 + vS * vX1) (vC * vX2 + vS * vX2) (vC * vX3 + vS * vX3) vX1 vX2 vX3)
    ((vC + vS) * dot3 vX1 vX2 vX3 vX1 vX2 vX3) = true := by decide +kernel

theorem gT_comb (a b : QStar) (f : TT) : gT (addT (smulT a f) (smulT b f)) f = (a + b) * gT f f := by
  rw [gT_pc, gT_pc, pc1_add, pc2_add, pc3_add, pc1_smul, pc1_smul, pc2_smul, pc2_smul, pc3_smul, pc3_smul]
  exact polyCheck_sound (valT f f f f b a) c_gTadd

theorem c_four : polyCheck (((PE.one + PE.one + PE.one) * PE.one + -PE.one) * (PE.one + PE.one))
    ((PE.one + PE.one) * (PE.one + PE.one)) = true := by decide +kernel

/-- **Strictness**: the trace-zero operator `S(fT_a, β)` with `β = (1, 0, 0)` is not skew. -/
theorem sOf_not_skew : TraceZero (sOf (fT t3a) (mkD 𝟙 𝟘 𝟘)) ∧ ¬ SkewT (sOf (fT t3a) (mkD 𝟙 𝟘 𝟘)) := by
  refine ⟨trT_sOf _ _, fun hS => ?_⟩
  have h0 := skew_diag hS (fT t3a)
  have e1 : (mkD 𝟙 𝟘 𝟘).fn (fT t3a) = 𝟙 := cl_mkD_a 𝟙 𝟘 𝟘
  have e2 : (sOf (fT t3a) (mkD 𝟙 𝟘 𝟘)).fn (fT t3a) =
      addT (smulT ((𝟙 + 𝟙 + 𝟙) * 𝟙) (fT t3a)) (smulT (-𝟙) (fT t3a)) := by
    show addT (smulT (𝟙 + 𝟙 + 𝟙) (smulT ((mkD 𝟙 𝟘 𝟘).fn (fT t3a)) (fT t3a)))
      (smulT (-((mkD 𝟙 𝟘 𝟘).fn (fT t3a))) (fT t3a)) = _
    rw [e1]
    exact TT_ext fun _ => congrArg (· + _) (mul_assoc _ _ _).symm
  rw [e2, gT_comb, gT_fT_aa] at h0
  have e3 : ((𝟙 + 𝟙 + 𝟙) * 𝟙 + -𝟙) * (𝟙 + 𝟙) = ((𝟙 : QStar) + 𝟙) * (𝟙 + 𝟙) :=
    polyCheck_sound (lookup ([] : List QStar)) c_four
  rw [e3] at h0
  exact mul_ne_zero' two_ne_zero' two_ne_zero' h0

/-- `SkewT` is a **proper** subfamily of the trace-zero endomorphisms. -/
theorem traceZero_ne_skew : (∀ S : LinT, SkewT S → TraceZero S) ∧ ∃ S : LinT, TraceZero S ∧ ¬ SkewT S :=
  ⟨fun _ h => skewT_traceZero h, ⟨_, sOf_not_skew⟩⟩

/-! ## D4: response-induced transverse derivations lie in the three-dimensional skew algebra -/

/-- Every transverse block `ttT M` of a skew response operator lies in `adQ σ (TT)` (`σ² = 1`), with
the explicit preimage `vecOf σ (ttT M)`. -/
theorem ttT_mem_adQ {σ : QStar} (hσ : σ * σ = 𝟙) {M : COp four} (hM : IsSkewC M) :
    adQ σ (vecOf σ (ttT M)) = ttT M := adQ_vecOf hσ (ttT_skew hM)

/-- In particular for every mandatory historical commutator `J_{ij}`. -/
theorem histJ_ttT_mem_adQ {σ : QStar} (hσ : σ * σ = 𝟙) (i j : Child four) :
    adQ σ (vecOf σ (ttT (histJ i j))) = ttT (histJ i j) := ttT_mem_adQ hσ (histJ_skew i j)

/-- The skew algebra acts by derivations: `derivZ (adQ σ x)` is a derivation of the oriented Zorn
product for every `x` (and `σ`). -/
theorem adQ_derivation (σ : QStar) (x : TT) : IsDerivation (derivZ (adQ σ x)) :=
  (derivZ_iff _).mpr (trace_zero_of_skew (adQ_skew σ x))

/-- `x ↦ derivZ (adQ σ x)` is a faithful Lie homomorphism `(TT, crossO σ) → Der(Z₄)` (`σ² = 1`). -/
theorem adQ_derivZ_hom {σ : QStar} (hσ : σ * σ = 𝟙) :
    (∀ x y, derivZ (adQ σ (crossO σ x y)) = commD (derivZ (adQ σ x)) (derivZ (adQ σ y))) ∧
    (∀ x y, derivZ (adQ σ x) = derivZ (adQ σ y) → x = y) :=
  ⟨fun x y => by rw [adQ_crossO, derivZ_commL],
   fun _ _ h => adQ_injective hσ (derivZ_injective h)⟩

/-! ## D4 (continued): the transverse blocks of skew child operators exhaust `so(TT, gT)` -/

/-- Certificate for `(x × y) × z = σ² (gT x z · y − gT y z · x)` (first coordinate). -/
theorem c_bac1 : polyCheck
    ((crV vS (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x1 (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x2
      (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x3 vZ1 vZ2 vZ3).x1)
    ((vS * vS) * (dot3 vX1 vX2 vX3 vZ1 vZ2 vZ3 * vY1 + -(dot3 vY1 vY2 vY3 vZ1 vZ2 vZ3 * vX1))) = true := by
  decide +kernel
theorem c_bac2 : polyCheck
    ((crV vS (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x1 (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x2
      (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x3 vZ1 vZ2 vZ3).x2)
    ((vS * vS) * (dot3 vX1 vX2 vX3 vZ1 vZ2 vZ3 * vY2 + -(dot3 vY1 vY2 vY3 vZ1 vZ2 vZ3 * vX2))) = true := by
  decide +kernel
theorem c_bac3 : polyCheck
    ((crV vS (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x1 (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x2
      (crV vS vX1 vX2 vX3 vY1 vY2 vY3).x3 vZ1 vZ2 vZ3).x3)
    ((vS * vS) * (dot3 vX1 vX2 vX3 vZ1 vZ2 vZ3 * vY3 + -(dot3 vY1 vY2 vY3 vZ1 vZ2 vZ3 * vX3))) = true := by
  decide +kernel

/-- **Double cross product** (`σ² = 1`): `(x × y) × z = gT x z · y − gT y z · x`. -/
theorem crossO_bac {σ : QStar} (hσ : σ * σ = 𝟙) (x y z : TT) :
    crossO σ (crossO σ x y) z = addT (smulT (gT x z) y) (negT (smulT (gT y z) x)) := by
  apply pc_ext
  · rw [pc1_add, pc1_neg, pc1_smul, pc1_smul, gT_pc, gT_pc, pc1_crossO, pc2_crossO, pc3_crossO]
    have e : (-σ) * crs ((-σ) * crs (pc3 x) (pc1 x) (pc3 y) (pc1 y)) ((-σ) * crs (pc1 x) (pc2 x) (pc1 y) (pc2 y))
        (pc2 z) (pc3 z) = σ * σ * (dot3 (pc1 x) (pc2 x) (pc3 x) (pc1 z) (pc2 z) (pc3 z) * pc1 y +
          -(dot3 (pc1 y) (pc2 y) (pc3 y) (pc1 z) (pc2 z) (pc3 z) * pc1 x)) :=
      polyCheck_sound (valT x y z z σ 𝟘) c_bac1
    rw [hσ, one_mul] at e
    exact e
  · rw [pc2_add, pc2_neg, pc2_smul, pc2_smul, gT_pc, gT_pc, pc2_crossO, pc3_crossO, pc1_crossO]
    have e : (-σ) * crs ((-σ) * crs (pc1 x) (pc2 x) (pc1 y) (pc2 y)) ((-σ) * crs (pc2 x) (pc3 x) (pc2 y) (pc3 y))
        (pc3 z) (pc1 z) = σ * σ * (dot3 (pc1 x) (pc2 x) (pc3 x) (pc1 z) (pc2 z) (pc3 z) * pc2 y +
          -(dot3 (pc1 y) (pc2 y) (pc3 y) (pc1 z) (pc2 z) (pc3 z) * pc2 x)) :=
      polyCheck_sound (valT x y z z σ 𝟘) c_bac2
    rw [hσ, one_mul] at e
    exact e
  · rw [pc3_add, pc3_neg, pc3_smul, pc3_smul, gT_pc, gT_pc, pc3_crossO, pc1_crossO, pc2_crossO]
    have e : (-σ) * crs ((-σ) * crs (pc2 x) (pc3 x) (pc2 y) (pc3 y)) ((-σ) * crs (pc3 x) (pc1 x) (pc3 y) (pc1 y))
        (pc1 z) (pc2 z) = σ * σ * (dot3 (pc1 x) (pc2 x) (pc3 x) (pc1 z) (pc2 z) (pc3 z) * pc3 y +
          -(dot3 (pc1 y) (pc2 y) (pc3 y) (pc1 z) (pc2 z) (pc3 z) * pc3 x)) :=
      polyCheck_sound (valT x y z z σ 𝟘) c_bac3
    rw [hσ, one_mul] at e
    exact e

/-- The transverse block of a child wedge of two transverse vectors:
`ttT (p ∧ q) x = gT q x · p − gT p x · q`. -/
theorem ttT_cwedge (p q x : TT) :
    (ttT (cwedge p.1 q.1)).fn x = addT (smulT (gT q x) p) (negT (smulT (gT p x) q)) := by
  have hv : cact (cwedge p.1 q.1) x.1 = (addT (smulT (gT q x) p) (negT (smulT (gT p x) q))).1 :=
    funext fun i => by
      rw [cact_cwedge]
      show _ = gT q x * p.1 i + -(gT p x * q.1 i)
      rw [mul_comm (p.1 i), mul_comm (q.1 i)]
      rfl
  apply Subtype.ext
  show projS (cact (cwedge p.1 q.1) (projS x.1)) = _
  rw [projS_of_inS lt04' x.2, hv, projS_of_inS lt04' (addT (smulT (gT q x) p) (negT (smulT (gT p x) q))).2]

/-- **Wedges realise the cross-product action** (`σ² = 1`): `ttT (a ∧ b) = adQ σ (b × a)`. -/
theorem ttT_cwedge_adQ {σ : QStar} (hσ : σ * σ = 𝟙) (a b : TT) :
    ttT (cwedge a.1 b.1) = adQ σ (crossO σ b a) :=
  LinT_ext fun x => (ttT_cwedge a b x).trans (crossO_bac hσ b a x).symm

theorem cact_opAdd (M N : COp four) (y : CV four) :
    cact (fun i j => M i j + N i j) y = addV (cact M y) (cact N y) :=
  funext fun i => (sumC_congr fun j => right_distrib (M i j) (N i j) (y j)).trans (sumC_add _ _ _)

/-- `ttT` is additive in the child operator. -/
theorem ttT_opAdd (M N : COp four) : ttT (fun i j => M i j + N i j) = addL (ttT M) (ttT N) :=
  LinT_ext fun x => Subtype.ext (by
    show projS (cact (fun i j => M i j + N i j) (projS x.1)) =
      addV (projS (cact M (projS x.1))) (projS (cact N (projS x.1)))
    rw [cact_opAdd, projS_addV])

/-- The three explicit transverse pairs `(aₖ, bₖ)` with `Σ bₖ × aₖ = y` (`σ² = 1`). -/
def liftB1 (σ : QStar) (y : TT) : TT := ofP 𝟘 𝟘 (σ * pc1 y)
def liftB2 (σ : QStar) (y : TT) : TT := ofP (σ * pc2 y) 𝟘 𝟘
def liftB3 (σ : QStar) (y : TT) : TT := ofP 𝟘 (σ * pc3 y) 𝟘

/-- **The explicit skew child operator** `M_y = u₂ ∧ b₁ + u₃ ∧ b₂ + u₁ ∧ b₃`. -/
def liftC (σ : QStar) (y : TT) : COp four := fun i j =>
  (cwedge u2.1 (liftB1 σ y).1 i j + cwedge u3.1 (liftB2 σ y).1 i j) + cwedge u1.1 (liftB3 σ y).1 i j

theorem liftC_skew (σ : QStar) (y : TT) : IsSkewC (liftC σ y) := fun i j => by
  show (cwedge u2.1 (liftB1 σ y).1 i j + cwedge u3.1 (liftB2 σ y).1 i j) + cwedge u1.1 (liftB3 σ y).1 i j =
    -((cwedge u2.1 (liftB1 σ y).1 j i + cwedge u3.1 (liftB2 σ y).1 j i) + cwedge u1.1 (liftB3 σ y).1 j i)
  rw [cwedge_skew u2.1 _ i j, cwedge_skew u3.1 _ i j, cwedge_skew u1.1 _ i j, neg_add, neg_add]

def sV : PE := vv i0
def pV1 : PE := vv i1
def pV2 : PE := vv i2
def pV3 : PE := vv i3

theorem c_lift1 : polyCheck ((-sV) * crs PE.zero (sV * pV1) PE.one PE.zero +
    (-sV) * crs PE.zero PE.zero PE.zero PE.one + (-sV) * crs (sV * pV3) PE.zero PE.zero PE.zero)
    ((sV * sV) * pV1) = true := by decide +kernel
theorem c_lift2 : polyCheck ((-sV) * crs (sV * pV1) PE.zero PE.zero PE.zero +
    (-sV) * crs PE.zero (sV * pV2) PE.one PE.zero + (-sV) * crs PE.zero PE.zero PE.zero PE.one)
    ((sV * sV) * pV2) = true := by decide +kernel
theorem c_lift3 : polyCheck ((-sV) * crs PE.zero PE.zero PE.zero PE.one +
    (-sV) * crs (sV * pV2) PE.zero PE.zero PE.zero + (-sV) * crs PE.zero (sV * pV3) PE.one PE.zero)
    ((sV * sV) * pV3) = true := by decide +kernel

theorem lift_sum {σ : QStar} (hσ : σ * σ = 𝟙) (y : TT) :
    addT (addT (crossO σ (liftB1 σ y) u2) (crossO σ (liftB2 σ y) u3)) (crossO σ (liftB3 σ y) u1) = y := by
  unfold liftB1 liftB2 liftB3
  apply pc_ext
  · rw [pc1_add, pc1_add, pc1_crossO, pc1_crossO, pc1_crossO, pc2_ofP, pc3_ofP, pc2_ofP, pc3_ofP, pc2_ofP,
      pc3_ofP, pc2_u2, pc3_u2, pc2_u3, pc3_u3, pc2_u1, pc3_u1]
    have e : (-σ) * crs 𝟘 (σ * pc1 y) 𝟙 𝟘 + (-σ) * crs 𝟘 𝟘 𝟘 𝟙 + (-σ) * crs (σ * pc3 y) 𝟘 𝟘 𝟘 =
        σ * σ * pc1 y := polyCheck_sound (lookup [σ, pc1 y, pc2 y, pc3 y]) c_lift1
    rw [hσ, one_mul] at e
    exact e
  · rw [pc2_add, pc2_add, pc2_crossO, pc2_crossO, pc2_crossO, pc3_ofP, pc1_ofP, pc3_ofP, pc1_ofP, pc3_ofP,
      pc1_ofP, pc3_u2, pc1_u2, pc3_u3, pc1_u3, pc3_u1, pc1_u1]
    have e : (-σ) * crs (σ * pc1 y) 𝟘 𝟘 𝟘 + (-σ) * crs 𝟘 (σ * pc2 y) 𝟙 𝟘 + (-σ) * crs 𝟘 𝟘 𝟘 𝟙 =
        σ * σ * pc2 y := polyCheck_sound (lookup [σ, pc1 y, pc2 y, pc3 y]) c_lift2
    rw [hσ, one_mul] at e
    exact e
  · rw [pc3_add, pc3_add, pc3_crossO, pc3_crossO, pc3_crossO, pc1_ofP, pc2_ofP, pc1_ofP, pc2_ofP, pc1_ofP,
      pc2_ofP, pc1_u2, pc2_u2, pc1_u3, pc2_u3, pc1_u1, pc2_u1]
    have e : (-σ) * crs 𝟘 𝟘 𝟘 𝟙 + (-σ) * crs (σ * pc2 y) 𝟘 𝟘 𝟘 + (-σ) * crs 𝟘 (σ * pc3 y) 𝟙 𝟘 =
        σ * σ * pc3 y := polyCheck_sound (lookup [σ, pc1 y, pc2 y, pc3 y]) c_lift3
    rw [hσ, one_mul] at e
    exact e

/-- `ttT (M_y) = adQ σ y` (`σ² = 1`). -/
theorem ttT_liftC {σ : QStar} (hσ : σ * σ = 𝟙) (y : TT) : ttT (liftC σ y) = adQ σ y := by
  show ttT (fun i j => (fun i j => cwedge u2.1 (liftB1 σ y).1 i j + cwedge u3.1 (liftB2 σ y).1 i j) i j +
    cwedge u1.1 (liftB3 σ y).1 i j) = _
  rw [ttT_opAdd, ttT_opAdd, ttT_cwedge_adQ hσ, ttT_cwedge_adQ hσ, ttT_cwedge_adQ hσ, ← adQ_add, ← adQ_add,
    lift_sum hσ]

/-- **D4 equality**: every `gT`-skew transverse endomorphism is the transverse block of a skew child
operator, with the explicit preimage `liftC σ (vecOf σ S)` (`σ² = 1`). -/
theorem ttT_surjective_skew {σ : QStar} (hσ : σ * σ = 𝟙) {S : LinT} (hS : SkewT S) :
    IsSkewC (liftC σ (vecOf σ S)) ∧ ttT (liftC σ (vecOf σ S)) = S :=
  ⟨liftC_skew σ _, (ttT_liftC hσ _).trans (adQ_vecOf hσ hS)⟩

/-- **The image of skew child operators under `ttT` is exactly `so(TT, gT)`.** -/
theorem ttT_image_eq_skew (S : LinT) : SkewT S ↔ ∃ M : COp four, IsSkewC M ∧ ttT M = S :=
  ⟨fun hS => ⟨liftC 𝟙 (vecOf 𝟙 S), ttT_surjective_skew (mul_one 𝟙) hS⟩,
   fun ⟨_, hM, e⟩ => e ▸ ttT_skew hM⟩

end Quat
end LocalStar
end
