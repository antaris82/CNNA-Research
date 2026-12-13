module

public import LocalStar.HistTransverse

@[expose] public section

/-!
# Task 38, Phase B — the historical transverse image as a Lie subalgebra of the Zorn derivations

Carrier: `LinT` with the existing bracket `commL`; target: the existing fourteen-parameter carrier
`DerParam` of `QStar`-linear derivations of `Zorn.zmul` (`ZornDerivationCompleteness`).

* `HistSpan` (Phase A, `= SkewT`) is closed under `commL` (`histSpan_commL`).
* **Bracket table** of the actual-history basis (`σ = +1`, coefficients exact in `QStar`, `¼ = h2·h2`):
  `[H₁₂, H₁₃] = ¼(−H₁₂ + H₁₃ + 3H₂₃)`, `[H₁₂, H₂₃] = ¼(−H₁₂ − 3H₁₃ − H₂₃)`,
  `[H₁₃, H₂₃] = ¼(3H₁₂ + H₁₃ − H₂₃)` (`bracket_12_13`, `bracket_12_23`, `bracket_13_23`).
* **Quaternion comparison** at `σ = +1`: `[H(i,j), H(k,l)] = adQ 1 (½ [(0,v_{ij}), (0,v_{kl})]_H)`
  with the actual-history vectors `v_{ij}` (`histT_bracket_quat`); the unscaled quaternion bracket
  gives exactly twice the commutator (`histT_bracket_unscaled`) and is therefore not the correct
  normalisation (`histT_unscaled_ne`).
* **Derivation embedding** `S ↦ derivZ S`: `histDer S = (S, 0, 0)` has derivation `derivZ S`
  (`histDer_der`), every `derivZ S` with `HistSpan S` is a `QStar`-linear derivation
  (`histSpan_linearDerivation`), the embedding is faithful (`histDer_injective`) and
  bracket-preserving both in `DerParam` (`histDer_bracket`) and as maps (`derivZ_commL`).
* **Image in `DerParam` coordinates**: exactly `nu = 0`, `be = 0`, `SkewT S` (`histImage_iff`).
* **Properness**: `(0, u₁, 0)` and the trace-zero non-skew `(sOf(fT a, mkD 1 0 0), 0, 0)` are not in
  the image (`histImage_proper_nu`, `histImage_proper_S`); the image is **not an ideal**
  (`histImage_not_ideal`: `[histDer H₁₂, (0, u₁, 0)]` has `nu ≠ 0`).
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace HistLie

open Zorn Quat PolyId

/-! ## Bracket closure and bracket table -/

/-- `HistSpan` is closed under the existing commutator `commL`. -/
theorem histSpan_commL {S U : LinT} (hS : HistSpan S) (hU : HistSpan U) : HistSpan (commL S U) :=
  (histSpan_iff _).mpr (skewT_commL ((histSpan_iff _).mp hS) ((histSpan_iff _).mp hU))

theorem eq_half {a b t : QStar} (ha : a = t) (hb : b = (h2 + h2) * t) : a = b := ha.trans (half2 hb).symm

section CertsB
local notation "o" => PE.one
local notation "z" => PE.zero
local notation "qq" => hlH * hlH

def vc1 (a b c : PE) : PE := a * -hlH + b * z + c * -hlH
def vc2 (a b c : PE) : PE := a * hlH + b * -hlH + c * z
def vc3 (a b c : PE) : PE := a * z + b * hlH + c * -hlH

/- `[H₁₂, H₁₃]`: `crossO 1 x₁₂ x₁₃ = (−¼, −¼, −¼)`. -/
theorem cb1_l1 : polyCheck ((-o) * crs hlH z (-hlH) hlH) (-qq) = true := by decide +kernel
theorem cb1_l2 : polyCheck ((-o) * crs z (-hlH) hlH z) (-qq) = true := by decide +kernel
theorem cb1_l3 : polyCheck ((-o) * crs (-hlH) hlH z (-hlH)) (-qq) = true := by decide +kernel
theorem cb1_r1 : polyCheck (vc1 (-qq) qq ((o + o + o) * qq)) ((hlH + hlH) * -qq) = true := by decide +kernel
theorem cb1_r2 : polyCheck (vc2 (-qq) qq ((o + o + o) * qq)) ((hlH + hlH) * -qq) = true := by decide +kernel
theorem cb1_r3 : polyCheck (vc3 (-qq) qq ((o + o + o) * qq)) ((hlH + hlH) * -qq) = true := by decide +kernel

/- `[H₁₂, H₂₃]`: `crossO 1 x₁₂ x₂₃ = (¼, ¼, −¼)`. -/
theorem cb2_l1 : polyCheck ((-o) * crs hlH z z (-hlH)) qq = true := by decide +kernel
theorem cb2_l2 : polyCheck ((-o) * crs z (-hlH) (-hlH) (-hlH)) qq = true := by decide +kernel
theorem cb2_l3 : polyCheck ((-o) * crs (-hlH) hlH (-hlH) z) (-qq) = true := by decide +kernel
theorem cb2_r1 : polyCheck (vc1 (-qq) (-((o + o + o) * qq)) (-qq)) ((hlH + hlH) * qq) = true := by
  decide +kernel
theorem cb2_r2 : polyCheck (vc2 (-qq) (-((o + o + o) * qq)) (-qq)) ((hlH + hlH) * qq) = true := by
  decide +kernel
theorem cb2_r3 : polyCheck (vc3 (-qq) (-((o + o + o) * qq)) (-qq)) ((hlH + hlH) * -qq) = true := by
  decide +kernel

/- `[H₁₃, H₂₃]`: `crossO 1 x₁₃ x₂₃ = (−¼, ¼, ¼)`. -/
theorem cb3_l1 : polyCheck ((-o) * crs (-hlH) hlH z (-hlH)) (-qq) = true := by decide +kernel
theorem cb3_l2 : polyCheck ((-o) * crs hlH z (-hlH) (-hlH)) qq = true := by decide +kernel
theorem cb3_l3 : polyCheck ((-o) * crs z (-hlH) (-hlH) z) qq = true := by decide +kernel
theorem cb3_r1 : polyCheck (vc1 ((o + o + o) * qq) qq (-qq)) ((hlH + hlH) * -qq) = true := by decide +kernel
theorem cb3_r2 : polyCheck (vc2 ((o + o + o) * qq) qq (-qq)) ((hlH + hlH) * qq) = true := by decide +kernel
theorem cb3_r3 : polyCheck (vc3 ((o + o + o) * qq) qq (-qq)) ((hlH + hlH) * qq) = true := by decide +kernel

end CertsB

/-- `[H(q1,q2), H(q1,q3)] = ¼ (−H(q1,q2) + H(q1,q3) + 3 H(q2,q3))`. -/
theorem bracket_12_13 :
    commL (histT q1 q2) (histT q1 q3) = hcomb (-qtr) qtr ((𝟙 + 𝟙 + 𝟙) * qtr) := by
  rw [histT_q12, histT_q13, ← adQ_crossO, hcomb_eq]
  apply congrArg
  apply pc_ext
  · rw [pc1_crossO, pc1_vcomb, x12, x13, pc2_ofP, pc3_ofP, pc2_ofP, pc3_ofP]
    exact eq_half (polyCheck_sound valH cb1_l1) (polyCheck_sound valH cb1_r1)
  · rw [pc2_crossO, pc2_vcomb, x12, x13, pc3_ofP, pc1_ofP, pc3_ofP, pc1_ofP]
    exact eq_half (polyCheck_sound valH cb1_l2) (polyCheck_sound valH cb1_r2)
  · rw [pc3_crossO, pc3_vcomb, x12, x13, pc1_ofP, pc2_ofP, pc1_ofP, pc2_ofP]
    exact eq_half (polyCheck_sound valH cb1_l3) (polyCheck_sound valH cb1_r3)

/-- `[H(q1,q2), H(q2,q3)] = ¼ (−H(q1,q2) − 3 H(q1,q3) − H(q2,q3))`. -/
theorem bracket_12_23 :
    commL (histT q1 q2) (histT q2 q3) = hcomb (-qtr) (-((𝟙 + 𝟙 + 𝟙) * qtr)) (-qtr) := by
  rw [histT_q12, histT_q23, ← adQ_crossO, hcomb_eq]
  apply congrArg
  apply pc_ext
  · rw [pc1_crossO, pc1_vcomb, x12, x23, pc2_ofP, pc3_ofP, pc2_ofP, pc3_ofP]
    exact eq_half (polyCheck_sound valH cb2_l1) (polyCheck_sound valH cb2_r1)
  · rw [pc2_crossO, pc2_vcomb, x12, x23, pc3_ofP, pc1_ofP, pc3_ofP, pc1_ofP]
    exact eq_half (polyCheck_sound valH cb2_l2) (polyCheck_sound valH cb2_r2)
  · rw [pc3_crossO, pc3_vcomb, x12, x23, pc1_ofP, pc2_ofP, pc1_ofP, pc2_ofP]
    exact eq_half (polyCheck_sound valH cb2_l3) (polyCheck_sound valH cb2_r3)

/-- `[H(q1,q3), H(q2,q3)] = ¼ (3 H(q1,q2) + H(q1,q3) − H(q2,q3))`. -/
theorem bracket_13_23 :
    commL (histT q1 q3) (histT q2 q3) = hcomb ((𝟙 + 𝟙 + 𝟙) * qtr) qtr (-qtr) := by
  rw [histT_q13, histT_q23, ← adQ_crossO, hcomb_eq]
  apply congrArg
  apply pc_ext
  · rw [pc1_crossO, pc1_vcomb, x13, x23, pc2_ofP, pc3_ofP, pc2_ofP, pc3_ofP]
    exact eq_half (polyCheck_sound valH cb3_l1) (polyCheck_sound valH cb3_r1)
  · rw [pc2_crossO, pc2_vcomb, x13, x23, pc3_ofP, pc1_ofP, pc3_ofP, pc1_ofP]
    exact eq_half (polyCheck_sound valH cb3_l2) (polyCheck_sound valH cb3_r2)
  · rw [pc3_crossO, pc3_vcomb, x13, x23, pc1_ofP, pc2_ofP, pc1_ofP, pc2_ofP]
    exact eq_half (polyCheck_sound valH cb3_l3) (polyCheck_sound valH cb3_r3)

/-! ## Comparison with the quaternion commutator (`σ = +1`) -/

/-- The actual-history vector `v_{ij} = projS e_i × projS (e_i + e_j)` (`σ = +1`). -/
def hvec (i j : Child four) : TT := crossO 𝟙 (tP (ind1 (single i))) (tP (ind1 (pairSel i j)))

theorem histT_hvec (i j : Child four) : histT i j = adQ 𝟙 (hvec i j) := histT_eq_adQ i j

/-- **`½`-normalised quaternion bracket** (fixed `σ = +1`):
`[H(i,j), H(k,l)] = adQ 1 (½ [(0, v_{ij}), (0, v_{kl})]_H)`. -/
theorem histT_bracket_quat (i j k l : Child four) :
    commL (histT i j) (histT k l) = adQ 𝟙 (smulT h2 (qbr 𝟙 (𝟘, hvec i j) (𝟘, hvec k l)).2) := by
  rw [adQ_half_bracket, histT_hvec, histT_hvec]

theorem adQ_addT (x : TT) : adQ 𝟙 (addT x x) = addL (adQ 𝟙 x) (adQ 𝟙 x) := adQ_add 𝟙 x x

/-- The **unscaled** quaternion bracket gives exactly `2 [H(i,j), H(k,l)]`. -/
theorem histT_bracket_unscaled (i j k l : Child four) :
    adQ 𝟙 (qbr 𝟙 (𝟘, hvec i j) (𝟘, hvec k l)).2 =
      addL (commL (histT i j) (histT k l)) (commL (histT i j) (histT k l)) := by
  rw [qbr_pure, histT_hvec, histT_hvec]
  show adQ 𝟙 (addT (crossO 𝟙 (hvec i j) (hvec k l)) (crossO 𝟙 (hvec i j) (hvec k l))) = _
  rw [adQ_addT, adQ_crossO]

theorem bracket_12_13_ne : commL (histT q1 q2) (histT q1 q3) ≠ zeroL := by
  rw [bracket_12_13]
  intro h
  have e := (hist_independent h).1
  have hq : qtr ≠ 𝟘 := mul_ne_zero' h2_ne_zero h2_ne_zero
  exact hq (neg_eq_zero' e)

/-- **Normalisation gate**: the unscaled quaternion bracket is not the commutator of the actual
historical operators (`H(q1,q2)`, `H(q1,q3)`). -/
theorem histT_unscaled_ne :
    adQ 𝟙 (qbr 𝟙 (𝟘, hvec q1 q2) (𝟘, hvec q1 q3)).2 ≠ commL (histT q1 q2) (histT q1 q3) := by
  rw [histT_bracket_unscaled]
  intro h
  apply bracket_12_13_ne
  apply LinT_ext
  intro x
  apply TT_ext
  intro l
  have e : ((commL (histT q1 q2) (histT q1 q3)).fn x).1 l + ((commL (histT q1 q2) (histT q1 q3)).fn x).1 l =
      ((commL (histT q1 q2) (histT q1 q3)).fn x).1 l := congrArg (fun U : LinT => (U.fn x).1 l) h
  exact add_left_cancel (e.trans (add_zero _).symm)

/-! ## The derivation embedding -/

/-- The parameter triple `(S, 0, 0)` of a skew transverse operator. -/
def histDer (S : LinT) (hS : SkewT S) : DerParam := ⟨S, trace_zero_of_skew hS, zeroT, zeroD⟩

theorem c_fam_zero : checkZ (famG PE.zero sMz1 PE.zero PE.zero PE.zero PE.zero PE.zero PE.zero sZ)
    (derivG PE.zero sMz1 sZ) = true := by decide +kernel

/-- `derivFam S 0 0 = derivZ S`. -/
theorem derivFam_zero_zero (S : LinT) : derivFam S zeroT zeroD = derivZ S := by
  funext z
  apply Z4_ext
  rw [toZ8_derivFam, toZ8_derivZ]
  exact eqZ_of_check (valZM (toZ8 z) (mat S) (mat S)) c_fam_zero

/-- The derivation of `histDer S` is exactly `derivZ S`. -/
theorem histDer_der (S : LinT) (hS : SkewT S) : (histDer S hS).der = derivZ S := derivFam_zero_zero S

/-- **Every `derivZ S`, `HistSpan S`, is a `QStar`-linear derivation of `zmul`.** -/
theorem histSpan_linearDerivation {S : LinT} (hS : HistSpan S) : LinearDerivation (derivZ S) := by
  rw [← histDer_der S ((histSpan_iff S).mp hS)]
  exact DerParam.der_linear _

/-- **Faithful.** -/
theorem histDer_injective {S U : LinT} {hS : SkewT S} {hU : SkewT U} (h : histDer S hS = histDer U hU) :
    S = U := congrArg DerParam.S h

theorem derivZ_hist_injective {S U : LinT} (h : derivZ S = derivZ U) : S = U := derivZ_injective h

theorem precD_zeroD (S : LinT) : precD S zeroD = zeroD := TD_ext fun _ => rfl

theorem negD_zeroD : negD zeroD = zeroD := TD_ext fun _ => neg_zero

theorem addD_zeroD : addD zeroD zeroD = zeroD := TD_ext fun _ => add_zero _

theorem smulD_zeroD (c : QStar) : smulD c zeroD = zeroD := TD_ext fun _ => mul_zero c

theorem crossTT_zeroT : crossTT zeroT zeroT = zeroD := TD_ext_cl
  (by rw [cl_crossTT_a]; exact (add_neg_cancel _))
  (by rw [cl_crossTT_b]; exact (add_neg_cancel _))
  (by rw [cl_crossTT_c]; exact (add_neg_cancel _))

theorem crossDD_zeroD : crossDD zeroD zeroD = zeroT := by
  apply TT_ext_cx
  · unfold crossDD; rw [cx_mkT_a]; exact add_neg_cancel _
  · unfold crossDD; rw [cx_mkT_b]; exact add_neg_cancel _
  · unfold crossDD; rw [cx_mkT_c]; exact add_neg_cancel _

theorem linT_zeroT (S : LinT) : S.fn zeroT = zeroT := by
  have e := S.map_smul 𝟘 zeroT
  have h0 : smulT 𝟘 zeroT = zeroT := TT_ext fun _ => mul_zero _
  rw [h0] at e
  rw [e]
  exact TT_ext fun _ => zero_mul _

theorem c_sMat_zeroNu : checkM (sMatG PE.zero PE.one PE.zero PE.zero PE.zero Zorn.pb1 Zorn.pb2 Zorn.pb3)
    ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩ = true := by decide +kernel

theorem sOf_zeroT (β : TD) : sOf zeroT β = zeroL := by
  apply LinT_ext_mat
  rw [mat_sOf]
  show sMatG 𝟘 𝟙 𝟘 𝟘 𝟘 (cl β t3a) (cl β t3b) (cl β t3c) = mat zeroL
  rw [mat_zeroL]
  exact eqM_of_check (valD3 ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ (mat zeroL) 𝟘 𝟘 𝟘 (cl β t3a) (cl β t3b) (cl β t3c))
    c_sMat_zeroNu

theorem addL_zeroL (S : LinT) : addL S zeroL = S := LinT_ext fun _ => TT_ext fun _ => add_zero _

theorem negL_zeroL : negL zeroL = zeroL := LinT_ext fun _ => TT_ext fun _ => neg_zero

theorem addT_zeroT (x : TT) : addT x zeroT = x := TT_ext fun _ => add_zero _

theorem smulT_zeroT (c : QStar) : smulT c zeroT = zeroT := TT_ext fun _ => mul_zero c

theorem negT_zeroT : negT zeroT = zeroT := TT_ext fun _ => neg_zero

/-- **Bracket preservation in `DerParam`**: `[histDer S, histDer U] = histDer [S, U]`. -/
theorem histDer_bracket {S U : LinT} (hS : SkewT S) (hU : SkewT U) :
    (histDer S hS).bracket (histDer U hU) = histDer (commL S U) (skewT_commL hS hU) := by
  apply DerParam.ext'
  · show addL (addL (commL S U) (sOf zeroT zeroD)) (negL (sOf zeroT zeroD)) = commL S U
    rw [sOf_zeroT, negL_zeroL, addL_zeroL, addL_zeroL]
  · show addT (addT (S.fn zeroT) (negT (U.fn zeroT))) (smulT (-(𝟙 + 𝟙)) (crossDD zeroD zeroD)) = zeroT
    rw [linT_zeroT, linT_zeroT, crossDD_zeroD, negT_zeroT, addT_zeroT, smulT_zeroT, addT_zeroT]
  · show addD (addD (negD (precD S zeroD)) (precD U zeroD)) (smulD (𝟙 + 𝟙) (crossTT zeroT zeroT)) = zeroD
    rw [precD_zeroD, precD_zeroD, negD_zeroD, crossTT_zeroT, smulD_zeroD, addD_zeroD, addD_zeroD]

/-- Bracket preservation as maps on `Z₄` (existing `derivZ_commL`). -/
theorem histDer_commD (S U : LinT) : derivZ (commL S U) = commD (derivZ S) (derivZ U) := derivZ_commL S U

/-! ## The image in `DerParam` coordinates -/

/-- The image of `HistSpan` under the derivation embedding. -/
def HistImage (P : DerParam) : Prop := ∃ (S : LinT) (hS : HistSpan S), P = histDer S ((histSpan_iff S).mp hS)

/-- **Exact image**: `P` is in the historical image iff `nu = 0`, `be = 0` and `S` is `gT`-skew. -/
theorem histImage_iff (P : DerParam) : HistImage P ↔ P.nu = zeroT ∧ P.be = zeroD ∧ SkewT P.S := by
  constructor
  · rintro ⟨S, hS, rfl⟩
    exact ⟨rfl, rfl, (histSpan_iff S).mp hS⟩
  · rintro ⟨hn, hb, hS⟩
    refine ⟨P.S, (histSpan_iff _).mpr hS, ?_⟩
    exact DerParam.ext' rfl hn hb

/-- The image is closed under the `DerParam` bracket (a Lie subalgebra). -/
theorem histImage_bracket {P Q : DerParam} (hP : HistImage P) (hQ : HistImage Q) :
    HistImage (P.bracket Q) := by
  obtain ⟨S, hS, rfl⟩ := hP
  obtain ⟨U, hU, rfl⟩ := hQ
  rw [histDer_bracket]
  exact ⟨commL S U, histSpan_commL hS hU, rfl⟩

theorem histImage_add {P Q : DerParam} (hP : HistImage P) (hQ : HistImage Q) : HistImage (P.add Q) := by
  rw [histImage_iff] at *
  obtain ⟨n1, b1, s1⟩ := hP
  obtain ⟨n2, b2, s2⟩ := hQ
  refine ⟨?_, ?_, skewT_addL s1 s2⟩
  · show addT P.nu Q.nu = zeroT
    rw [n1, n2, addT_zeroT]
  · show addD P.be Q.be = zeroD
    rw [b1, b2, addD_zeroD]

theorem histImage_smul (c : QStar) {P : DerParam} (hP : HistImage P) : HistImage (P.smul c) := by
  rw [histImage_iff] at *
  obtain ⟨n1, b1, s1⟩ := hP
  refine ⟨?_, ?_, skewT_smulL c s1⟩
  · show smulT c P.nu = zeroT
    rw [n1]
    exact TT_ext fun _ => mul_zero c
  · show smulD c P.be = zeroD
    rw [b1, smulD_zeroD]

/-- **Three-dimensionality**: every image element is `histDer (hcomb a b c)` for unique `a, b, c`. -/
theorem histImage_coords {P : DerParam} (hP : HistImage P) :
    P.S = hcomb (coefA P.S) (coefB P.S) (coefC P.S) ∧
      ∀ a b c : QStar, P.S = hcomb a b c → a = coefA P.S ∧ b = coefB P.S ∧ c = coefC P.S :=
  hist_basis ((histImage_iff P).mp hP).2.2

/-! ## Properness and the ideal test -/

theorem pc1_u1' : pc1 u1 ≠ 𝟘 := by rw [pc1_u1]; exact one_ne_zero'

theorem u1_ne_zeroT : u1 ≠ zeroT := fun e => pc1_u1' (by rw [e, pc1_zero])

/-- The longitudinal witness `(0, u₁, 0)`. -/
def nuWit : DerParam := ⟨zeroL, traceZero_zero, u1, zeroD⟩

/-- **Proper (nu-witness)**: `(0, u₁, 0)` is a derivation parameter outside the historical image. -/
theorem histImage_proper_nu : ¬ HistImage nuWit := fun h => u1_ne_zeroT ((histImage_iff _).mp h).1

/-- The trace-zero non-skew witness `(sOf(fT a, mkD 1 0 0), 0, 0)`. -/
def sWit : DerParam := ⟨sOf (fT t3a) (mkD 𝟙 𝟘 𝟘), sOf_not_skew.1, zeroT, zeroD⟩

/-- **Proper (matrix witness)**: even inside the slice `nu = 0, be = 0` the image is proper. -/
theorem histImage_proper_S : ¬ HistImage sWit := fun h => sOf_not_skew.2 ((histImage_iff _).mp h).2.2

theorem pc3_H12_u1 : pc3 ((histT q1 q2).fn u1) = h2 := by
  rw [histT_q12]
  show pc3 (crossO 𝟙 x12 u1) = h2
  rw [pc3_crossO, x12, pc1_ofP, pc2_ofP, pc1_u1, pc2_u1]
  show (-𝟙) * ((-h2) * 𝟘 + -(h2 * 𝟙)) = h2
  rw [mul_zero, zero_add, mul_one, neg_mul, one_mul, neg_neg]

/-- **Not an ideal**: `[histDer H(q1,q2), (0, u₁, 0)]` has `nu`-component of `pc₃ = ½ ≠ 0`. -/
theorem histImage_not_ideal :
    HistImage (histDer (histT q1 q2) (histT_skew q1 q2)) ∧
      ¬ HistImage ((histDer (histT q1 q2) (histT_skew q1 q2)).bracket nuWit) := by
  refine ⟨⟨histT q1 q2, HistSpan.gen q1 q2, rfl⟩, fun h => ?_⟩
  have hn := ((histImage_iff _).mp h).1
  have e : ((histDer (histT q1 q2) (histT_skew q1 q2)).bracket nuWit).nu =
      addT (addT ((histT q1 q2).fn u1) (negT (zeroL.fn zeroT))) (smulT (-(𝟙 + 𝟙)) (crossDD zeroD zeroD)) := rfl
  rw [e, crossDD_zeroD] at hn
  have e3 := congrArg pc3 hn
  rw [pc3_add, pc3_add, pc3_neg, pc3_smul, pc3_H12_u1] at e3
  have z1 : pc3 (zeroL.fn zeroT) = 𝟘 := pc3_zero
  rw [z1, pc3_zero, neg_zero, mul_zero, add_zero, add_zero] at e3
  exact h2_ne_zero e3

end HistLie
end LocalStar
end
