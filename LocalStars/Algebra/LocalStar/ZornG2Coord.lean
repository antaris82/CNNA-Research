module

public import LocalStar.ZornDerivationCompleteness

@[expose] public section

/-!
# Task 37, infrastructure — the transported bracket in fourteen coordinates

Everything here is about the **existing** Task 36 carrier `DerParam` with its bracket
`DerParam.bracket`, through the existing two-sided coordinate equivalence `toC14` / `ofC14`.

* `G14 α` — fourteen coordinates over an arbitrary carrier (the field layout of `C14`);
  `cd : DerParam → G14 QStar` and `ofG : G14 QStar → DerParam` are `toC14` / `ofC14` with this layout
  (`cd_ofG`, `ofG_cd`, `cd_inj`);
* `brG zr o` — the bracket formula of `DerParam.bracket` written generically (`mat_bracket`,
  `cx_bracket_*`, `cl_bracket_*` with `m₃₃ = −(m₁₁ + m₂₂)`); **`cd_bracket`**:
  `cd (P.bracket Q) = brG 𝟘 𝟙 (cd P) (cd Q)` for all parameter triples;
* `PolyId` certificates on symbolic fourteen-tuples (`evG_of_check`);
* **integer transfer.**  The Foundation integers `TreeZ` embed into `QStar` by the ring
  homomorphism `TreeQ.ofZ`; `ofZ_eval` shows that it commutes with every symbolic expression, hence
  `mapZ (brG 𝟘 𝟙 X Y) = brG 𝟘 𝟙 (mapZ X) (mapZ Y)` (`mapZ_brG`).  Brackets of integer coordinate
  vectors are therefore computed by the kernel in `TreeZ` (`beqG_sound`) and transported to the
  `QStar` Lie algebra.  `ofZ` is injective, so integer inequalities transfer as well.
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

open PolyId

/-! ## Fourteen coordinates over an arbitrary carrier -/

/-- Fourteen coordinates (layout of `C14`): eight free matrix entries, `ν`, `β`. -/
structure G14 (α : Type) where
  m11 : α
  m12 : α
  m13 : α
  m21 : α
  m22 : α
  m23 : α
  m31 : α
  m32 : α
  n1 : α
  n2 : α
  n3 : α
  b1 : α
  b2 : α
  b3 : α

theorem G14.ext' {α : Type} {x y : G14 α} (h1 : x.m11 = y.m11) (h2 : x.m12 = y.m12) (h3 : x.m13 = y.m13)
    (h4 : x.m21 = y.m21) (h5 : x.m22 = y.m22) (h6 : x.m23 = y.m23) (h7 : x.m31 = y.m31)
    (h8 : x.m32 = y.m32) (h9 : x.n1 = y.n1) (h10 : x.n2 = y.n2) (h11 : x.n3 = y.n3) (h12 : x.b1 = y.b1)
    (h13 : x.b2 = y.b2) (h14 : x.b3 = y.b3) : x = y := by
  cases x
  cases y
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; cases h10
  cases h11; cases h12; cases h13; cases h14
  rfl

section Gen
variable {α : Type} [Add α] [Mul α] [Neg α]

/-- The trace-zero matrix of a coordinate tuple (`m₃₃ = −(m₁₁ + m₂₂)`). -/
def matG (c : G14 α) : M3 α := ⟨c.m11, c.m12, c.m13, c.m21, c.m22, c.m23, c.m31, c.m32, -(c.m11 + c.m22)⟩

/-- Matrix block of the bracket (the formula of `mat_bracket`). -/
def brMat (zr o : α) (c d : G14 α) : M3 α :=
  brMG zr o (matG c) (matG d) c.n1 c.n2 c.n3 c.b1 c.b2 c.b3 d.n1 d.n2 d.n3 d.b1 d.b2 d.b3

/-- **The bracket of `DerParam` in coordinates** (formulas of `mat_bracket`, `cx_bracket_*`,
`cl_bracket_*`). -/
def brG (zr o : α) (c d : G14 α) : G14 α :=
  ⟨(brMat zr o c d).m11, (brMat zr o c d).m12, (brMat zr o c d).m13, (brMat zr o c d).m21,
   (brMat zr o c d).m22, (brMat zr o c d).m23, (brMat zr o c d).m31, (brMat zr o c d).m32,
   (mvA1 (matG c) d.n1 d.n2 d.n3 + -mvA1 (matG d) c.n1 c.n2 c.n3) + -(o + o) * crs c.b2 c.b3 d.b2 d.b3,
   (mvA2 (matG c) d.n1 d.n2 d.n3 + -mvA2 (matG d) c.n1 c.n2 c.n3) + -(o + o) * crs c.b3 c.b1 d.b3 d.b1,
   (mvA3 (matG c) d.n1 d.n2 d.n3 + -mvA3 (matG d) c.n1 c.n2 c.n3) + -(o + o) * crs c.b1 c.b2 d.b1 d.b2,
   (-dot3 d.b1 d.b2 d.b3 (matG c).m11 (matG c).m21 (matG c).m31 +
      dot3 c.b1 c.b2 c.b3 (matG d).m11 (matG d).m21 (matG d).m31) + (o + o) * crs c.n2 c.n3 d.n2 d.n3,
   (-dot3 d.b1 d.b2 d.b3 (matG c).m12 (matG c).m22 (matG c).m32 +
      dot3 c.b1 c.b2 c.b3 (matG d).m12 (matG d).m22 (matG d).m32) + (o + o) * crs c.n3 c.n1 d.n3 d.n1,
   (-dot3 d.b1 d.b2 d.b3 (matG c).m13 (matG c).m23 (matG c).m33 +
      dot3 c.b1 c.b2 c.b3 (matG d).m13 (matG d).m23 (matG d).m33) + (o + o) * crs c.n1 c.n2 d.n1 d.n2⟩

def addG14 (c d : G14 α) : G14 α :=
  ⟨c.m11 + d.m11, c.m12 + d.m12, c.m13 + d.m13, c.m21 + d.m21, c.m22 + d.m22, c.m23 + d.m23,
   c.m31 + d.m31, c.m32 + d.m32, c.n1 + d.n1, c.n2 + d.n2, c.n3 + d.n3, c.b1 + d.b1, c.b2 + d.b2, c.b3 + d.b3⟩

def smulG14 (k : α) (c : G14 α) : G14 α :=
  ⟨k * c.m11, k * c.m12, k * c.m13, k * c.m21, k * c.m22, k * c.m23, k * c.m31, k * c.m32,
   k * c.n1, k * c.n2, k * c.n3, k * c.b1, k * c.b2, k * c.b3⟩

def negG14 (c : G14 α) : G14 α :=
  ⟨-c.m11, -c.m12, -c.m13, -c.m21, -c.m22, -c.m23, -c.m31, -c.m32, -c.n1, -c.n2, -c.n3, -c.b1, -c.b2, -c.b3⟩

end Gen

/-- The constant tuple. -/
def constG {α : Type} (z : α) : G14 α := ⟨z, z, z, z, z, z, z, z, z, z, z, z, z, z⟩

/-- Coordinate list. -/
def gL {α : Type} (c : G14 α) : List α :=
  [c.m11, c.m12, c.m13, c.m21, c.m22, c.m23, c.m31, c.m32, c.n1, c.n2, c.n3, c.b1, c.b2, c.b3]

/-! ## The coordinate equivalence with `DerParam` -/

/-- Coordinates of a parameter triple (`toC14` in the `G14` layout). -/
def cd (P : DerParam) : G14 QStar :=
  ⟨(toC14 P).m11, (toC14 P).m12, (toC14 P).m13, (toC14 P).m21, (toC14 P).m22, (toC14 P).m23,
   (toC14 P).m31, (toC14 P).m32, (toC14 P).n1, (toC14 P).n2, (toC14 P).n3, (toC14 P).b1, (toC14 P).b2,
   (toC14 P).b3⟩

/-- The parameter triple of fourteen coordinates (`ofC14`). -/
def ofG (c : G14 QStar) : DerParam :=
  ofC14 ⟨c.m11, c.m12, c.m13, c.m21, c.m22, c.m23, c.m31, c.m32, c.n1, c.n2, c.n3, c.b1, c.b2, c.b3⟩

theorem cd_ofG (c : G14 QStar) : cd (ofG c) = c := by
  have e := toC14_ofC14 ⟨c.m11, c.m12, c.m13, c.m21, c.m22, c.m23, c.m31, c.m32, c.n1, c.n2, c.n3, c.b1,
    c.b2, c.b3⟩
  unfold cd ofG
  rw [e]

theorem toC14_eq_of_cd (P : DerParam) : toC14 P = ⟨(cd P).m11, (cd P).m12, (cd P).m13, (cd P).m21,
    (cd P).m22, (cd P).m23, (cd P).m31, (cd P).m32, (cd P).n1, (cd P).n2, (cd P).n3, (cd P).b1, (cd P).b2,
    (cd P).b3⟩ := rfl

theorem ofG_cd (P : DerParam) : ofG (cd P) = P := by
  unfold ofG
  rw [← toC14_eq_of_cd P]
  exact ofC14_toC14 P

/-- **Coordinates determine the parameter triple.** -/
theorem cd_inj {P Q : DerParam} (h : cd P = cd Q) : P = Q := by
  rw [← ofG_cd P, h, ofG_cd]

theorem cd_add (P Q : DerParam) : cd (P.add Q) = addG14 (cd P) (cd Q) := rfl
theorem cd_smul (k : QStar) (P : DerParam) : cd (P.smul k) = smulG14 k (cd P) := rfl
theorem cd_neg (P : DerParam) : cd P.neg = negG14 (cd P) := rfl
theorem cd_zero : cd DerParam.zero = constG 𝟘 := rfl

/-- The matrix of `P.S` is the trace-zero matrix of its coordinates. -/
theorem mat_eq_matG (P : DerParam) : mat P.S = matG (cd P) := by
  have h33 : -((mat P.S).m11 + (mat P.S).m22) = (mat P.S).m33 := by
    have h : (mat P.S).m11 + (mat P.S).m22 + (mat P.S).m33 = 𝟘 := P.hS
    rw [add_comm] at h
    exact (add_eq_zero_iff_eq_neg h).symm
  exact m3_ext rfl rfl rfl rfl rfl rfl rfl rfl h33.symm

/-- **The bracket in coordinates.** -/
theorem cd_bracket (P Q : DerParam) : cd (P.bracket Q) = brG 𝟘 𝟙 (cd P) (cd Q) := by
  have hP := mat_eq_matG P
  have hQ := mat_eq_matG Q
  have hM := mat_bracket P Q
  have ha := cx_bracket_a P Q
  have hb := cx_bracket_b P Q
  have hc := cx_bracket_c P Q
  have la := cl_bracket_a P Q
  have lb := cl_bracket_b P Q
  have lc := cl_bracket_c P Q
  rw [hP, hQ] at hM ha hb hc la lb lc
  exact G14.ext' (congrArg M3.m11 hM) (congrArg M3.m12 hM) (congrArg M3.m13 hM) (congrArg M3.m21 hM)
    (congrArg M3.m22 hM) (congrArg M3.m23 hM) (congrArg M3.m31 hM) (congrArg M3.m32 hM) ha hb hc la lb lc

/-! ## Symbolic tuples and certificates -/

/-- Symbolic tuple with variables `k, …, k + 13`. -/
def symG (k : TreeN) : G14 PE :=
  let k1 := vs k
  let k2 := vs k1
  let k3 := vs k2
  let k4 := vs k3
  let k5 := vs k4
  let k6 := vs k5
  let k7 := vs k6
  let k8' := vs k7
  let k9 := vs k8'
  let k10 := vs k9
  let k11 := vs k10
  let k12 := vs k11
  let k13 := vs k12
  ⟨PE.var k, PE.var k1, PE.var k2, PE.var k3, PE.var k4, PE.var k5, PE.var k6, PE.var k7, PE.var k8',
   PE.var k9, PE.var k10, PE.var k11, PE.var k12, PE.var k13⟩

/-- Index `14`. -/
def q14 : TreeN := vs (vs (vs (vs (vs (vs k8)))))
/-- Index `28`. -/
def q28 : TreeN := q14 + q14

def sX : G14 PE := symG []
def sY : G14 PE := symG q14
def sH1 : PE := PE.var q28
def sH2 : PE := PE.var (vs q28)

/-- Valuation of `sX` (0–13), `sY` (14–27), `sH1`, `sH2` (28, 29). -/
def valG14q {K : Type} [CRing K] (X Y : G14 K) (h1 h2 : K) : TreeN → K := lookup (gL X ++ (gL Y ++ [h1, h2]))

section Ev
variable {K : Type} [CRing K]

def evG (ρ : TreeN → K) (c : G14 PE) : G14 K :=
  ⟨c.m11.eval ρ, c.m12.eval ρ, c.m13.eval ρ, c.m21.eval ρ, c.m22.eval ρ, c.m23.eval ρ, c.m31.eval ρ,
   c.m32.eval ρ, c.n1.eval ρ, c.n2.eval ρ, c.n3.eval ρ, c.b1.eval ρ, c.b2.eval ρ, c.b3.eval ρ⟩

end Ev

/-- Entrywise certificate. -/
def checkG (c d : G14 PE) : Bool :=
  polyCheck c.m11 d.m11 && polyCheck c.m12 d.m12 && polyCheck c.m13 d.m13 && polyCheck c.m21 d.m21 &&
  polyCheck c.m22 d.m22 && polyCheck c.m23 d.m23 && polyCheck c.m31 d.m31 && polyCheck c.m32 d.m32 &&
  polyCheck c.n1 d.n1 && polyCheck c.n2 d.n2 && polyCheck c.n3 d.n3 && polyCheck c.b1 d.b1 &&
  polyCheck c.b2 d.b2 && polyCheck c.b3 d.b3

theorem evG_of_check {K : Type} [CRing K] (ρ : TreeN → K) {c d : G14 PE} (h : checkG c d = true) :
    evG ρ c = evG ρ d := by
  unfold checkG at h
  have e13 := Bool.and_eq_true_iff.mp h
  have e12 := Bool.and_eq_true_iff.mp e13.1
  have e11 := Bool.and_eq_true_iff.mp e12.1
  have e10 := Bool.and_eq_true_iff.mp e11.1
  have e9 := Bool.and_eq_true_iff.mp e10.1
  have e8 := Bool.and_eq_true_iff.mp e9.1
  have e7 := Bool.and_eq_true_iff.mp e8.1
  have e6 := Bool.and_eq_true_iff.mp e7.1
  have e5 := Bool.and_eq_true_iff.mp e6.1
  have e4 := Bool.and_eq_true_iff.mp e5.1
  have e3 := Bool.and_eq_true_iff.mp e4.1
  have e2 := Bool.and_eq_true_iff.mp e3.1
  have e1 := Bool.and_eq_true_iff.mp e2.1
  exact G14.ext' (polyCheck_sound ρ e1.1) (polyCheck_sound ρ e1.2) (polyCheck_sound ρ e2.2)
    (polyCheck_sound ρ e3.2) (polyCheck_sound ρ e4.2) (polyCheck_sound ρ e5.2) (polyCheck_sound ρ e6.2)
    (polyCheck_sound ρ e7.2) (polyCheck_sound ρ e8.2) (polyCheck_sound ρ e9.2) (polyCheck_sound ρ e10.2)
    (polyCheck_sound ρ e11.2) (polyCheck_sound ρ e12.2) (polyCheck_sound ρ e13.2)

theorem evG_brG {K : Type} [CRing K] (ρ : TreeN → K) (c d : G14 PE) :
    evG ρ (brG PE.zero PE.one c d) = brG 𝟘 𝟙 (evG ρ c) (evG ρ d) := rfl

theorem evG_addG14 {K : Type} [CRing K] (ρ : TreeN → K) (c d : G14 PE) :
    evG ρ (addG14 c d) = addG14 (evG ρ c) (evG ρ d) := rfl

theorem evG_sX {K : Type} [CRing K] (X Y : G14 K) (h1 h2 : K) : evG (valG14q X Y h1 h2) sX = X := rfl
theorem evG_sY {K : Type} [CRing K] (X Y : G14 K) (h1 h2 : K) : evG (valG14q X Y h1 h2) sY = Y := rfl

/-! ## Integer transfer along `TreeQ.ofZ : TreeZ → QStar` -/

/-- The Foundation embedding of the tree integers into `QStar`. -/
def zq (z : TreeZ) : QStar := TreeQ.ofZ z

theorem zq_add (z z' : TreeZ) : zq (z + z') = zq z + zq z' := TreeQ.ofZ_add z z'
theorem zq_mul (z z' : TreeZ) : zq (z * z') = zq z * zq z' := TreeQ.ofZ_mul z z'
theorem zq_zero : zq 𝟘 = 𝟘 := rfl
theorem zq_one : zq 𝟙 = 𝟙 := rfl
theorem zq_injective {z z' : TreeZ} (h : zq z = zq z') : z = z' := TreeQ.ofZ_injective h

theorem zq_neg (z : TreeZ) : zq (-z) = -zq z := by
  have h : zq (-z) + zq z = 𝟘 := by
    rw [← zq_add, neg_add_cancel]
    rfl
  exact add_eq_zero_iff_eq_neg h

theorem zq_ne_zero {z : TreeZ} (h : z ≠ 𝟘) : zq z ≠ 𝟘 := fun e => h (zq_injective e)

/-- `ofZ` commutes with every symbolic expression. -/
theorem zq_eval (ρ : TreeN → TreeZ) : (e : PE) → zq (e.eval ρ) = e.eval (fun i => zq (ρ i))
  | PE.var _ => rfl
  | PE.zero => rfl
  | PE.one => rfl
  | PE.add a c => by
    show zq (a.eval ρ + c.eval ρ) = a.eval (fun i => zq (ρ i)) + c.eval (fun i => zq (ρ i))
    rw [zq_add, zq_eval ρ a, zq_eval ρ c]
  | PE.mul a c => by
    show zq (a.eval ρ * c.eval ρ) = a.eval (fun i => zq (ρ i)) * c.eval (fun i => zq (ρ i))
    rw [zq_mul, zq_eval ρ a, zq_eval ρ c]
  | PE.neg a => by
    show zq (-a.eval ρ) = -a.eval (fun i => zq (ρ i))
    rw [zq_neg, zq_eval ρ a]

/-- Entrywise image of an integer tuple. -/
def mapZ (c : G14 TreeZ) : G14 QStar :=
  ⟨zq c.m11, zq c.m12, zq c.m13, zq c.m21, zq c.m22, zq c.m23, zq c.m31, zq c.m32, zq c.n1, zq c.n2,
   zq c.n3, zq c.b1, zq c.b2, zq c.b3⟩

theorem mapZ_evG (ρ : TreeN → TreeZ) (c : G14 PE) : mapZ (evG ρ c) = evG (fun i => zq (ρ i)) c :=
  G14.ext' (zq_eval ρ _) (zq_eval ρ _) (zq_eval ρ _) (zq_eval ρ _) (zq_eval ρ _) (zq_eval ρ _)
    (zq_eval ρ _) (zq_eval ρ _) (zq_eval ρ _) (zq_eval ρ _) (zq_eval ρ _) (zq_eval ρ _) (zq_eval ρ _)
    (zq_eval ρ _)

theorem mapZ_inj {c d : G14 TreeZ} (h : mapZ c = mapZ d) : c = d := by
  have e1 := zq_injective (congrArg G14.m11 h)
  have e2 := zq_injective (congrArg G14.m12 h)
  have e3 := zq_injective (congrArg G14.m13 h)
  have e4 := zq_injective (congrArg G14.m21 h)
  have e5 := zq_injective (congrArg G14.m22 h)
  have e6 := zq_injective (congrArg G14.m23 h)
  have e7 := zq_injective (congrArg G14.m31 h)
  have e8 := zq_injective (congrArg G14.m32 h)
  have e9 := zq_injective (congrArg G14.n1 h)
  have e10 := zq_injective (congrArg G14.n2 h)
  have e11 := zq_injective (congrArg G14.n3 h)
  have e12 := zq_injective (congrArg G14.b1 h)
  have e13 := zq_injective (congrArg G14.b2 h)
  have e14 := zq_injective (congrArg G14.b3 h)
  exact G14.ext' e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14

/-- **The bracket formula commutes with the integer embedding.** -/
theorem mapZ_brG (X Y : G14 TreeZ) : mapZ (brG 𝟘 𝟙 X Y) = brG 𝟘 𝟙 (mapZ X) (mapZ Y) :=
  mapZ_evG (valG14q X Y 𝟘 𝟘) (brG PE.zero PE.one sX sY)

theorem mapZ_smul (k : TreeZ) (X : G14 TreeZ) : mapZ (smulG14 k X) = smulG14 (zq k) (mapZ X) :=
  G14.ext' (zq_mul _ _) (zq_mul _ _) (zq_mul _ _) (zq_mul _ _) (zq_mul _ _) (zq_mul _ _) (zq_mul _ _)
    (zq_mul _ _) (zq_mul _ _) (zq_mul _ _) (zq_mul _ _) (zq_mul _ _) (zq_mul _ _) (zq_mul _ _)

theorem mapZ_add (X Y : G14 TreeZ) : mapZ (addG14 X Y) = addG14 (mapZ X) (mapZ Y) :=
  G14.ext' (zq_add _ _) (zq_add _ _) (zq_add _ _) (zq_add _ _) (zq_add _ _) (zq_add _ _) (zq_add _ _)
    (zq_add _ _) (zq_add _ _) (zq_add _ _) (zq_add _ _) (zq_add _ _) (zq_add _ _) (zq_add _ _)

/-! ## Kernel-decidable equality of integer tuples -/

/-- Boolean equality of integer tuples. -/
def beqG (c d : G14 TreeZ) : Bool :=
  decide (c.m11 = d.m11) && decide (c.m12 = d.m12) && decide (c.m13 = d.m13) && decide (c.m21 = d.m21) &&
  decide (c.m22 = d.m22) && decide (c.m23 = d.m23) && decide (c.m31 = d.m31) && decide (c.m32 = d.m32) &&
  decide (c.n1 = d.n1) && decide (c.n2 = d.n2) && decide (c.n3 = d.n3) && decide (c.b1 = d.b1) &&
  decide (c.b2 = d.b2) && decide (c.b3 = d.b3)

theorem beqG_sound {c d : G14 TreeZ} (h : beqG c d = true) : c = d := by
  unfold beqG at h
  have e13 := Bool.and_eq_true_iff.mp h
  have e12 := Bool.and_eq_true_iff.mp e13.1
  have e11 := Bool.and_eq_true_iff.mp e12.1
  have e10 := Bool.and_eq_true_iff.mp e11.1
  have e9 := Bool.and_eq_true_iff.mp e10.1
  have e8 := Bool.and_eq_true_iff.mp e9.1
  have e7 := Bool.and_eq_true_iff.mp e8.1
  have e6 := Bool.and_eq_true_iff.mp e7.1
  have e5 := Bool.and_eq_true_iff.mp e6.1
  have e4 := Bool.and_eq_true_iff.mp e5.1
  have e3 := Bool.and_eq_true_iff.mp e4.1
  have e2 := Bool.and_eq_true_iff.mp e3.1
  have e1 := Bool.and_eq_true_iff.mp e2.1
  exact G14.ext' (of_decide_eq_true e1.1) (of_decide_eq_true e1.2) (of_decide_eq_true e2.2)
    (of_decide_eq_true e3.2) (of_decide_eq_true e4.2) (of_decide_eq_true e5.2) (of_decide_eq_true e6.2)
    (of_decide_eq_true e7.2) (of_decide_eq_true e8.2) (of_decide_eq_true e9.2) (of_decide_eq_true e10.2)
    (of_decide_eq_true e11.2) (of_decide_eq_true e12.2) (of_decide_eq_true e13.2)


/-! ## Phase A — the fourteen-element basis -/

/-- The twelve off-diagonal labels: six matrix units `E_ij`, three transverse vectors `V_i`,
three dual vectors `W_i`. -/
inductive R12 : Type where
  | e12 | e13 | e21 | e23 | e31 | e32 | v1 | v2 | v3 | w1 | w2 | w3

/-- The fourteen basis labels: two diagonal elements and the twelve labels of `R12`. -/
inductive B14 : Type where
  | h1 | h2
  | rt (r : R12)

/-- The `k`-th coordinate of a tuple: `h1 ↦ m₁₁`, `h2 ↦ m₂₂`, `E_ij ↦ m_ij`, `V_i ↦ ν_i`,
`W_i ↦ β_i`. -/
def coordG {α : Type} : B14 → G14 α → α
  | B14.h1, c => c.m11
  | B14.h2, c => c.m22
  | B14.rt R12.e12, c => c.m12
  | B14.rt R12.e13, c => c.m13
  | B14.rt R12.e21, c => c.m21
  | B14.rt R12.e23, c => c.m23
  | B14.rt R12.e31, c => c.m31
  | B14.rt R12.e32, c => c.m32
  | B14.rt R12.v1, c => c.n1
  | B14.rt R12.v2, c => c.n2
  | B14.rt R12.v3, c => c.n3
  | B14.rt R12.w1, c => c.b1
  | B14.rt R12.w2, c => c.b2
  | B14.rt R12.w3, c => c.b3

/-- Two tuples with the same fourteen coordinates are equal. -/
theorem G14.ext_coord {α : Type} {x y : G14 α} (h : ∀ k : B14, coordG k x = coordG k y) : x = y :=
  G14.ext' (h B14.h1) (h (B14.rt R12.e12)) (h (B14.rt R12.e13)) (h (B14.rt R12.e21)) (h B14.h2)
    (h (B14.rt R12.e23)) (h (B14.rt R12.e31)) (h (B14.rt R12.e32)) (h (B14.rt R12.v1))
    (h (B14.rt R12.v2)) (h (B14.rt R12.v3)) (h (B14.rt R12.w1)) (h (B14.rt R12.w2)) (h (B14.rt R12.w3))

/-- Generic unit coordinate tuples.  `h1 ↦ diag(1, 0, −1)`, `h2 ↦ diag(0, 1, −1)`, `E_ij ↦` the
matrix unit, `V_i ↦` the `i`-th transverse basis vector, `W_i ↦` the `i`-th dual basis vector. -/
def unitG {α : Type} (z o : α) : B14 → G14 α
  | B14.h1 => ⟨o, z, z, z, z, z, z, z, z, z, z, z, z, z⟩
  | B14.h2 => ⟨z, z, z, z, o, z, z, z, z, z, z, z, z, z⟩
  | B14.rt R12.e12 => ⟨z, o, z, z, z, z, z, z, z, z, z, z, z, z⟩
  | B14.rt R12.e13 => ⟨z, z, o, z, z, z, z, z, z, z, z, z, z, z⟩
  | B14.rt R12.e21 => ⟨z, z, z, o, z, z, z, z, z, z, z, z, z, z⟩
  | B14.rt R12.e23 => ⟨z, z, z, z, z, o, z, z, z, z, z, z, z, z⟩
  | B14.rt R12.e31 => ⟨z, z, z, z, z, z, o, z, z, z, z, z, z, z⟩
  | B14.rt R12.e32 => ⟨z, z, z, z, z, z, z, o, z, z, z, z, z, z⟩
  | B14.rt R12.v1 => ⟨z, z, z, z, z, z, z, z, o, z, z, z, z, z⟩
  | B14.rt R12.v2 => ⟨z, z, z, z, z, z, z, z, z, o, z, z, z, z⟩
  | B14.rt R12.v3 => ⟨z, z, z, z, z, z, z, z, z, z, o, z, z, z⟩
  | B14.rt R12.w1 => ⟨z, z, z, z, z, z, z, z, z, z, z, o, z, z⟩
  | B14.rt R12.w2 => ⟨z, z, z, z, z, z, z, z, z, z, z, z, o, z⟩
  | B14.rt R12.w3 => ⟨z, z, z, z, z, z, z, z, z, z, z, z, z, o⟩

/-- **The fourteen basis elements** of the derivation algebra `DerParam`. -/
def basis (k : B14) : DerParam := ofG (unitG 𝟘 𝟙 k)

/-- Integer coordinates of the basis. -/
def unitZ (k : B14) : G14 TreeZ := unitG 𝟘 𝟙 k

theorem cd_basis (k : B14) : cd (basis k) = unitG 𝟘 𝟙 k := cd_ofG _

theorem mapZ_unitZ (k : B14) : mapZ (unitZ k) = unitG 𝟘 𝟙 k := by
  cases k with
  | h1 => rfl
  | h2 => rfl
  | rt r => cases r <;> rfl

theorem cd_basis_Z (k : B14) : cd (basis k) = mapZ (unitZ k) := by
  rw [cd_basis, mapZ_unitZ]

/-- The matrix of the `S`-block of a basis element. -/
theorem mat_basis (k : B14) : mat (basis k).S = matG (unitG 𝟘 𝟙 k) := by
  rw [mat_eq_matG, cd_basis]

/-- The two diagonal basis elements are `diag(1, 0, −1)` and `diag(0, 1, −1)`; they have `ν = 0`,
`β = 0`. -/
theorem mat_basis_h1 : mat (basis B14.h1).S = ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, -(𝟙 + 𝟘)⟩ := mat_basis B14.h1
theorem mat_basis_h2 : mat (basis B14.h2).S = ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘, -(𝟘 + 𝟙)⟩ := mat_basis B14.h2

/-- Generic linear combination `Σ_k a_k · u_k` of the unit tuples. -/
def lcombG {α : Type} [Add α] [Mul α] (z o : α) (a : B14 → α) : G14 α :=
  addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14
    (smulG14 (a B14.h1) (unitG z o B14.h1)) (smulG14 (a B14.h2) (unitG z o B14.h2)))
    (smulG14 (a (B14.rt R12.e12)) (unitG z o (B14.rt R12.e12))))
    (smulG14 (a (B14.rt R12.e13)) (unitG z o (B14.rt R12.e13))))
    (smulG14 (a (B14.rt R12.e21)) (unitG z o (B14.rt R12.e21))))
    (smulG14 (a (B14.rt R12.e23)) (unitG z o (B14.rt R12.e23))))
    (smulG14 (a (B14.rt R12.e31)) (unitG z o (B14.rt R12.e31))))
    (smulG14 (a (B14.rt R12.e32)) (unitG z o (B14.rt R12.e32))))
    (smulG14 (a (B14.rt R12.v1)) (unitG z o (B14.rt R12.v1))))
    (smulG14 (a (B14.rt R12.v2)) (unitG z o (B14.rt R12.v2))))
    (smulG14 (a (B14.rt R12.v3)) (unitG z o (B14.rt R12.v3))))
    (smulG14 (a (B14.rt R12.w1)) (unitG z o (B14.rt R12.w1))))
    (smulG14 (a (B14.rt R12.w2)) (unitG z o (B14.rt R12.w2))))
    (smulG14 (a (B14.rt R12.w3)) (unitG z o (B14.rt R12.w3)))

/-- **Linear combination of the basis** `Σ_k a_k · basis k` in `DerParam` (with `DerParam.add`,
`DerParam.smul`). -/
def lcomb (a : B14 → QStar) : DerParam :=
  ((((((((((((((basis B14.h1).smul (a B14.h1)).add ((basis B14.h2).smul (a B14.h2))).add
    ((basis (B14.rt R12.e12)).smul (a (B14.rt R12.e12)))).add
    ((basis (B14.rt R12.e13)).smul (a (B14.rt R12.e13)))).add
    ((basis (B14.rt R12.e21)).smul (a (B14.rt R12.e21)))).add
    ((basis (B14.rt R12.e23)).smul (a (B14.rt R12.e23)))).add
    ((basis (B14.rt R12.e31)).smul (a (B14.rt R12.e31)))).add
    ((basis (B14.rt R12.e32)).smul (a (B14.rt R12.e32)))).add
    ((basis (B14.rt R12.v1)).smul (a (B14.rt R12.v1)))).add
    ((basis (B14.rt R12.v2)).smul (a (B14.rt R12.v2)))).add
    ((basis (B14.rt R12.v3)).smul (a (B14.rt R12.v3)))).add
    ((basis (B14.rt R12.w1)).smul (a (B14.rt R12.w1)))).add
    ((basis (B14.rt R12.w2)).smul (a (B14.rt R12.w2)))).add
    ((basis (B14.rt R12.w3)).smul (a (B14.rt R12.w3)))

/-- Symbolic coefficients (variables `0..13`). -/
def sA : B14 → PE
  | k => coordG k sX

/-- The tuple of coefficients, in coordinate layout. -/
def coefTuple {α : Type} (a : B14 → α) : G14 α :=
  ⟨a B14.h1, a (B14.rt R12.e12), a (B14.rt R12.e13), a (B14.rt R12.e21), a B14.h2, a (B14.rt R12.e23),
   a (B14.rt R12.e31), a (B14.rt R12.e32), a (B14.rt R12.v1), a (B14.rt R12.v2), a (B14.rt R12.v3),
   a (B14.rt R12.w1), a (B14.rt R12.w2), a (B14.rt R12.w3)⟩

theorem c_lcomb : checkG (lcombG PE.zero PE.one sA) (coefTuple sA) = true := by decide +kernel

theorem cd_lcomb (a : B14 → QStar) : cd (lcomb a) = coefTuple a := by
  show addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14
    (addG14 (smulG14 (a B14.h1) (cd (basis B14.h1))) (smulG14 (a B14.h2) (cd (basis B14.h2))))
    (smulG14 (a (B14.rt R12.e12)) (cd (basis (B14.rt R12.e12)))))
    (smulG14 (a (B14.rt R12.e13)) (cd (basis (B14.rt R12.e13)))))
    (smulG14 (a (B14.rt R12.e21)) (cd (basis (B14.rt R12.e21)))))
    (smulG14 (a (B14.rt R12.e23)) (cd (basis (B14.rt R12.e23)))))
    (smulG14 (a (B14.rt R12.e31)) (cd (basis (B14.rt R12.e31)))))
    (smulG14 (a (B14.rt R12.e32)) (cd (basis (B14.rt R12.e32)))))
    (smulG14 (a (B14.rt R12.v1)) (cd (basis (B14.rt R12.v1)))))
    (smulG14 (a (B14.rt R12.v2)) (cd (basis (B14.rt R12.v2)))))
    (smulG14 (a (B14.rt R12.v3)) (cd (basis (B14.rt R12.v3)))))
    (smulG14 (a (B14.rt R12.w1)) (cd (basis (B14.rt R12.w1)))))
    (smulG14 (a (B14.rt R12.w2)) (cd (basis (B14.rt R12.w2)))))
    (smulG14 (a (B14.rt R12.w3)) (cd (basis (B14.rt R12.w3)))) = _
  rw [cd_basis, cd_basis, cd_basis, cd_basis, cd_basis, cd_basis, cd_basis, cd_basis, cd_basis, cd_basis,
    cd_basis, cd_basis, cd_basis, cd_basis]
  exact evG_of_check (valG14q (coefTuple a) (constG 𝟘) 𝟘 𝟘) c_lcomb

/-- The coefficients of a parameter triple in the basis. -/
def coef (P : DerParam) (k : B14) : QStar := coordG k (cd P)

theorem coordG_coefTuple {α : Type} (a : B14 → α) (k : B14) : coordG k (coefTuple a) = a k := by
  cases k with
  | h1 => rfl
  | h2 => rfl
  | rt r => cases r <;> rfl

/-- **Coordinate extraction**: the coefficients of `lcomb a` are `a`. -/
theorem coef_lcomb (a : B14 → QStar) (k : B14) : coef (lcomb a) k = a k := by
  unfold coef
  rw [cd_lcomb, coordG_coefTuple]

/-- **Spanning**: every element of the derivation algebra is the combination of the basis with its
coefficients. -/
theorem lcomb_coef (P : DerParam) : lcomb (coef P) = P := by
  apply cd_inj
  rw [cd_lcomb]
  rfl

/-- **Coordinate uniqueness.** -/
theorem lcomb_inj {a a' : B14 → QStar} (h : lcomb a = lcomb a') (k : B14) : a k = a' k := by
  rw [← coef_lcomb a k, h, coef_lcomb]

/-- **Phase A: the fourteen elements form a `QStar`-basis**: every `P` is a combination of them, and
the coefficients are unique. -/
theorem basis_spans_unique (P : DerParam) :
    lcomb (coef P) = P ∧ ∀ a : B14 → QStar, lcomb a = P → ∀ k, a k = coef P k :=
  ⟨lcomb_coef P, fun a h k => by rw [← h, coef_lcomb]⟩

/-! ## Phase A — the diagonal subalgebra -/

/-- Generic diagonal tuple `diag(h₁, h₂, −(h₁ + h₂))`. -/
def cartanG {α : Type} (z h1 h2 : α) : G14 α := ⟨h1, z, z, z, h2, z, z, z, z, z, z, z, z, z⟩

/-- **The diagonal element** `H = diag(h₁, h₂, h₃)`, `h₃ = −(h₁ + h₂)`, `ν = 0`, `β = 0`. -/
def cartan (h1 h2 : QStar) : DerParam := ofG (cartanG 𝟘 h1 h2)

theorem cd_cartan (h1 h2 : QStar) : cd (cartan h1 h2) = cartanG 𝟘 h1 h2 := cd_ofG _

theorem mat_cartan (h1 h2 : QStar) : mat (cartan h1 h2).S = ⟨h1, 𝟘, 𝟘, 𝟘, h2, 𝟘, 𝟘, 𝟘, -(h1 + h2)⟩ := by
  rw [mat_eq_matG, cd_cartan]
  rfl

/-- The diagonal matrix of a diagonal element with prescribed trace-zero entries `h₁, h₂, h₃`. -/
theorem mat_cartan_h3 {h1 h2 h3 : QStar} (h : h1 + h2 + h3 = 𝟘) :
    mat (cartan h1 h2).S = ⟨h1, 𝟘, 𝟘, 𝟘, h2, 𝟘, 𝟘, 𝟘, h3⟩ := by
  rw [mat_cartan]
  have e : h3 = -(h1 + h2) := by
    rw [add_comm] at h
    exact add_eq_zero_iff_eq_neg h
  rw [e]

/-- Membership in the diagonal subalgebra: all twelve off-diagonal coordinates vanish. -/
def InCartan (P : DerParam) : Prop := ∀ r : R12, coordG (B14.rt r) (cd P) = 𝟘

theorem inCartan_cartan (h1 h2 : QStar) : InCartan (cartan h1 h2) := by
  intro r
  rw [cd_cartan]
  cases r <;> rfl

theorem inCartan_iff (P : DerParam) : InCartan P ↔ P = cartan (cd P).m11 (cd P).m22 := by
  constructor
  · intro h
    apply cd_inj
    rw [cd_cartan]
    exact G14.ext' rfl (h R12.e12) (h R12.e13) (h R12.e21) rfl (h R12.e23) (h R12.e31) (h R12.e32)
      (h R12.v1) (h R12.v2) (h R12.v3) (h R12.w1) (h R12.w2) (h R12.w3)
  · intro h
    rw [h]
    exact inCartan_cartan _ _

theorem cartan_inj {a b c d : QStar} (h : cartan a b = cartan c d) : a = c ∧ b = d := by
  have e := congrArg cd h
  rw [cd_cartan, cd_cartan] at e
  exact ⟨congrArg G14.m11 e, congrArg G14.m22 e⟩

/-- `cartan h₁ h₂ = h₁ · basis h1 + h₂ · basis h2`: the diagonal subalgebra is two-dimensional,
spanned by the two diagonal basis elements. -/
theorem cartan_eq_comb (h1 h2 : QStar) :
    cartan h1 h2 = ((basis B14.h1).smul h1).add ((basis B14.h2).smul h2) := by
  apply cd_inj
  rw [cd_cartan, cd_add, cd_smul, cd_smul, cd_basis, cd_basis]
  apply G14.ext'
  · show h1 = h1 * 𝟙 + h2 * 𝟘
    rw [mul_one, mul_zero, add_zero]
  all_goals first
    | (show 𝟘 = h1 * 𝟘 + h2 * 𝟘; rw [mul_zero, mul_zero, add_zero])
    | (show h2 = h1 * 𝟘 + h2 * 𝟙; rw [mul_one, mul_zero, zero_add])

theorem cartan_add (a b c d : QStar) : (cartan a b).add (cartan c d) = cartan (a + c) (b + d) := by
  apply cd_inj
  rw [cd_add, cd_cartan, cd_cartan, cd_cartan]
  exact G14.ext' rfl (add_zero _) (add_zero _) (add_zero _) rfl (add_zero _) (add_zero _) (add_zero _)
    (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _) (add_zero _)

theorem cartan_smul (k a b : QStar) : (cartan a b).smul k = cartan (k * a) (k * b) := by
  apply cd_inj
  rw [cd_smul, cd_cartan, cd_cartan]
  exact G14.ext' rfl (mul_zero _) (mul_zero _) (mul_zero _) rfl (mul_zero _) (mul_zero _) (mul_zero _)
    (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _) (mul_zero _)

theorem c_cartan_comm : checkG (brG PE.zero PE.one (cartanG PE.zero sH1 sH2) (cartanG PE.zero sX.m11 sX.m12))
    (constG PE.zero) = true := by decide +kernel

/-- **The diagonal subalgebra is abelian**: `[H, H'] = 0`. -/
theorem cartan_bracket_cartan (a b c d : QStar) : (cartan a b).bracket (cartan c d) = DerParam.zero := by
  apply cd_inj
  rw [cd_bracket, cd_cartan, cd_cartan, cd_zero]
  exact evG_of_check (valG14q ⟨c, d, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ (constG 𝟘) a b) c_cartan_comm

/-- **The diagonal subalgebra is a two-dimensional abelian Lie subalgebra**: it contains `0`, is
closed under addition, scaling and the bracket, and every bracket inside it vanishes. -/
theorem cartan_subalgebra :
    InCartan DerParam.zero ∧
    (∀ P Q, InCartan P → InCartan Q → InCartan (P.add Q)) ∧
    (∀ (k : QStar) P, InCartan P → InCartan (P.smul k)) ∧
    (∀ P Q, InCartan P → InCartan Q → P.bracket Q = DerParam.zero) := by
  refine ⟨fun r => by cases r <;> rfl, fun P Q hP hQ => ?_, fun k P hP => ?_, fun P Q hP hQ => ?_⟩
  · rw [(inCartan_iff P).mp hP, (inCartan_iff Q).mp hQ, cartan_add]
    exact inCartan_cartan _ _
  · rw [(inCartan_iff P).mp hP, cartan_smul]
    exact inCartan_cartan _ _
  · rw [(inCartan_iff P).mp hP, (inCartan_iff Q).mp hQ]
    exact cartan_bracket_cartan _ _ _ _

end Zorn
end LocalStar
end
