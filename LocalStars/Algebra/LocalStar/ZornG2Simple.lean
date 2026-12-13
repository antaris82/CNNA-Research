module

public import LocalStar.ZornG2Structure

@[expose] public section

/-!
# Task 37, Phase D — classification gate: self-centralizing Cartan subalgebra and simplicity

Carrier: the Task 36 Lie algebra `DerParam` with `DerParam.bracket`.

* `cartan_subalgebra_props`: the diagonal subalgebra is abelian, **self-centralizing**
  (`centralizer_cartan`, Phase B) and acts diagonalizably (root decomposition, Phase B).
* **Simplicity** (`derParam_simple`): every ideal (a subset closed under addition, scaling and
  brackets with arbitrary elements) that contains a nonzero element is everything; the algebra is not
  abelian (`derParam_nonabelian`).

Proof of simplicity.  (1) *Weight isolation*: for a diagonal `H₀`, `Y ↦ [H₀, Y] − z Y` stays in the
ideal and multiplies every coordinate by `(weight − z)`; applying it for the integer values
`z ∈ {−2, …, 2}` different from the target weight (in both directions `h₁`, `h₂`) kills every
coordinate of a different weight and multiplies the target coordinate by a nonzero integer
(`kill_coord`, kernel-checked table `killTable`).  Hence a nonzero element of an ideal yields either
a root vector or a nonzero diagonal element in the ideal.  (2) A root vector `E_r` yields the nonzero
diagonal element `[E_{−r}, E_r]`.  (3) A nonzero diagonal element yields `V₁` (directly, or through
`V₂` and `[W₂, V₂]`).  (4) From `V₁` an explicit chain of integer brackets produces all fourteen basis
vectors (`ideal_all_of_V1`).

**Not claimed.**  No bracket-preserving isomorphism with an independently defined split `g₂` model is
constructed here; that identification remains OPEN (see the report).
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

open PolyId

/-! ## The diagonal subalgebra is a Cartan subalgebra -/

/-- **The diagonal subalgebra is abelian, self-centralizing, and acts diagonalizably**: its
centralizer is itself, and the whole algebra is the direct sum of it and the twelve root lines. -/
theorem cartan_subalgebra_props :
    (∀ a b c d : QStar, (cartan a b).bracket (cartan c d) = DerParam.zero) ∧
    (∀ X : DerParam, (∀ h1 h2 : QStar, (cartan h1 h2).bracket X = DerParam.zero) ↔ InCartan X) ∧
    (∀ X : DerParam, X = (cartan (coef X B14.h1) (coef X B14.h2)).add (rootPart (fun r => coef X (B14.rt r)))) ∧
    (∀ r : R12, rootSpace (rootWt r) (rootVec r) ∧ rootVec r ≠ DerParam.zero) :=
  ⟨cartan_bracket_cartan, centralizer_cartan, root_decomposition, fun r => ⟨rootSpace_rootVec r, rootVec_ne_zero r⟩⟩

/-! ## Ideals -/

/-- An ideal of the derivation algebra. -/
structure IsIdeal (I : DerParam → Prop) : Prop where
  add_mem : ∀ {X Y : DerParam}, I X → I Y → I (X.add Y)
  smul_mem : ∀ (c : QStar) {X : DerParam}, I X → I (X.smul c)
  bracket_mem : ∀ (X : DerParam) {Y : DerParam}, I Y → I (X.bracket Y)

section Ideal

variable {I : DerParam → Prop}

theorem ideal_of_smul (hI : IsIdeal I) {X : DerParam} {c : QStar} (hc : c ≠ 𝟘) (h : I (X.smul c)) : I X := by
  have e := hI.smul_mem (inv c) h
  rw [smul_smul', inv_mul_cancel' hc, smul_one'] at e
  exact e

theorem neg_eq_smul (P : DerParam) : P.neg = P.smul (-𝟙) := by
  apply cd_inj
  rw [cd_neg, cd_smul]
  exact G14.ext' (neg_one_mul' _) (neg_one_mul' _) (neg_one_mul' _) (neg_one_mul' _) (neg_one_mul' _)
    (neg_one_mul' _) (neg_one_mul' _) (neg_one_mul' _) (neg_one_mul' _) (neg_one_mul' _) (neg_one_mul' _)
    (neg_one_mul' _) (neg_one_mul' _) (neg_one_mul' _)
where
  neg_one_mul' (a : QStar) : -a = -𝟙 * a := by rw [neg_mul, one_mul]

/-- Ideals are also closed under brackets with the member on the left. -/
theorem ideal_bracket_left (hI : IsIdeal I) {X : DerParam} (h : I X) (Y : DerParam) : I (X.bracket Y) := by
  rw [DerParam.bracket_antisymm Y X, neg_eq_smul]
  exact hI.smul_mem _ (hI.bracket_mem Y h)

theorem ideal_lmul_int (hI : IsIdeal I) (c : G14 TreeZ) {d : G14 TreeZ} (h : I (ofZel d)) :
    I (ofZel (brG 𝟘 𝟙 c d)) := by
  rw [← ofZel_bracket]
  exact hI.bracket_mem _ h

theorem ideal_unit_of (hI : IsIdeal I) (k : B14) {c : G14 TreeZ} (h : I (ofZel c))
    (hc : beqG c (smulG14 (coordG k c) (unitZ k)) = true) (hn : coordG k c ≠ 𝟘) : I (basis k) := by
  apply ideal_of_smul hI (zq_ne_zero hn)
  rw [basis_eq_ofZel, ofZel_smul, ← beqG_sound hc]
  exact h

theorem ideal_lcomb (hI : IsIdeal I) (h : ∀ k, I (basis k)) (a : B14 → QStar) : I (lcomb a) := by
  unfold lcomb
  exact (hI.add_mem (hI.add_mem (hI.add_mem (hI.add_mem (hI.add_mem (hI.add_mem (hI.add_mem (hI.add_mem (hI.add_mem (hI.add_mem (hI.add_mem (hI.add_mem (hI.add_mem (hI.smul_mem _ (h _)) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _))) (hI.smul_mem _ (h _)))

theorem ideal_all_of_basis (hI : IsIdeal I) (h : ∀ k, I (basis k)) (Y : DerParam) : I Y := by
  rw [← lcomb_coef Y]
  exact ideal_lcomb hI h _

/-- **From `V₁` to everything** by an explicit chain of integer brackets: `H₀ = [W₁, V₁] = diag(−2, 1, 1)`
gives ten root vectors (`[E_r, H₀] = −r(H₀) E_r` with `r(H₀) ≠ 0`), then `E₂₃ = [E₂₁, E₁₃]`,
`E₃₂ = [E₃₁, E₁₂]`, `diag(1, 0, −1) = [E₁₃, E₃₁]`, `diag(0, 1, −1) = [E₂₃, E₃₂]`. -/
theorem ideal_all_of_V1 (hI : IsIdeal I) (hV : I (rootVec R12.v1)) (Y : DerParam) : I Y := by
  rw [rootVec_eq_ofZel] at hV
  have hH0 := ideal_lmul_int hI (unitZ (B14.rt R12.w1)) hV
  have h_e12 : I (basis (B14.rt R12.e12)) :=
    ideal_unit_of hI (B14.rt R12.e12) (ideal_lmul_int hI (unitZ (B14.rt R12.e12)) hH0) (by decide) (by decide)
  have h_e13 : I (basis (B14.rt R12.e13)) :=
    ideal_unit_of hI (B14.rt R12.e13) (ideal_lmul_int hI (unitZ (B14.rt R12.e13)) hH0) (by decide) (by decide)
  have h_e21 : I (basis (B14.rt R12.e21)) :=
    ideal_unit_of hI (B14.rt R12.e21) (ideal_lmul_int hI (unitZ (B14.rt R12.e21)) hH0) (by decide) (by decide)
  have h_e31 : I (basis (B14.rt R12.e31)) :=
    ideal_unit_of hI (B14.rt R12.e31) (ideal_lmul_int hI (unitZ (B14.rt R12.e31)) hH0) (by decide) (by decide)
  have h_v1 : I (basis (B14.rt R12.v1)) :=
    ideal_unit_of hI (B14.rt R12.v1) (ideal_lmul_int hI (unitZ (B14.rt R12.v1)) hH0) (by decide) (by decide)
  have h_v2 : I (basis (B14.rt R12.v2)) :=
    ideal_unit_of hI (B14.rt R12.v2) (ideal_lmul_int hI (unitZ (B14.rt R12.v2)) hH0) (by decide) (by decide)
  have h_v3 : I (basis (B14.rt R12.v3)) :=
    ideal_unit_of hI (B14.rt R12.v3) (ideal_lmul_int hI (unitZ (B14.rt R12.v3)) hH0) (by decide) (by decide)
  have h_w1 : I (basis (B14.rt R12.w1)) :=
    ideal_unit_of hI (B14.rt R12.w1) (ideal_lmul_int hI (unitZ (B14.rt R12.w1)) hH0) (by decide) (by decide)
  have h_w2 : I (basis (B14.rt R12.w2)) :=
    ideal_unit_of hI (B14.rt R12.w2) (ideal_lmul_int hI (unitZ (B14.rt R12.w2)) hH0) (by decide) (by decide)
  have h_w3 : I (basis (B14.rt R12.w3)) :=
    ideal_unit_of hI (B14.rt R12.w3) (ideal_lmul_int hI (unitZ (B14.rt R12.w3)) hH0) (by decide) (by decide)
  rw [basis_eq_ofZel] at h_e13 h_e12 h_e31
  have h_e23 : I (basis (B14.rt R12.e23)) :=
    ideal_unit_of hI (B14.rt R12.e23) (ideal_lmul_int hI (unitZ (B14.rt R12.e21)) h_e13) (by decide) (by decide)
  have h_e32 : I (basis (B14.rt R12.e32)) :=
    ideal_unit_of hI (B14.rt R12.e32) (ideal_lmul_int hI (unitZ (B14.rt R12.e31)) h_e12) (by decide) (by decide)
  have h_h1 : I (basis B14.h1) :=
    ideal_unit_of hI B14.h1 (ideal_lmul_int hI (unitZ (B14.rt R12.e13)) h_e31) (by decide) (by decide)
  rw [basis_eq_ofZel] at h_e23 h_e32
  have h_h2 : I (basis B14.h2) :=
    ideal_unit_of hI B14.h2 (ideal_lmul_int hI (unitZ (B14.rt R12.e23)) h_e32) (by decide) (by decide)
  rw [← basis_eq_ofZel] at h_e13 h_e12 h_e31 h_e23 h_e32
  apply ideal_all_of_basis hI
  intro k
  cases k with
  | h1 => exact h_h1
  | h2 => exact h_h2
  | rt r => cases r with
    | e12 => exact h_e12
    | e13 => exact h_e13
    | e21 => exact h_e21
    | e23 => exact h_e23
    | e31 => exact h_e31
    | e32 => exact h_e32
    | v1 => exact h_v1
    | v2 => exact h_v2
    | v3 => exact h_v3
    | w1 => exact h_w1
    | w2 => exact h_w2
    | w3 => exact h_w3

/-- A diagonal element `H` in an ideal puts every root vector `E_r` with `r(H) ≠ 0` in the ideal. -/
theorem ideal_root_of_eval (hI : IsIdeal I) {a b : QStar} (h : I (cartan a b)) (r : R12)
    (hr : wev (rootWt r) a b ≠ 𝟘) : I (rootVec r) := by
  apply ideal_of_smul hI hr
  rw [← rootSpace_rootVec r a b]
  exact ideal_bracket_left hI h _

theorem wev_v1 (a b : QStar) : wev (rootWt R12.v1) a b = a := by
  show zq zP1 * a + zq z0 * b = a
  rw [zq_P1, zq_z0, one_mul, zero_mul, add_zero]

theorem wev_v2 (a b : QStar) : wev (rootWt R12.v2) a b = b := wev_alpha a b

/-- **A nonzero diagonal element generates everything.** -/
theorem ideal_all_of_cartan (hI : IsIdeal I) {a b : QStar} (h : I (cartan a b)) (hab : a ≠ 𝟘 ∨ b ≠ 𝟘)
    (Y : DerParam) : I Y := by
  cases decEqK a 𝟘 with
  | isFalse ha =>
    exact ideal_all_of_V1 hI (ideal_root_of_eval hI h R12.v1 (by rw [wev_v1]; exact ha)) Y
  | isTrue ha =>
    have hb : b ≠ 𝟘 := hab.elim (fun h' => absurd ha h') id
    have hV2 := ideal_root_of_eval hI h R12.v2 (by rw [wev_v2]; exact hb)
    rw [rootVec_eq_ofZel] at hV2
    have hH := ideal_lmul_int hI (unitZ (B14.rt R12.w2)) hV2
    have hV1 : I (basis (B14.rt R12.v1)) :=
      ideal_unit_of hI (B14.rt R12.v1) (ideal_lmul_int hI (unitZ (B14.rt R12.v1)) hH) (by decide) (by decide)
    exact ideal_all_of_V1 hI hV1 Y

theorem coroot_nonzero (r : R12) :
    coordG B14.h1 (brZ (B14.rt (opp r)) (B14.rt r)) ≠ 𝟘 ∨ coordG B14.h2 (brZ (B14.rt (opp r)) (B14.rt r)) ≠ 𝟘 := by
  cases r <;> first | exact Or.inl (by decide) | exact Or.inr (by decide)

theorem brZ_opp_cartan (r : R12) : brZ (B14.rt (opp r)) (B14.rt r) =
    cartanG 𝟘 (coordG B14.h1 (brZ (B14.rt (opp r)) (B14.rt r))) (coordG B14.h2 (brZ (B14.rt (opp r)) (B14.rt r))) := by
  cases r <;> exact beqG_sound (by decide)

/-- **A root vector generates everything** (through the nonzero diagonal element `[E_{−r}, E_r]`). -/
theorem ideal_all_of_root (hI : IsIdeal I) (r : R12) (h : I (rootVec r)) (Y : DerParam) : I Y := by
  have hH := hI.bracket_mem (rootVec (opp r)) h
  unfold rootVec at hH
  rw [basis_bracket, brZ_opp_cartan, ofZel_cartan] at hH
  exact ideal_all_of_cartan hI hH ((coroot_nonzero r).elim (fun e => Or.inl (zq_ne_zero e))
    (fun e => Or.inr (zq_ne_zero e))) Y

/-! ## Weight isolation -/

/-- The two coordinate directions of the diagonal subalgebra. -/
def selC : Bool → DerParam
  | true => cartan 𝟙 𝟘
  | false => cartan 𝟘 𝟙

def selZ : Bool → TreeZ × TreeZ → TreeZ
  | true, c => c.1
  | false, c => c.2

/-- `Y ↦ [H_j, Y] − z Y`. -/
def killOp (j : Bool) (z : TreeZ) (Y : DerParam) : DerParam := ((selC j).bracket Y).add (Y.smul (-(zq z)))

theorem wev_selC (j : Bool) (c : TreeZ × TreeZ) :
    wev (wtZ c) (cd (selC j)).m11 (cd (selC j)).m22 = zq (selZ j c) := by
  cases j with
  | true =>
    unfold selC
    rw [cd_cartan]
    exact wev_one_zero _
  | false =>
    unfold selC
    rw [cd_cartan]
    exact wev_zero_one _

theorem selC_eq (j : Bool) : selC j = cartan (cd (selC j)).m11 (cd (selC j)).m22 := by
  cases j with
  | true =>
    unfold selC
    rw [cd_cartan]
    rfl
  | false =>
    unfold selC
    rw [cd_cartan]
    rfl

theorem kill_coord (j : Bool) (z : TreeZ) (Y : DerParam) (m : B14) :
    coordG m (cd (killOp j z Y)) = zq (selZ j (wcode m) + -z) * coordG m (cd Y) := by
  unfold killOp
  rw [cd_add, coordG_add, selC_eq j, coord_adH, cd_smul, coordG_smul, wev_selC, zq_add, zq_neg,
    right_distrib]

/-- Iterated isolation steps. -/
def killSeq (j : Bool) : List TreeZ → DerParam → DerParam
  | [], Y => Y
  | z :: l, Y => killOp j z (killSeq j l Y)

/-- The integer factor produced by `killSeq`. -/
def prodK (j : Bool) (c : TreeZ × TreeZ) : List TreeZ → TreeZ
  | [] => 𝟙
  | z :: l => (selZ j c + -z) * prodK j c l

theorem killSeq_coord (j : Bool) (Y : DerParam) (m : B14) :
    (l : List TreeZ) → coordG m (cd (killSeq j l Y)) = zq (prodK j (wcode m) l) * coordG m (cd Y)
  | [] => (one_mul _).symm
  | z :: l => by
    show coordG m (cd (killOp j z (killSeq j l Y))) = zq ((selZ j (wcode m) + -z) * prodK j (wcode m) l) * _
    rw [kill_coord, killSeq_coord j Y m l, zq_mul, mul_assoc]

theorem killSeq_mem (hI : IsIdeal I) (j : Bool) {Y : DerParam} (h : I Y) : (l : List TreeZ) → I (killSeq j l Y)
  | [] => h
  | _ :: l => hI.add_mem (hI.bracket_mem _ (killSeq_mem hI j h l)) (hI.smul_mem _ (killSeq_mem hI j h l))

/-- The integer values `−2, …, 2` different from `a`. -/
def others (a : TreeZ) : List TreeZ := [zM2, zM1, z0, zP1, zP2].filter (fun z => !(decide (z = a)))

/-- Isolation of the weight of the label `k`. -/
def isolate (k : B14) (X : DerParam) : DerParam :=
  killSeq false (others (wcode k).2) (killSeq true (others (wcode k).1) X)

/-- The total integer factor of `isolate k` on the coordinate `m`. -/
def isoFactor (k m : B14) : TreeZ :=
  prodK false (wcode m) (others (wcode k).2) * prodK true (wcode m) (others (wcode k).1)

theorem isolate_coord (k : B14) (X : DerParam) (m : B14) :
    coordG m (cd (isolate k X)) = zq (isoFactor k m) * coordG m (cd X) := by
  unfold isolate isoFactor
  rw [killSeq_coord, killSeq_coord, ← mul_assoc, ← zq_mul]

def allB : List B14 := [B14.h1, B14.h2, (B14.rt R12.e12), (B14.rt R12.e13), (B14.rt R12.e21), (B14.rt R12.e23), (B14.rt R12.e31), (B14.rt R12.e32), (B14.rt R12.v1), (B14.rt R12.v2), (B14.rt R12.v3), (B14.rt R12.w1), (B14.rt R12.w2), (B14.rt R12.w3)]

theorem mem_allB (k : B14) : k ∈ allB := by
  cases k with
  | h1 => exact List.Mem.head _
  | h2 => exact List.Mem.tail _ (List.Mem.head _)
  | rt r => cases r with
    | e12 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    | e13 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
    | e21 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
    | e23 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))
    | e31 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))
    | e32 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))
    | v1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
    | v2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
    | v3 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))
    | w1 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))
    | w2 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))))))
    | w3 => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))))))

/-- Boolean certificate: the isolation factor is nonzero exactly on the coordinates of the same weight. -/
def isoOK (k m : B14) : Bool :=
  if decide (wcode m = wcode k) then !(decide (isoFactor k m = 𝟘)) else decide (isoFactor k m = 𝟘)

theorem killTable : (allB.all fun k => allB.all fun m => isoOK k m) = true := by decide +kernel

theorem isoOK_true (k m : B14) : isoOK k m = true :=
  List.all_eq_true.mp (List.all_eq_true.mp killTable k (mem_allB k)) m (mem_allB m)

theorem isoFactor_ne (k m : B14) (h : wcode m = wcode k) : isoFactor k m ≠ 𝟘 := by
  have e := isoOK_true k m
  unfold isoOK at e
  rw [ite_eq_left (decide_eq_true h), Bool.not_eq_true'] at e
  exact of_decide_eq_false e

theorem isoFactor_eq (k m : B14) (h : wcode m ≠ wcode k) : isoFactor k m = 𝟘 := by
  have e := isoOK_true k m
  unfold isoOK at e
  rw [ite_eq_right (fun e' => h (of_decide_eq_true e'))] at e
  exact of_decide_eq_true e

theorem isolate_mem (hI : IsIdeal I) (k : B14) {X : DerParam} (h : I X) : I (isolate k X) :=
  killSeq_mem hI false (killSeq_mem hI true h _) _

/-! ## Simplicity -/

/-- **Simplicity of the complete derivation algebra**: an ideal containing a nonzero element contains
every element. -/
theorem derParam_simple (hI : IsIdeal I) {X : DerParam} (hX : I X) (hne : X ≠ DerParam.zero) (Y : DerParam) :
    I Y := by
  have hne' : cd X ≠ constG 𝟘 := fun e => hne (cd_inj (e.trans cd_zero.symm))
  obtain ⟨k, hk⟩ := exists_coord_ne hne'
  have hiso := isolate_mem hI k hX
  have hc : ∀ m, coordG m (cd (isolate k X)) = if decide (wcode m = wcode k) then
      zq (isoFactor k m) * coordG m (cd X) else 𝟘 := fun m => by
    rw [isolate_coord]
    cases hm : decide (wcode m = wcode k) with
    | true => rfl
    | false =>
      show _ = 𝟘
      rw [isoFactor_eq k m (of_decide_eq_false hm), zq_zero, zero_mul]
  cases k with
  | rt r =>
    have e : isolate (B14.rt r) X = (rootVec r).smul (zq (isoFactor (B14.rt r) (B14.rt r)) * coordG (B14.rt r) (cd X)) := by
      apply cd_inj
      apply G14.ext_coord
      intro m
      rw [hc m, cd_smul, coordG_smul]
      unfold rootVec
      rw [cd_basis, coordG_unit_root]
      cases hm : decide (wcode m = wcode (B14.rt r)) with
      | true =>
        have e2 := wcode_eq_root (of_decide_eq_true hm)
        cases e2
        have e3 : B14.isRoot r (B14.rt r) = true := decide_eq_true rfl
        rw [e3]
        exact (mul_one _).symm
      | false =>
        cases hr : B14.isRoot r m with
        | true =>
          cases m with
          | h1 => exact absurd hr (by cases r <;> decide)
          | h2 => exact absurd hr (by cases r <;> decide)
          | rt s =>
            exact absurd (of_decide_eq_true hr) (fun e' => Bool.noConfusion (hm.symm.trans (decide_eq_true e')))
        | false => exact (mul_zero _).symm
    rw [e] at hiso
    exact ideal_all_of_root hI r (ideal_of_smul hI (mul_ne_zero' (zq_ne_zero (isoFactor_ne _ _ rfl)) hk) hiso) Y
  | h1 =>
    have hc1 := hc B14.h1
    have hc2 := hc B14.h2
    have hcr : ∀ r, coordG (B14.rt r) (cd (isolate B14.h1 X)) = 𝟘 := fun r => by
      rw [hc (B14.rt r)]
      exact ite_eq_right (fun e' => rcode_ne_zero r (of_decide_eq_true e'))
    have hcart := (inCartan_iff _).mp hcr
    rw [hcart] at hiso
    apply ideal_all_of_cartan hI hiso
    left
    show coordG B14.h1 (cd (isolate B14.h1 X)) ≠ 𝟘
    rw [hc1]
    exact mul_ne_zero' (zq_ne_zero (isoFactor_ne _ _ rfl)) hk
  | h2 =>
    have hc2 := hc B14.h2
    have hcr : ∀ r, coordG (B14.rt r) (cd (isolate B14.h2 X)) = 𝟘 := fun r => by
      rw [hc (B14.rt r)]
      exact ite_eq_right (fun e' => rcode_ne_zero r (of_decide_eq_true e'))
    have hcart := (inCartan_iff _).mp hcr
    rw [hcart] at hiso
    apply ideal_all_of_cartan hI hiso
    right
    show coordG B14.h2 (cd (isolate B14.h2 X)) ≠ 𝟘
    rw [hc2]
    exact mul_ne_zero' (zq_ne_zero (isoFactor_ne _ _ rfl)) hk

/-- The derivation algebra is not abelian: `[E₁₂, E₂₁] = diag(1, −1, 0) ≠ 0`. -/
theorem derParam_nonabelian : ∃ X Y : DerParam, X.bracket Y ≠ DerParam.zero :=
  ⟨eB, fB, fun e => absurd (cartan_inj ((corootB_eq.symm.trans e).trans
    (cd_inj (by rw [cd_zero, cd_cartan]; rfl) : DerParam.zero = cartan 𝟘 𝟘))).1 (fun h => zero_ne_one h.symm)⟩

/-- **Phase D summary.**  The diagonal subalgebra is self-centralizing, and the derivation algebra is
simple and non-abelian.  (Proper nonzero ideals do not exist.) -/
theorem phaseD_gate :
    (∀ X : DerParam, (∀ h1 h2 : QStar, (cartan h1 h2).bracket X = DerParam.zero) ↔ InCartan X) ∧
    (∀ I : DerParam → Prop, IsIdeal I → (∃ X, I X ∧ X ≠ DerParam.zero) → ∀ Y, I Y) ∧
    (∃ X Y : DerParam, X.bracket Y ≠ DerParam.zero) :=
  ⟨centralizer_cartan, fun _ hI ⟨_, hX, hne⟩ Y => derParam_simple hI hX hne Y, derParam_nonabelian⟩

end Ideal

end Zorn
end LocalStar
end
