module

public import LocalStar.ZornG2Coord

@[expose] public section

/-!
# Task 37, Phase B — the root decomposition of the complete Zorn derivation algebra

Carrier: the Task 36 Lie algebra `DerParam` with `DerParam.bracket`; diagonal subalgebra
`cartan h₁ h₂ = diag(h₁, h₂, h₃)`, `h₃ = −(h₁ + h₂)` (Phase A).

* A **weight** is a `QStar`-linear functional on the diagonal subalgebra, i.e. a pair `l = (a, b)`
  acting by `wev l h₁ h₂ = a h₁ + b h₂` (`Wt`).  `rootSpace l X` means
  `[cartan h₁ h₂, X] = (a h₁ + b h₂) X` for **all** `h₁, h₂`.
* `cd_adH`: the adjoint action of every diagonal element in coordinates (one `PolyId` certificate);
  it multiplies each of the fourteen coordinates by its weight.  The weights are the images under
  the Foundation embedding `TreeZ → QStar` of explicit integer codes (`rcode`).
* `bracket_cartan_*`: the displayed formulas `[H, E_ij] = (h_i − h_j) E_ij`, `[H, V_i] = h_i V_i`,
  `[H, W_i] = −h_i W_i` for every trace-zero diagonal `H = diag(h₁, h₂, h₃)`.
* `rootWt_injective`, `rootWt_ne_zero`: the twelve roots are distinct and nonzero;
  `rootSpace_root_iff`: each root space is exactly the line `QStar · rootVec r` (one-dimensional);
  `rootSpace_zero_iff` / `centralizer_cartan`: the zero-weight space, i.e. the centralizer of the
  diagonal subalgebra, is the diagonal subalgebra itself (**self-centralizing**);
  `rootSpace_other`: no other weight has a nonzero weight space; `weights_exact`: the weights with a
  nonzero weight space are exactly `0` and the twelve roots;
  `root_decomposition`, `root_decomposition_unique`: `DerParam = 𝔥 ⊕ ⨁_r QStar · rootVec r`.
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

open PolyId

/-! ## Integer weight codes -/

def z0 : TreeZ := TreeZ.mkZ TreeN.zero TreeN.zero
def zP1 : TreeZ := TreeZ.mkZ TreeN.one TreeN.zero
def zM1 : TreeZ := TreeZ.mkZ TreeN.zero TreeN.one
def zP2 : TreeZ := TreeZ.mkZ (TreeN.succ TreeN.one) TreeN.zero
def zM2 : TreeZ := TreeZ.mkZ TreeN.zero (TreeN.succ TreeN.one)

/-- Generic image of a tree integer `p − n` built from `z`, `o`, `+`, `−`. -/
def zG {α : Type} [Add α] [Neg α] (z o : α) (t : TreeZ) : α :=
  natCastWith z o (fun x y => x + y) t.pos + -natCastWith z o (fun x y => x + y) t.neg

/-- Generic weight evaluation `a h₁ + b h₂` for an integer code `(a, b)`. -/
def wvG {α : Type} [Add α] [Mul α] [Neg α] (z o : α) (c : TreeZ × TreeZ) (h1 h2 : α) : α :=
  zG z o c.1 * h1 + zG z o c.2 * h2

theorem natCastWith_eval {K : Type} [CRing K] (ρ : TreeN → K) :
    (n : TreeN) → (natCastWith PE.zero PE.one (fun x y => x + y) n).eval ρ = natCastWith 𝟘 𝟙 (fun x y => x + y) n
  | [] => rfl
  | _ :: n => by
    show 𝟙 + (natCastWith PE.zero PE.one (fun x y => x + y) n).eval ρ = 𝟙 + natCastWith 𝟘 𝟙 (fun x y => x + y) n
    rw [natCastWith_eval ρ n]

theorem zG_eval {K : Type} [CRing K] (ρ : TreeN → K) (t : TreeZ) : (zG PE.zero PE.one t).eval ρ = zG 𝟘 𝟙 t := by
  show (natCastWith PE.zero PE.one (fun x y => x + y) t.pos).eval ρ +
      -(natCastWith PE.zero PE.one (fun x y => x + y) t.neg).eval ρ = _
  rw [natCastWith_eval, natCastWith_eval]
  rfl

/-- In `QStar` the generic image is the Foundation embedding `TreeQ.ofZ`. -/
theorem zG_eq_zq (t : TreeZ) : zG 𝟘 𝟙 t = zq t := by
  show natCast t.pos + -natCast t.neg = zq t
  rw [TreeQ.natCast_eq_ofZ, TreeQ.natCast_eq_ofZ]
  show zq (TreeZ.ofN t.pos) + -zq (TreeZ.ofN t.neg) = zq t
  rw [← zq_neg, ← zq_add, ← TreeZ.mkZ_eq_sub, TreeZ.mkZ_self]

/-! ## Weights -/

/-- A weight: the linear functional `cartan h₁ h₂ ↦ a h₁ + b h₂` on the diagonal subalgebra. -/
structure Wt where
  a : QStar
  b : QStar

theorem Wt.ext' {l m : Wt} (ha : l.a = m.a) (hb : l.b = m.b) : l = m := by
  cases l
  cases m
  cases ha
  cases hb
  rfl

/-- Evaluation of a weight on `cartan h₁ h₂`. -/
def wev (l : Wt) (h1 h2 : QStar) : QStar := l.a * h1 + l.b * h2

def Wt.zero : Wt := ⟨𝟘, 𝟘⟩
def Wt.add (l m : Wt) : Wt := ⟨l.a + m.a, l.b + m.b⟩
def Wt.neg (l : Wt) : Wt := ⟨-l.a, -l.b⟩

/-- The weight of an integer code. -/
def wtZ (c : TreeZ × TreeZ) : Wt := ⟨zq c.1, zq c.2⟩

theorem wtZ_inj {c d : TreeZ × TreeZ} (h : wtZ c = wtZ d) : c = d := by
  have e1 := zq_injective (congrArg Wt.a h)
  have e2 := zq_injective (congrArg Wt.b h)
  cases c
  cases d
  cases e1
  cases e2
  rfl

theorem wvG_eq (c : TreeZ × TreeZ) (h1 h2 : QStar) : wvG 𝟘 𝟙 c h1 h2 = wev (wtZ c) h1 h2 := by
  unfold wvG wev wtZ
  rw [zG_eq_zq, zG_eq_zq]

theorem wev_one_zero (l : Wt) : wev l 𝟙 𝟘 = l.a := by
  unfold wev
  rw [mul_one, mul_zero, add_zero]

theorem wev_zero_one (l : Wt) : wev l 𝟘 𝟙 = l.b := by
  unfold wev
  rw [mul_one, mul_zero, zero_add]

theorem wev_zeroWt (h1 h2 : QStar) : wev Wt.zero h1 h2 = 𝟘 := by
  unfold wev Wt.zero
  rw [zero_mul, zero_mul, add_zero]

theorem wtZ_z0 : wtZ (z0, z0) = Wt.zero := rfl

/-- Integer weight codes `(a, b)` of the twelve labels: the weight is `H ↦ a h₁ + b h₂`. -/
def rcode : R12 → TreeZ × TreeZ
  | R12.e12 => (zP1, zM1)
  | R12.e13 => (zP2, zP1)
  | R12.e21 => (zM1, zP1)
  | R12.e23 => (zP1, zP2)
  | R12.e31 => (zM2, zM1)
  | R12.e32 => (zM1, zM2)
  | R12.v1 => (zP1, z0)
  | R12.v2 => (z0, zP1)
  | R12.v3 => (zM1, zM1)
  | R12.w1 => (zM1, z0)
  | R12.w2 => (z0, zM1)
  | R12.w3 => (zP1, zP1)

/-- The adjoint action of `cartan h₁ h₂` in coordinates: every coordinate is multiplied by its
weight. -/
def adHG {α : Type} [Add α] [Mul α] [Neg α] (z o h1 h2 : α) (x : G14 α) : G14 α :=
  ⟨wvG z o (z0, z0) h1 h2 * x.m11,
   wvG z o (rcode R12.e12) h1 h2 * x.m12,
   wvG z o (rcode R12.e13) h1 h2 * x.m13,
   wvG z o (rcode R12.e21) h1 h2 * x.m21,
   wvG z o (z0, z0) h1 h2 * x.m22,
   wvG z o (rcode R12.e23) h1 h2 * x.m23,
   wvG z o (rcode R12.e31) h1 h2 * x.m31,
   wvG z o (rcode R12.e32) h1 h2 * x.m32,
   wvG z o (rcode R12.v1) h1 h2 * x.n1,
   wvG z o (rcode R12.v2) h1 h2 * x.n2,
   wvG z o (rcode R12.v3) h1 h2 * x.n3,
   wvG z o (rcode R12.w1) h1 h2 * x.b1,
   wvG z o (rcode R12.w2) h1 h2 * x.b2,
   wvG z o (rcode R12.w3) h1 h2 * x.b3⟩


/-- The weight code of a basis label (the diagonal labels have weight zero). -/
def wcode : B14 → TreeZ × TreeZ
  | B14.h1 => (z0, z0)
  | B14.h2 => (z0, z0)
  | B14.rt r => rcode r

/-- **The twelve roots** (weights of the off-diagonal basis vectors). -/
def rootWt (r : R12) : Wt := wtZ (rcode r)

/-- The root vectors. -/
def rootVec (r : R12) : DerParam := basis (B14.rt r)

/-! ## The adjoint action of the diagonal subalgebra -/

theorem c_adH : checkG (brG PE.zero PE.one (cartanG PE.zero sH1 sH2) sX) (adHG PE.zero PE.one sH1 sH2 sX) = true := by
  decide +kernel

theorem coordG_smul (k : B14) (c : QStar) (x : G14 QStar) : coordG k (smulG14 c x) = c * coordG k x := by
  cases k with
  | h1 => rfl
  | h2 => rfl
  | rt r => cases r <;> rfl

theorem coordG_adHG (k : B14) (h1 h2 : QStar) (x : G14 QStar) :
    coordG k (adHG 𝟘 𝟙 h1 h2 x) = wvG 𝟘 𝟙 (wcode k) h1 h2 * coordG k x := by
  cases k with
  | h1 => rfl
  | h2 => rfl
  | rt r => cases r <;> rfl

theorem wvG_eval {K : Type} [CRing K] (ρ : TreeN → K) (c : TreeZ × TreeZ) (a b : PE) :
    (wvG PE.zero PE.one c a b).eval ρ = wvG 𝟘 𝟙 c (a.eval ρ) (b.eval ρ) := by
  show (zG PE.zero PE.one c.1).eval ρ * a.eval ρ + (zG PE.zero PE.one c.2).eval ρ * b.eval ρ = _
  rw [zG_eval, zG_eval]
  rfl

theorem evG_adHG (h1 h2 : QStar) (x : G14 QStar) :
    evG (valG14q x (constG 𝟘) h1 h2) (adHG PE.zero PE.one sH1 sH2 sX) = adHG 𝟘 𝟙 h1 h2 x :=
  G14.ext' (congrArg (fun t => t * _) (wvG_eval _ _ _ _)) (congrArg (fun t => t * _) (wvG_eval _ _ _ _))
    (congrArg (fun t => t * _) (wvG_eval _ _ _ _)) (congrArg (fun t => t * _) (wvG_eval _ _ _ _))
    (congrArg (fun t => t * _) (wvG_eval _ _ _ _)) (congrArg (fun t => t * _) (wvG_eval _ _ _ _))
    (congrArg (fun t => t * _) (wvG_eval _ _ _ _)) (congrArg (fun t => t * _) (wvG_eval _ _ _ _))
    (congrArg (fun t => t * _) (wvG_eval _ _ _ _)) (congrArg (fun t => t * _) (wvG_eval _ _ _ _))
    (congrArg (fun t => t * _) (wvG_eval _ _ _ _)) (congrArg (fun t => t * _) (wvG_eval _ _ _ _))
    (congrArg (fun t => t * _) (wvG_eval _ _ _ _)) (congrArg (fun t => t * _) (wvG_eval _ _ _ _))

/-- **The adjoint action of a diagonal element in coordinates.** -/
theorem cd_adH (h1 h2 : QStar) (X : DerParam) : cd ((cartan h1 h2).bracket X) = adHG 𝟘 𝟙 h1 h2 (cd X) := by
  rw [cd_bracket, cd_cartan, ← evG_adHG]
  exact evG_of_check (valG14q (cd X) (constG 𝟘) h1 h2) c_adH

/-- Each coordinate of `[cartan h₁ h₂, X]` is the corresponding coordinate of `X` multiplied by its
weight. -/
theorem coord_adH (k : B14) (h1 h2 : QStar) (X : DerParam) :
    coordG k (cd ((cartan h1 h2).bracket X)) = wev (wtZ (wcode k)) h1 h2 * coordG k (cd X) := by
  rw [cd_adH, coordG_adHG, wvG_eq]

/-! ## Weight spaces -/

/-- **The weight space** of `l`: `[H, X] = l(H) X` for every diagonal `H`. -/
def rootSpace (l : Wt) (X : DerParam) : Prop :=
  ∀ h1 h2 : QStar, (cartan h1 h2).bracket X = X.smul (wev l h1 h2)

theorem rootSpace_iff_coord (l : Wt) (X : DerParam) : rootSpace l X ↔
    ∀ (k : B14) (h1 h2 : QStar), wev (wtZ (wcode k)) h1 h2 * coordG k (cd X) = wev l h1 h2 * coordG k (cd X) := by
  constructor
  · intro h k h1 h2
    have e : coordG k (cd ((cartan h1 h2).bracket X)) = coordG k (cd (X.smul (wev l h1 h2))) :=
      congrArg (fun P => coordG k (cd P)) (h h1 h2)
    rw [coord_adH, cd_smul, coordG_smul] at e
    exact e
  · intro h h1 h2
    apply cd_inj
    apply G14.ext_coord
    intro k
    rw [coord_adH, cd_smul, coordG_smul]
    exact h k h1 h2

/-- A nonzero coordinate forces its weight. -/
theorem wt_eq_of_coord {l m : Wt} {x : QStar} (h : ∀ h1 h2 : QStar, wev l h1 h2 * x = wev m h1 h2 * x)
    (hx : x ≠ 𝟘) : l = m := by
  have ea := h 𝟙 𝟘
  have eb := h 𝟘 𝟙
  rw [wev_one_zero, wev_one_zero, mul_comm l.a, mul_comm m.a] at ea
  rw [wev_zero_one, wev_zero_one, mul_comm l.b, mul_comm m.b] at eb
  exact Wt.ext' (mul_left_cancel' hx ea) (mul_left_cancel' hx eb)

/-- A coordinate whose weight differs from `l` vanishes on the weight space of `l`. -/
theorem coord_zero_of_ne {l m : Wt} {x : QStar} (h : ∀ h1 h2 : QStar, wev l h1 h2 * x = wev m h1 h2 * x)
    (hne : l ≠ m) : x = 𝟘 := by
  cases decEqK x 𝟘 with
  | isTrue e => exact e
  | isFalse hx => exact absurd (wt_eq_of_coord h hx) hne

/-! ## Distinctness of the roots -/

theorem rcode_inj : ∀ r s : R12, rcode r = rcode s → r = s := by
  intro r s
  cases r <;> cases s <;> first | (intro _; rfl) | (intro h; exact absurd h (by decide))

theorem rcode_ne_zero : ∀ r : R12, rcode r ≠ (z0, z0) := by
  intro r
  cases r <;> decide

/-- **The twelve roots are pairwise distinct.** -/
theorem rootWt_injective {r s : R12} (h : rootWt r = rootWt s) : r = s := rcode_inj r s (wtZ_inj h)

/-- **No root is zero.** -/
theorem rootWt_ne_zero (r : R12) : rootWt r ≠ Wt.zero := fun h => rcode_ne_zero r (wtZ_inj h)

/-- A basis label of weight `rootWt r` is the label of `r`. -/
theorem wcode_eq_root {k : B14} {r : R12} (h : wcode k = rcode r) : k = B14.rt r := by
  cases k with
  | h1 => exact absurd h.symm (rcode_ne_zero r)
  | h2 => exact absurd h.symm (rcode_ne_zero r)
  | rt s => exact congrArg B14.rt (rcode_inj s r h)

/-- Boolean equality of basis labels. -/
def B14.isRoot (r : R12) : B14 → Bool
  | B14.h1 => false
  | B14.h2 => false
  | B14.rt s => decide (rcode s = rcode r)

theorem coordG_unit_root (r : R12) (k : B14) :
    coordG k (unitG (𝟘 : QStar) 𝟙 (B14.rt r)) = if B14.isRoot r k then 𝟙 else 𝟘 := by
  cases k with
  | h1 => cases r <;> rfl
  | h2 => cases r <;> rfl
  | rt s => cases s <;> cases r <;> rfl

/-! ## The root spaces -/

/-- Every root vector lies in its root space. -/
theorem rootSpace_rootVec (r : R12) : rootSpace (rootWt r) (rootVec r) := by
  rw [rootSpace_iff_coord]
  intro k h1 h2
  unfold rootVec
  rw [cd_basis, coordG_unit_root]
  cases hk : B14.isRoot r k with
  | true =>
    cases k with
    | h1 => exact absurd hk (by cases r <;> decide)
    | h2 => exact absurd hk (by cases r <;> decide)
    | rt s =>
      have e : rcode s = rcode r := of_decide_eq_true hk
      show wev (wtZ (rcode s)) h1 h2 * 𝟙 = wev (wtZ (rcode r)) h1 h2 * 𝟙
      rw [e]
  | false =>
    show wev (wtZ (wcode k)) h1 h2 * 𝟘 = wev (rootWt r) h1 h2 * 𝟘
    rw [mul_zero, mul_zero]

theorem rootVec_ne_zero (r : R12) : rootVec r ≠ DerParam.zero := by
  intro h
  have e : coordG (B14.rt r) (cd (basis (B14.rt r))) = coordG (B14.rt r) (cd DerParam.zero) :=
    congrArg (fun P => coordG (B14.rt r) (cd P)) h
  rw [cd_basis, coordG_unit_root, cd_zero] at e
  have e2 : B14.isRoot r (B14.rt r) = true := decide_eq_true rfl
  rw [e2] at e
  have e3 : coordG (B14.rt r) (constG (𝟘 : QStar)) = 𝟘 := by cases r <;> rfl
  rw [e3] at e
  exact zero_ne_one e.symm

/-- **Each root space is one-dimensional**: it is exactly the line spanned by the root vector. -/
theorem rootSpace_root_iff (r : R12) (X : DerParam) :
    rootSpace (rootWt r) X ↔ ∃ c : QStar, X = (rootVec r).smul c := by
  constructor
  · intro h
    rw [rootSpace_iff_coord] at h
    refine ⟨coordG (B14.rt r) (cd X), ?_⟩
    apply cd_inj
    apply G14.ext_coord
    intro k
    unfold rootVec
    rw [cd_smul, coordG_smul, cd_basis, coordG_unit_root]
    cases hk : B14.isRoot r k with
    | true =>
      cases k with
      | h1 => exact absurd hk (by cases r <;> decide)
      | h2 => exact absurd hk (by cases r <;> decide)
      | rt s =>
        have e : s = r := rcode_inj s r (of_decide_eq_true hk)
        cases e
        exact (mul_one _).symm
    | false =>
      show _ = _ * 𝟘
      rw [mul_zero]
      apply coord_zero_of_ne (h k)
      intro e
      have e2 := wcode_eq_root (wtZ_inj e)
      cases e2
      have e3 : B14.isRoot r (B14.rt r) = true := decide_eq_true rfl
      rw [e3] at hk
      exact Bool.noConfusion hk
  · intro ⟨c, hc⟩
    rw [hc, rootSpace_iff_coord]
    intro k h1 h2
    have e := (rootSpace_iff_coord _ _).mp (rootSpace_rootVec r) k h1 h2
    rw [cd_smul, coordG_smul, mul_left_comm, e, mul_left_comm]


/-! ## The displayed weight formulas -/

theorem h3_eq {h1 h2 h3 : QStar} (h : h1 + h2 + h3 = 𝟘) : h3 = -(h1 + h2) := by
  rw [add_comm] at h
  exact add_eq_zero_iff_eq_neg h

theorem wev_rootWt_poly (r : R12) {e : PE} (hc : polyCheck (wvG PE.zero PE.one (rcode r) sH1 sH2) e = true)
    (h1 h2 : QStar) : wev (rootWt r) h1 h2 = e.eval (valG14q (constG 𝟘) (constG 𝟘) h1 h2) := by
  rw [rootWt, ← wvG_eq]
  exact (wvG_eval (valG14q (constG 𝟘) (constG 𝟘) h1 h2) (rcode r) sH1 sH2).symm.trans (polyCheck_sound _ hc)

theorem c_wt_e12 : polyCheck (wvG PE.zero PE.one (rcode R12.e12) sH1 sH2) (sH1 + -sH2) = true := by
  decide +kernel
/-- `[H, E₁₂] = (h1 + -h2) E₁₂` for the diagonal `H = diag(h₁, h₂, h₃)`. -/
theorem bracket_cartan_e12 (h1 h2 : QStar) :
    (cartan h1 h2).bracket (rootVec R12.e12) = (rootVec R12.e12).smul (h1 + -h2) := by
  rw [rootSpace_rootVec R12.e12 h1 h2]
  exact congrArg (fun t => (rootVec R12.e12).smul t) (wev_rootWt_poly R12.e12 c_wt_e12 h1 h2)

theorem c_wt_e13 : polyCheck (wvG PE.zero PE.one (rcode R12.e13) sH1 sH2) (sH1 + -(-(sH1 + sH2))) = true := by
  decide +kernel
/-- `[H, E₁₃] = (h1 + -h3) E₁₃` for the diagonal `H = diag(h₁, h₂, h₃)`, `h₁ + h₂ + h₃ = 0`. -/
theorem bracket_cartan_e13 {h1 h2 h3 : QStar} (h : h1 + h2 + h3 = 𝟘) :
    (cartan h1 h2).bracket (rootVec R12.e13) = (rootVec R12.e13).smul (h1 + -h3) := by
  rw [rootSpace_rootVec R12.e13 h1 h2, h3_eq h]
  exact congrArg (fun t => (rootVec R12.e13).smul t) (wev_rootWt_poly R12.e13 c_wt_e13 h1 h2)

theorem c_wt_e21 : polyCheck (wvG PE.zero PE.one (rcode R12.e21) sH1 sH2) (sH2 + -sH1) = true := by
  decide +kernel
/-- `[H, E₂₁] = (h2 + -h1) E₂₁` for the diagonal `H = diag(h₁, h₂, h₃)`. -/
theorem bracket_cartan_e21 (h1 h2 : QStar) :
    (cartan h1 h2).bracket (rootVec R12.e21) = (rootVec R12.e21).smul (h2 + -h1) := by
  rw [rootSpace_rootVec R12.e21 h1 h2]
  exact congrArg (fun t => (rootVec R12.e21).smul t) (wev_rootWt_poly R12.e21 c_wt_e21 h1 h2)

theorem c_wt_e23 : polyCheck (wvG PE.zero PE.one (rcode R12.e23) sH1 sH2) (sH2 + -(-(sH1 + sH2))) = true := by
  decide +kernel
/-- `[H, E₂₃] = (h2 + -h3) E₂₃` for the diagonal `H = diag(h₁, h₂, h₃)`, `h₁ + h₂ + h₃ = 0`. -/
theorem bracket_cartan_e23 {h1 h2 h3 : QStar} (h : h1 + h2 + h3 = 𝟘) :
    (cartan h1 h2).bracket (rootVec R12.e23) = (rootVec R12.e23).smul (h2 + -h3) := by
  rw [rootSpace_rootVec R12.e23 h1 h2, h3_eq h]
  exact congrArg (fun t => (rootVec R12.e23).smul t) (wev_rootWt_poly R12.e23 c_wt_e23 h1 h2)

theorem c_wt_e31 : polyCheck (wvG PE.zero PE.one (rcode R12.e31) sH1 sH2) ((-(sH1 + sH2)) + -sH1) = true := by
  decide +kernel
/-- `[H, E₃₁] = (h3 + -h1) E₃₁` for the diagonal `H = diag(h₁, h₂, h₃)`, `h₁ + h₂ + h₃ = 0`. -/
theorem bracket_cartan_e31 {h1 h2 h3 : QStar} (h : h1 + h2 + h3 = 𝟘) :
    (cartan h1 h2).bracket (rootVec R12.e31) = (rootVec R12.e31).smul (h3 + -h1) := by
  rw [rootSpace_rootVec R12.e31 h1 h2, h3_eq h]
  exact congrArg (fun t => (rootVec R12.e31).smul t) (wev_rootWt_poly R12.e31 c_wt_e31 h1 h2)

theorem c_wt_e32 : polyCheck (wvG PE.zero PE.one (rcode R12.e32) sH1 sH2) ((-(sH1 + sH2)) + -sH2) = true := by
  decide +kernel
/-- `[H, E₃₂] = (h3 + -h2) E₃₂` for the diagonal `H = diag(h₁, h₂, h₃)`, `h₁ + h₂ + h₃ = 0`. -/
theorem bracket_cartan_e32 {h1 h2 h3 : QStar} (h : h1 + h2 + h3 = 𝟘) :
    (cartan h1 h2).bracket (rootVec R12.e32) = (rootVec R12.e32).smul (h3 + -h2) := by
  rw [rootSpace_rootVec R12.e32 h1 h2, h3_eq h]
  exact congrArg (fun t => (rootVec R12.e32).smul t) (wev_rootWt_poly R12.e32 c_wt_e32 h1 h2)

theorem c_wt_v1 : polyCheck (wvG PE.zero PE.one (rcode R12.v1) sH1 sH2) (sH1) = true := by
  decide +kernel
/-- `[H, V₁] = (h1) V₁` for the diagonal `H = diag(h₁, h₂, h₃)`. -/
theorem bracket_cartan_v1 (h1 h2 : QStar) :
    (cartan h1 h2).bracket (rootVec R12.v1) = (rootVec R12.v1).smul (h1) := by
  rw [rootSpace_rootVec R12.v1 h1 h2]
  exact congrArg (fun t => (rootVec R12.v1).smul t) (wev_rootWt_poly R12.v1 c_wt_v1 h1 h2)

theorem c_wt_v2 : polyCheck (wvG PE.zero PE.one (rcode R12.v2) sH1 sH2) (sH2) = true := by
  decide +kernel
/-- `[H, V₂] = (h2) V₂` for the diagonal `H = diag(h₁, h₂, h₃)`. -/
theorem bracket_cartan_v2 (h1 h2 : QStar) :
    (cartan h1 h2).bracket (rootVec R12.v2) = (rootVec R12.v2).smul (h2) := by
  rw [rootSpace_rootVec R12.v2 h1 h2]
  exact congrArg (fun t => (rootVec R12.v2).smul t) (wev_rootWt_poly R12.v2 c_wt_v2 h1 h2)

theorem c_wt_v3 : polyCheck (wvG PE.zero PE.one (rcode R12.v3) sH1 sH2) ((-(sH1 + sH2))) = true := by
  decide +kernel
/-- `[H, V₃] = (h3) V₃` for the diagonal `H = diag(h₁, h₂, h₃)`, `h₁ + h₂ + h₃ = 0`. -/
theorem bracket_cartan_v3 {h1 h2 h3 : QStar} (h : h1 + h2 + h3 = 𝟘) :
    (cartan h1 h2).bracket (rootVec R12.v3) = (rootVec R12.v3).smul (h3) := by
  rw [rootSpace_rootVec R12.v3 h1 h2, h3_eq h]
  exact congrArg (fun t => (rootVec R12.v3).smul t) (wev_rootWt_poly R12.v3 c_wt_v3 h1 h2)

theorem c_wt_w1 : polyCheck (wvG PE.zero PE.one (rcode R12.w1) sH1 sH2) (-sH1) = true := by
  decide +kernel
/-- `[H, W₁] = (-h1) W₁` for the diagonal `H = diag(h₁, h₂, h₃)`. -/
theorem bracket_cartan_w1 (h1 h2 : QStar) :
    (cartan h1 h2).bracket (rootVec R12.w1) = (rootVec R12.w1).smul (-h1) := by
  rw [rootSpace_rootVec R12.w1 h1 h2]
  exact congrArg (fun t => (rootVec R12.w1).smul t) (wev_rootWt_poly R12.w1 c_wt_w1 h1 h2)

theorem c_wt_w2 : polyCheck (wvG PE.zero PE.one (rcode R12.w2) sH1 sH2) (-sH2) = true := by
  decide +kernel
/-- `[H, W₂] = (-h2) W₂` for the diagonal `H = diag(h₁, h₂, h₃)`. -/
theorem bracket_cartan_w2 (h1 h2 : QStar) :
    (cartan h1 h2).bracket (rootVec R12.w2) = (rootVec R12.w2).smul (-h2) := by
  rw [rootSpace_rootVec R12.w2 h1 h2]
  exact congrArg (fun t => (rootVec R12.w2).smul t) (wev_rootWt_poly R12.w2 c_wt_w2 h1 h2)

theorem c_wt_w3 : polyCheck (wvG PE.zero PE.one (rcode R12.w3) sH1 sH2) (-(-(sH1 + sH2))) = true := by
  decide +kernel
/-- `[H, W₃] = (-h3) W₃` for the diagonal `H = diag(h₁, h₂, h₃)`, `h₁ + h₂ + h₃ = 0`. -/
theorem bracket_cartan_w3 {h1 h2 h3 : QStar} (h : h1 + h2 + h3 = 𝟘) :
    (cartan h1 h2).bracket (rootVec R12.w3) = (rootVec R12.w3).smul (-h3) := by
  rw [rootSpace_rootVec R12.w3 h1 h2, h3_eq h]
  exact congrArg (fun t => (rootVec R12.w3).smul t) (wev_rootWt_poly R12.w3 c_wt_w3 h1 h2)

/-! ## The zero weight space: the diagonal subalgebra is self-centralizing -/

theorem smul_zero_left (X : DerParam) : X.smul 𝟘 = DerParam.zero := by
  apply cd_inj
  rw [cd_smul, cd_zero]
  exact G14.ext' (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)
    (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _) (zero_mul _)

/-- **The zero-weight space is exactly the diagonal subalgebra.** -/
theorem rootSpace_zero_iff (X : DerParam) : rootSpace Wt.zero X ↔ InCartan X := by
  constructor
  · intro h r
    rw [rootSpace_iff_coord] at h
    exact coord_zero_of_ne (h (B14.rt r)) (rootWt_ne_zero r)
  · intro h h1 h2
    rw [(inCartan_iff X).mp h, cartan_bracket_cartan, wev_zeroWt, smul_zero_left]

/-- **The diagonal subalgebra is self-centralizing**: an element commutes with every diagonal element
iff it is diagonal. -/
theorem centralizer_cartan (X : DerParam) :
    (∀ h1 h2 : QStar, (cartan h1 h2).bracket X = DerParam.zero) ↔ InCartan X := by
  rw [← rootSpace_zero_iff]
  constructor
  · intro h h1 h2
    rw [h h1 h2, wev_zeroWt, smul_zero_left]
  · intro h h1 h2
    rw [h h1 h2, wev_zeroWt, smul_zero_left]

theorem coordG_constG {α : Type} (z : α) (k : B14) : coordG k (constG z) = z := by
  cases k with
  | h1 => rfl
  | h2 => rfl
  | rt r => cases r <;> rfl

/-! ## No further weights -/

/-- **No additional roots**: a weight different from `0` and from the twelve roots has the zero
weight space. -/
theorem rootSpace_other {l : Wt} (h0 : l ≠ Wt.zero) (hr : ∀ r : R12, l ≠ rootWt r) {X : DerParam}
    (hX : rootSpace l X) : X = DerParam.zero := by
  rw [rootSpace_iff_coord] at hX
  apply cd_inj
  rw [cd_zero]
  apply G14.ext_coord
  intro k
  rw [coordG_constG]
  apply coord_zero_of_ne (hX k)
  intro e2
  cases k with
  | h1 => exact h0 e2.symm
  | h2 => exact h0 e2.symm
  | rt r => exact hr r e2.symm

theorem exists_coord_ne {x : G14 QStar} (h : x ≠ constG 𝟘) : ∃ k : B14, coordG k x ≠ 𝟘 := by
  cases decEqK x.m11 𝟘 with
  | isFalse h0 => exact ⟨B14.h1, h0⟩
  | isTrue h0 =>
    cases decEqK x.m12 𝟘 with
    | isFalse h1 => exact ⟨(B14.rt R12.e12), h1⟩
    | isTrue h1 =>
      cases decEqK x.m13 𝟘 with
      | isFalse h2 => exact ⟨(B14.rt R12.e13), h2⟩
      | isTrue h2 =>
        cases decEqK x.m21 𝟘 with
        | isFalse h3 => exact ⟨(B14.rt R12.e21), h3⟩
        | isTrue h3 =>
          cases decEqK x.m22 𝟘 with
          | isFalse h4 => exact ⟨B14.h2, h4⟩
          | isTrue h4 =>
            cases decEqK x.m23 𝟘 with
            | isFalse h5 => exact ⟨(B14.rt R12.e23), h5⟩
            | isTrue h5 =>
              cases decEqK x.m31 𝟘 with
              | isFalse h6 => exact ⟨(B14.rt R12.e31), h6⟩
              | isTrue h6 =>
                cases decEqK x.m32 𝟘 with
                | isFalse h7 => exact ⟨(B14.rt R12.e32), h7⟩
                | isTrue h7 =>
                  cases decEqK x.n1 𝟘 with
                  | isFalse h8 => exact ⟨(B14.rt R12.v1), h8⟩
                  | isTrue h8 =>
                    cases decEqK x.n2 𝟘 with
                    | isFalse h9 => exact ⟨(B14.rt R12.v2), h9⟩
                    | isTrue h9 =>
                      cases decEqK x.n3 𝟘 with
                      | isFalse h10 => exact ⟨(B14.rt R12.v3), h10⟩
                      | isTrue h10 =>
                        cases decEqK x.b1 𝟘 with
                        | isFalse h11 => exact ⟨(B14.rt R12.w1), h11⟩
                        | isTrue h11 =>
                          cases decEqK x.b2 𝟘 with
                          | isFalse h12 => exact ⟨(B14.rt R12.w2), h12⟩
                          | isTrue h12 =>
                            cases decEqK x.b3 𝟘 with
                            | isFalse h13 => exact ⟨(B14.rt R12.w3), h13⟩
                            | isTrue h13 =>
                              exact absurd (G14.ext' h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13) h


/-- **The weights with a nonzero weight space are exactly `0` and the twelve roots.** -/
theorem weights_exact (l : Wt) :
    (∃ X : DerParam, rootSpace l X ∧ X ≠ DerParam.zero) ↔ (l = Wt.zero ∨ ∃ r : R12, l = rootWt r) := by
  constructor
  · intro ⟨X, hX, hne⟩
    have hne' : cd X ≠ constG 𝟘 := fun e => hne (cd_inj (e.trans cd_zero.symm))
    obtain ⟨k, hk⟩ := exists_coord_ne hne'
    rw [rootSpace_iff_coord] at hX
    have e := wt_eq_of_coord (hX k) hk
    cases k with
    | h1 => exact Or.inl e.symm
    | h2 => exact Or.inl e.symm
    | rt r => exact Or.inr ⟨r, e.symm⟩
  · intro h
    cases h with
    | inl h =>
      have ez : DerParam.zero = cartan 𝟘 𝟘 := by
        apply cd_inj
        rw [cd_zero, cd_cartan]
        rfl
      refine ⟨cartan 𝟙 𝟘, ?_, fun e => zero_ne_one (cartan_inj (e.trans ez)).1.symm⟩
      rw [h, rootSpace_zero_iff]
      exact inCartan_cartan _ _
    | inr h =>
      obtain ⟨r, hr⟩ := h
      rw [hr]
      exact ⟨rootVec r, rootSpace_rootVec r, rootVec_ne_zero r⟩

/-! ## The root decomposition -/

/-- The root part `Σ_r c_r · rootVec r`. -/
def rootPart (c : R12 → QStar) : DerParam :=
  (((((((((((((rootVec R12.e12).smul (c R12.e12))).add
    ((rootVec R12.e13).smul (c R12.e13))).add
    ((rootVec R12.e21).smul (c R12.e21))).add
    ((rootVec R12.e23).smul (c R12.e23))).add
    ((rootVec R12.e31).smul (c R12.e31))).add
    ((rootVec R12.e32).smul (c R12.e32))).add
    ((rootVec R12.v1).smul (c R12.v1))).add
    ((rootVec R12.v2).smul (c R12.v2))).add
    ((rootVec R12.v3).smul (c R12.v3))).add
    ((rootVec R12.w1).smul (c R12.w1))).add
    ((rootVec R12.w2).smul (c R12.w2))).add
    ((rootVec R12.w3).smul (c R12.w3))

/-- Generic root part in coordinates. -/
def rootPartG {α : Type} [Add α] [Mul α] (z o : α) (c : R12 → α) : G14 α :=
  addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 ((smulG14 (c R12.e12) (unitG z o (B14.rt R12.e12))))
    (smulG14 (c R12.e13) (unitG z o (B14.rt R12.e13))))
    (smulG14 (c R12.e21) (unitG z o (B14.rt R12.e21))))
    (smulG14 (c R12.e23) (unitG z o (B14.rt R12.e23))))
    (smulG14 (c R12.e31) (unitG z o (B14.rt R12.e31))))
    (smulG14 (c R12.e32) (unitG z o (B14.rt R12.e32))))
    (smulG14 (c R12.v1) (unitG z o (B14.rt R12.v1))))
    (smulG14 (c R12.v2) (unitG z o (B14.rt R12.v2))))
    (smulG14 (c R12.v3) (unitG z o (B14.rt R12.v3))))
    (smulG14 (c R12.w1) (unitG z o (B14.rt R12.w1))))
    (smulG14 (c R12.w2) (unitG z o (B14.rt R12.w2))))
    (smulG14 (c R12.w3) (unitG z o (B14.rt R12.w3)))

/-- Coefficient function with diagonal part `(a, b)` and root part `c`. -/
def joinC {α : Type} (a b : α) (c : R12 → α) : B14 → α
  | B14.h1 => a
  | B14.h2 => b
  | B14.rt r => c r

def sC : R12 → PE
  | r => coordG (B14.rt r) sX

theorem c_rootPart : checkG (rootPartG PE.zero PE.one sC) (coefTuple (joinC PE.zero PE.zero sC)) = true := by
  decide +kernel

theorem cd_rootPart (c : R12 → QStar) : cd (rootPart c) = coefTuple (joinC 𝟘 𝟘 c) := by
  show addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 (addG14 ((smulG14 (c R12.e12) (cd (rootVec R12.e12))))
    (smulG14 (c R12.e13) (cd (rootVec R12.e13))))
    (smulG14 (c R12.e21) (cd (rootVec R12.e21))))
    (smulG14 (c R12.e23) (cd (rootVec R12.e23))))
    (smulG14 (c R12.e31) (cd (rootVec R12.e31))))
    (smulG14 (c R12.e32) (cd (rootVec R12.e32))))
    (smulG14 (c R12.v1) (cd (rootVec R12.v1))))
    (smulG14 (c R12.v2) (cd (rootVec R12.v2))))
    (smulG14 (c R12.v3) (cd (rootVec R12.v3))))
    (smulG14 (c R12.w1) (cd (rootVec R12.w1))))
    (smulG14 (c R12.w2) (cd (rootVec R12.w2))))
    (smulG14 (c R12.w3) (cd (rootVec R12.w3))) = _
  unfold rootVec
  rw [cd_basis, cd_basis, cd_basis, cd_basis, cd_basis, cd_basis, cd_basis, cd_basis, cd_basis, cd_basis,
    cd_basis, cd_basis]
  exact evG_of_check (valG14q (coefTuple (joinC 𝟘 𝟘 c)) (constG 𝟘) 𝟘 𝟘) c_rootPart

theorem coordG_add {α : Type} [Add α] (k : B14) (x y : G14 α) : coordG k (addG14 x y) = coordG k x + coordG k y := by
  cases k with
  | h1 => rfl
  | h2 => rfl
  | rt r => cases r <;> rfl

theorem coord_decomp (a b : QStar) (c : R12 → QStar) (k : B14) :
    coordG k (cd ((cartan a b).add (rootPart c))) = joinC a b c k := by
  rw [cd_add, coordG_add, cd_cartan, cd_rootPart, coordG_coefTuple]
  cases k with
  | h1 => exact add_zero a
  | h2 => exact add_zero b
  | rt r => cases r <;> exact zero_add _

/-- **Root decomposition**: every element is a diagonal element plus a combination of the twelve root
vectors, with the coefficients read off from its coordinates. -/
theorem root_decomposition (X : DerParam) :
    X = (cartan (coef X B14.h1) (coef X B14.h2)).add (rootPart (fun r => coef X (B14.rt r))) := by
  apply cd_inj
  apply G14.ext_coord
  intro k
  rw [coord_decomp]
  cases k with
  | h1 => rfl
  | h2 => rfl
  | rt r => rfl

/-- **The decomposition is direct**: the diagonal part and the twelve root coefficients are unique. -/
theorem root_decomposition_unique {a b a' b' : QStar} {c c' : R12 → QStar}
    (h : (cartan a b).add (rootPart c) = (cartan a' b').add (rootPart c')) :
    a = a' ∧ b = b' ∧ ∀ r, c r = c' r := by
  have e : ∀ k, joinC a b c k = joinC a' b' c' k := fun k => by
    rw [← coord_decomp, ← coord_decomp, h]
  exact ⟨e B14.h1, e B14.h2, fun r => e (B14.rt r)⟩

/-- The summands lie in the weight spaces: the diagonal part in the zero-weight space, each root term
in its root space. -/
theorem decomposition_summands (a b : QStar) (c : R12 → QStar) :
    rootSpace Wt.zero (cartan a b) ∧ ∀ r, rootSpace (rootWt r) ((rootVec r).smul (c r)) :=
  ⟨(rootSpace_zero_iff _).mpr (inCartan_cartan a b), fun r => (rootSpace_root_iff r _).mpr ⟨c r, rfl⟩⟩

/-! ## Brackets of weight vectors add weights -/

def sHc : G14 PE := cartanG PE.zero sH1 sH2

theorem c_jacobiH : checkG (brG PE.zero PE.one sHc (brG PE.zero PE.one sX sY))
    (addG14 (brG PE.zero PE.one (brG PE.zero PE.one sHc sX) sY) (brG PE.zero PE.one sX (brG PE.zero PE.one sHc sY)))
    = true := by
  decide +kernel

/-- `ad H` is a derivation of the bracket. -/
theorem cartan_bracket_leibniz (h1 h2 : QStar) (X Y : DerParam) :
    (cartan h1 h2).bracket (X.bracket Y) =
      (((cartan h1 h2).bracket X).bracket Y).add (X.bracket ((cartan h1 h2).bracket Y)) := by
  apply cd_inj
  rw [cd_bracket, cd_bracket, cd_add, cd_bracket, cd_bracket, cd_bracket, cd_bracket, cd_cartan]
  have e := evG_of_check (valG14q (cd X) (cd Y) h1 h2) c_jacobiH
  rw [evG_brG, evG_brG, evG_addG14, evG_brG, evG_brG, evG_brG, evG_brG, evG_sX, evG_sY] at e
  exact e

theorem smul_add_scalar (X : DerParam) (c d : QStar) : (X.smul c).add (X.smul d) = X.smul (c + d) := by
  apply cd_inj
  rw [cd_add, cd_smul, cd_smul, cd_smul]
  exact G14.ext' (right_distrib _ _ _).symm (right_distrib _ _ _).symm (right_distrib _ _ _).symm
    (right_distrib _ _ _).symm (right_distrib _ _ _).symm (right_distrib _ _ _).symm (right_distrib _ _ _).symm
    (right_distrib _ _ _).symm (right_distrib _ _ _).symm (right_distrib _ _ _).symm (right_distrib _ _ _).symm
    (right_distrib _ _ _).symm (right_distrib _ _ _).symm (right_distrib _ _ _).symm

theorem wev_add (l m : Wt) (h1 h2 : QStar) : wev (l.add m) h1 h2 = wev l h1 h2 + wev m h1 h2 := by
  unfold wev Wt.add
  rw [right_distrib, right_distrib, add_add_add_comm]

/-- **Root addition**: `[𝔤_l, 𝔤_m] ⊆ 𝔤_{l+m}` for all weights `l, m`. -/
theorem rootSpace_bracket {l m : Wt} {X Y : DerParam} (hX : rootSpace l X) (hY : rootSpace m Y) :
    rootSpace (l.add m) (X.bracket Y) := by
  intro h1 h2
  rw [cartan_bracket_leibniz, hX h1 h2, hY h1 h2, DerParam.bracket_smul_left, DerParam.bracket_smul_right,
    smul_add_scalar, wev_add]

end Zorn
end LocalStar
end
