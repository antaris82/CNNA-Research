module

public import LocalStar.ZornDerivationLie

@[expose] public section

/-!
# Task 36, Phase A — the carrier of `QStar`-linear derivations of the oriented Zorn product

The existing predicate `IsDerivation D` (`LocalStar.ZornSkewAction`) states **only** the Leibniz law
for `zmul`; it requires neither additivity nor `QStar`-homogeneity.  It is left unchanged.  Here we
introduce the strictly more demanding predicate

`LinearDerivation D :⟺ D additive ∧ D QStar-homogeneous ∧ IsDerivation D`

(`LinearDerivation`, three explicit fields `map_add`, `map_smul`, `leibniz`).

**Results.**
* Every member `derivFam S ν β` of the Task 35 family with `TraceZero S` is a linear derivation
  (`derivFam_linearDerivation`; the family is additive and homogeneous in `z` for *every* `S`,
  `derivFam_map_add`, `derivFam_map_smul`).
* Pointwise operations on maps `Z4 → Z4` (`zeroDer`, `addDer`, `negDer`, `smulDer`) and the operator
  commutator `commD` (Task 35) preserve linear derivations (`linearDerivation_zero`, `_add`, `_neg`,
  `_smul`, `_commD`).  For `commD` the Leibniz law is derived from the Leibniz law and additivity of
  the two factors; no associativity of `zmul` is used anywhere (`zmul` is not associative).
* The operator commutator is antisymmetric and alternating for *all* maps (`commD_antisymm`,
  `commD_self`), bilinear on additive / homogeneous maps (`commD_add_left`, …), and satisfies the
  **Jacobi identity** for additive maps (`commD_jacobi`); the proof only expands the three nested
  commutators — the composite maps `D₁ ∘ D₂ ∘ D₃` are associative as *function composition*
  (definitionally).
* Function extensionality for maps is `funext`; all scalar operations are the existing `smulZ`.
-/

open CSR CRing TField TOField FinSum ChildModule

namespace LocalStar
namespace Zorn

open PolyId

/-! ## The predicate -/

/-- **`QStar`-linear derivations** of the oriented Zorn product: additive, `QStar`-homogeneous maps
satisfying the existing Leibniz law `IsDerivation`. -/
structure LinearDerivation (D : Z4 → Z4) : Prop where
  map_add : ∀ z w, D (addZ z w) = addZ (D z) (D w)
  map_smul : ∀ (c : QStar) (z : Z4), D (smulZ c z) = smulZ c (D z)
  leibniz : IsDerivation D

/-! ## Pointwise operations on maps `Z4 → Z4` -/

def zeroDer : Z4 → Z4 := fun _ => zeroZ
def addDer (D₁ D₂ : Z4 → Z4) : Z4 → Z4 := fun z => addZ (D₁ z) (D₂ z)
def negDer (D : Z4 → Z4) : Z4 → Z4 := fun z => negZ (D z)
def smulDer (c : QStar) (D : Z4 → Z4) : Z4 → Z4 := fun z => smulZ c (D z)

/-! ## Symbolic tuples for the certificates -/

/-- Shift of a variable index by eight. -/
def sh8 (k : TreeN) : TreeN := vs (vs (vs (vs (vs (vs (vs (vs k)))))))

def o1 : TreeN := sh8 []
def o2 : TreeN := sh8 o1
def o3 : TreeN := sh8 o2
def o4 : TreeN := sh8 o3
def o5 : TreeN := sh8 o4
def o6 : TreeN := sh8 o5
def o7 : TreeN := sh8 o6
def o8 : TreeN := sh8 o7
def o9 : TreeN := sh8 o8
def o10 : TreeN := sh8 o9

def t0 : Z8 PE := symZ []
def t1 : Z8 PE := symZ o1
def t2 : Z8 PE := symZ o2
def t3 : Z8 PE := symZ o3
def t4 : Z8 PE := symZ o4
def t5 : Z8 PE := symZ o5
def t6 : Z8 PE := symZ o6
def t7 : Z8 PE := symZ o7
def t8 : Z8 PE := symZ o8
def t9 : Z8 PE := symZ o9
/-- A scalar variable after ten tuples. -/
def tc : PE := PE.var o10

def zP : Z8 PE := ⟨PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩

/-- Concatenated coordinates of a list of tuples. -/
def flatZ {K : Type} : List (Z8 K) → List K
  | [] => []
  | z :: zs => toL z ++ flatZ zs

/-- Valuation: tuples `t0, t1, …` followed by the scalar `tc` (after ten tuples). -/
def valT {K : Type} [CRing K] (zs : List (Z8 K)) : TreeN → K := lookup (flatZ zs)

/-! ## Generic Z8 identities (kernel certificates) -/

theorem cA_zero_leib : checkZ zP (addG (zmulG zP t1) (zmulG t0 zP)) = true := by decide +kernel
theorem cA_zero_add : checkZ zP (addG zP zP) = true := by decide +kernel
theorem cA_zero_smul : checkZ zP (smulG tc zP) = true := by decide +kernel
theorem cA_smul_add : checkZ (smulG tc (addG t0 t1)) (addG (smulG tc t0) (smulG tc t1)) = true := by
  decide +kernel
theorem cA_neg_add : checkZ (negG (addG t0 t1)) (addG (negG t0) (negG t1)) = true := by decide +kernel
theorem cA_smul_comm : checkZ (smulG tc (negG t0)) (negG (smulG tc t0)) = true := by decide +kernel
theorem cA_neg_eq_smul : checkZ (negG t0) (smulG (-PE.one) t0) = true := by decide +kernel
theorem cA_neg_leib : checkZ (negG (addG (zmulG t0 t1) (zmulG t2 t3)))
    (addG (zmulG (negG t0) t1) (zmulG t2 (negG t3))) = true := by decide +kernel
theorem cA_smul_leib : checkZ (smulG tc (addG (zmulG t0 t1) (zmulG t2 t3)))
    (addG (zmulG (smulG tc t0) t1) (zmulG t2 (smulG tc t3))) = true := by decide +kernel
theorem cA_smul_smul : checkZ (smulG tc (smulG (PE.var o9) t0)) (smulG (PE.var o9) (smulG tc t0)) = true := by
  decide +kernel

/-- Leibniz for the commutator: tuples `z, w, D₁z, D₂z, D₁w, D₂w, D₁D₂z, D₂D₁z, D₁D₂w, D₂D₁w`. -/
theorem cA_comm_leib : checkZ
    (addG (addG (addG (zmulG t6 t1) (zmulG t3 t4)) (addG (zmulG t2 t5) (zmulG t0 t8)))
      (negG (addG (addG (zmulG t7 t1) (zmulG t2 t5)) (addG (zmulG t3 t4) (zmulG t0 t9)))))
    (addG (zmulG (addG t6 (negG t7)) t1) (zmulG t0 (addG t8 (negG t9)))) = true := by decide +kernel

/-- Jacobi: tuples `D₁D₂D₃z, D₂D₁D₃z, D₃D₁D₂z, D₃D₂D₁z, D₂D₃D₁z, D₃D₂D₁z, …` (six composites). -/
theorem cA_jacobi : checkZ
    (addG (addG (addG (addG t0 (negG t1)) (negG (addG t2 (negG t3))))
      (addG (addG t4 (negG t3)) (negG (addG t0 (negG t5)))))
      (addG (addG t2 (negG t5)) (negG (addG t4 (negG t1))))) zP = true := by decide +kernel

theorem cA_comm_anti : checkZ (addG t1 (negG t0)) (negG (addG t0 (negG t1))) = true := by decide +kernel
theorem cA_comm_self : checkZ (addG t0 (negG t0)) zP = true := by decide +kernel
theorem cA_comm_addL : checkZ (addG (addG t0 t1) (negG (addG t2 t3)))
    (addG (addG t0 (negG t2)) (addG t1 (negG t3))) = true := by decide +kernel
theorem cA_comm_smulL : checkZ (addG (smulG tc t0) (negG (smulG tc t1)))
    (smulG tc (addG t0 (negG t1))) = true := by decide +kernel

/-! ## Basic `Z4` algebra -/

theorem smulZ_addZ (c : QStar) (z w : Z4) : smulZ c (addZ z w) = addZ (smulZ c z) (smulZ c w) :=
  Z4_ext (eqZ_of_check (valT [toZ8 z, toZ8 w, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z,
    toZ8 z, ⟨c, c, c, c, c, c, c, c⟩]) cA_smul_add)

theorem negZ_addZ (z w : Z4) : negZ (addZ z w) = addZ (negZ z) (negZ w) :=
  Z4_ext (eqZ_of_check (valT [toZ8 z, toZ8 w]) cA_neg_add)

theorem negZ_eq_smul (z : Z4) : negZ z = smulZ (-𝟙) z :=
  Z4_ext (eqZ_of_check (valT [toZ8 z]) cA_neg_eq_smul)

theorem smulZ_negZ (c : QStar) (z : Z4) : smulZ c (negZ z) = negZ (smulZ c z) :=
  Z4_ext (eqZ_of_check (valT [toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z,
    toZ8 z, ⟨c, c, c, c, c, c, c, c⟩]) cA_smul_comm)

theorem smulZ_smulZ_comm (c d : QStar) (z : Z4) : smulZ c (smulZ d z) = smulZ d (smulZ c z) :=
  Z4_ext (eqZ_of_check (valT [toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z,
    ⟨d, d, d, d, d, d, d, d⟩, ⟨c, c, c, c, c, c, c, c⟩]) cA_smul_smul)

theorem addZ_zeroZ_self : addZ zeroZ zeroZ = zeroZ := by
  apply Z4_ext
  exact (eqZ_of_check (valT ([] : List (Z8 QStar))) cA_zero_add).symm

theorem smulZ_zeroZ (c : QStar) : smulZ c zeroZ = zeroZ := by
  apply Z4_ext
  exact (eqZ_of_check (valT [toZ8 zeroZ, toZ8 zeroZ, toZ8 zeroZ, toZ8 zeroZ, toZ8 zeroZ, toZ8 zeroZ,
    toZ8 zeroZ, toZ8 zeroZ, toZ8 zeroZ, toZ8 zeroZ, ⟨c, c, c, c, c, c, c, c⟩]) cA_zero_smul).symm

/-- Additive, homogeneous maps commute with negation. -/
theorem map_negZ {D : Z4 → Z4} (hs : ∀ (c : QStar) (z : Z4), D (smulZ c z) = smulZ c (D z)) (z : Z4) :
    D (negZ z) = negZ (D z) := by
  rw [negZ_eq_smul, hs, ← negZ_eq_smul]

/-! ## The Task 35 family consists of linear derivations -/

/-- Valuation `z, M, ν, β, w, c` (layout of `famG` certificates). -/
def valFZ {K : Type} [CRing K] (z : Z8 K) (M : M3 K) (n1 n2 n3 b1 b2 b3 : K) (w : Z8 K) (c : K) :
    TreeN → K :=
  lookup (toL z ++ (mToL M ++ ([n1, n2, n3, b1, b2, b3, 𝟘] ++ (toL w ++ [c]))))

def sWf : Z8 PE := symZ k24
def scf : PE := PE.var (sh8 k24)

theorem cA_famG_add : checkZ (famG PE.zero sMz1 pn1 pn2 pn3 pb1 pb2 pb3 (addG sZ sWf))
    (addG (famG PE.zero sMz1 pn1 pn2 pn3 pb1 pb2 pb3 sZ) (famG PE.zero sMz1 pn1 pn2 pn3 pb1 pb2 pb3 sWf)) = true := by
  decide +kernel

theorem cA_famG_smul : checkZ (famG PE.zero sMz1 pn1 pn2 pn3 pb1 pb2 pb3 (smulG scf sZ))
    (smulG scf (famG PE.zero sMz1 pn1 pn2 pn3 pb1 pb2 pb3 sZ)) = true := by
  decide +kernel

/-- `derivFam S ν β` is additive (for every linear `S`). -/
theorem derivFam_map_add (S : LinT) (ν : TT) (β : TD) (z w : Z4) :
    derivFam S ν β (addZ z w) = addZ (derivFam S ν β z) (derivFam S ν β w) := by
  apply Z4_ext
  rw [toZ8_derivFam, toZ8_add, toZ8_add, toZ8_derivFam, toZ8_derivFam]
  exact eqZ_of_check (valFZ (toZ8 z) (mat S) (cx ν t3a) (cx ν t3b) (cx ν t3c) (cl β t3a) (cl β t3b)
    (cl β t3c) (toZ8 w) 𝟘) cA_famG_add

/-- `derivFam S ν β` is `QStar`-homogeneous (for every linear `S`). -/
theorem derivFam_map_smul (S : LinT) (ν : TT) (β : TD) (c : QStar) (z : Z4) :
    derivFam S ν β (smulZ c z) = smulZ c (derivFam S ν β z) := by
  apply Z4_ext
  rw [toZ8_derivFam, toZ8_smul, toZ8_smul, toZ8_derivFam]
  exact eqZ_of_check (valFZ (toZ8 z) (mat S) (cx ν t3a) (cx ν t3b) (cx ν t3c) (cl β t3a) (cl β t3b)
    (cl β t3c) (toZ8 z) c) cA_famG_smul

/-- **Every `derivFam S ν β` with `TraceZero S` is a `QStar`-linear derivation.** -/
theorem derivFam_linearDerivation {S : LinT} (hS : TraceZero S) (ν : TT) (β : TD) :
    LinearDerivation (derivFam S ν β) :=
  ⟨derivFam_map_add S ν β, derivFam_map_smul S ν β, derivFam_derivation hS ν β⟩

/-! ## Closure under the pointwise operations -/

theorem linearDerivation_zero : LinearDerivation zeroDer where
  map_add := fun _ _ => addZ_zeroZ_self.symm
  map_smul := fun c _ => (smulZ_zeroZ c).symm
  leibniz := fun z w => Z4_ext (by
    show toZ8 zeroZ = toZ8 (addZ (zmul zeroZ w) (zmul z zeroZ))
    rw [toZ8_add, toZ8_zmul, toZ8_zmul]
    exact eqZ_of_check (valT [toZ8 z, toZ8 w]) cA_zero_leib)

theorem linearDerivation_add {D₁ D₂ : Z4 → Z4} (h₁ : LinearDerivation D₁) (h₂ : LinearDerivation D₂) :
    LinearDerivation (addDer D₁ D₂) where
  map_add := fun z w => by
    show addZ (D₁ (addZ z w)) (D₂ (addZ z w)) = addZ (addZ (D₁ z) (D₂ z)) (addZ (D₁ w) (D₂ w))
    rw [h₁.map_add, h₂.map_add, addZ_swap4]
  map_smul := fun c z => by
    show addZ (D₁ (smulZ c z)) (D₂ (smulZ c z)) = smulZ c (addZ (D₁ z) (D₂ z))
    rw [h₁.map_smul, h₂.map_smul, smulZ_addZ]
  leibniz := derivation_add h₁.leibniz h₂.leibniz

theorem linearDerivation_neg {D : Z4 → Z4} (h : LinearDerivation D) : LinearDerivation (negDer D) where
  map_add := fun z w => by
    show negZ (D (addZ z w)) = addZ (negZ (D z)) (negZ (D w))
    rw [h.map_add, negZ_addZ]
  map_smul := fun c z => by
    show negZ (D (smulZ c z)) = smulZ c (negZ (D z))
    rw [h.map_smul, smulZ_negZ]
  leibniz := fun z w => by
    show negZ (D (zmul z w)) = addZ (zmul (negZ (D z)) w) (zmul z (negZ (D w)))
    rw [h.leibniz]
    apply Z4_ext
    rw [toZ8_neg, toZ8_add, toZ8_add, toZ8_zmul, toZ8_zmul, toZ8_zmul, toZ8_zmul, toZ8_neg, toZ8_neg]
    exact eqZ_of_check (valT [toZ8 (D z), toZ8 w, toZ8 z, toZ8 (D w)]) cA_neg_leib

theorem linearDerivation_smul (c : QStar) {D : Z4 → Z4} (h : LinearDerivation D) :
    LinearDerivation (smulDer c D) where
  map_add := fun z w => by
    show smulZ c (D (addZ z w)) = addZ (smulZ c (D z)) (smulZ c (D w))
    rw [h.map_add, smulZ_addZ]
  map_smul := fun d z => by
    show smulZ c (D (smulZ d z)) = smulZ d (smulZ c (D z))
    rw [h.map_smul, smulZ_smulZ_comm]
  leibniz := fun z w => by
    show smulZ c (D (zmul z w)) = addZ (zmul (smulZ c (D z)) w) (zmul z (smulZ c (D w)))
    rw [h.leibniz]
    apply Z4_ext
    rw [toZ8_smul, toZ8_add, toZ8_add, toZ8_zmul, toZ8_zmul, toZ8_zmul, toZ8_zmul, toZ8_smul, toZ8_smul]
    exact eqZ_of_check (valT [toZ8 (D z), toZ8 w, toZ8 z, toZ8 (D w), toZ8 z, toZ8 z, toZ8 z, toZ8 z,
      toZ8 z, toZ8 z, ⟨c, c, c, c, c, c, c, c⟩]) cA_smul_leib

/-- **The operator commutator of two linear derivations is a linear derivation.**  (The Leibniz law
of `[D₁, D₂]` uses only Leibniz and additivity of `D₁`, `D₂`; `zmul` is never reassociated.) -/
theorem linearDerivation_commD {D₁ D₂ : Z4 → Z4} (h₁ : LinearDerivation D₁) (h₂ : LinearDerivation D₂) :
    LinearDerivation (commD D₁ D₂) where
  map_add := fun z w => by
    show addZ (D₁ (D₂ (addZ z w))) (negZ (D₂ (D₁ (addZ z w)))) =
      addZ (addZ (D₁ (D₂ z)) (negZ (D₂ (D₁ z)))) (addZ (D₁ (D₂ w)) (negZ (D₂ (D₁ w))))
    rw [h₂.map_add, h₁.map_add, h₁.map_add, h₂.map_add, negZ_addZ, addZ_swap4]
  map_smul := fun c z => by
    show addZ (D₁ (D₂ (smulZ c z))) (negZ (D₂ (D₁ (smulZ c z)))) =
      smulZ c (addZ (D₁ (D₂ z)) (negZ (D₂ (D₁ z))))
    rw [h₂.map_smul, h₁.map_smul, h₁.map_smul, h₂.map_smul, smulZ_addZ, smulZ_negZ]
  leibniz := fun z w => by
    show addZ (D₁ (D₂ (zmul z w))) (negZ (D₂ (D₁ (zmul z w)))) =
      addZ (zmul (addZ (D₁ (D₂ z)) (negZ (D₂ (D₁ z)))) w) (zmul z (addZ (D₁ (D₂ w)) (negZ (D₂ (D₁ w)))))
    rw [h₂.leibniz z w, h₁.leibniz z w, h₁.map_add, h₂.map_add, h₁.leibniz (D₂ z) w,
      h₁.leibniz z (D₂ w), h₂.leibniz (D₁ z) w, h₂.leibniz z (D₁ w)]
    apply Z4_ext
    repeat rw [toZ8_add]
    repeat rw [toZ8_neg]
    repeat rw [toZ8_add]
    repeat rw [toZ8_zmul]
    repeat rw [toZ8_add]
    repeat rw [toZ8_neg]
    exact eqZ_of_check (valT [toZ8 z, toZ8 w, toZ8 (D₁ z), toZ8 (D₂ z), toZ8 (D₁ w), toZ8 (D₂ w),
      toZ8 (D₁ (D₂ z)), toZ8 (D₂ (D₁ z)), toZ8 (D₁ (D₂ w)), toZ8 (D₂ (D₁ w))]) cA_comm_leib

/-! ## Lie-algebra laws of the operator commutator -/

/-- Antisymmetry (for arbitrary maps). -/
theorem commD_antisymm (D₁ D₂ : Z4 → Z4) : commD D₂ D₁ = negDer (commD D₁ D₂) := by
  funext z
  apply Z4_ext
  exact eqZ_of_check (valT [toZ8 (D₁ (D₂ z)), toZ8 (D₂ (D₁ z))]) cA_comm_anti

/-- Alternating (for arbitrary maps). -/
theorem commD_self (D : Z4 → Z4) : commD D D = zeroDer := by
  funext z
  apply Z4_ext
  exact eqZ_of_check (valT [toZ8 (D (D z))]) cA_comm_self

/-- Left additivity, for an additive right factor. -/
theorem commD_add_left (D₁ D₁' D₂ : Z4 → Z4) (h₂ : ∀ z w, D₂ (addZ z w) = addZ (D₂ z) (D₂ w)) :
    commD (addDer D₁ D₁') D₂ = addDer (commD D₁ D₂) (commD D₁' D₂) := by
  funext z
  show addZ (addZ (D₁ (D₂ z)) (D₁' (D₂ z))) (negZ (D₂ (addZ (D₁ z) (D₁' z)))) =
    addZ (addZ (D₁ (D₂ z)) (negZ (D₂ (D₁ z)))) (addZ (D₁' (D₂ z)) (negZ (D₂ (D₁' z))))
  rw [h₂]
  apply Z4_ext
  exact eqZ_of_check (valT [toZ8 (D₁ (D₂ z)), toZ8 (D₁' (D₂ z)), toZ8 (D₂ (D₁ z)), toZ8 (D₂ (D₁' z))])
    cA_comm_addL

/-- Right additivity, for an additive left factor. -/
theorem commD_add_right (D₁ D₂ D₂' : Z4 → Z4) (h₁ : ∀ z w, D₁ (addZ z w) = addZ (D₁ z) (D₁ w)) :
    commD D₁ (addDer D₂ D₂') = addDer (commD D₁ D₂) (commD D₁ D₂') := by
  funext z
  show addZ (D₁ (addZ (D₂ z) (D₂' z))) (negZ (addZ (D₂ (D₁ z)) (D₂' (D₁ z)))) =
    addZ (addZ (D₁ (D₂ z)) (negZ (D₂ (D₁ z)))) (addZ (D₁ (D₂' z)) (negZ (D₂' (D₁ z))))
  rw [h₁]
  apply Z4_ext
  exact eqZ_of_check (valT [toZ8 (D₁ (D₂ z)), toZ8 (D₁ (D₂' z)), toZ8 (D₂ (D₁ z)), toZ8 (D₂' (D₁ z))])
    cA_comm_addL

/-- Left homogeneity, for a homogeneous right factor. -/
theorem commD_smul_left (c : QStar) (D₁ D₂ : Z4 → Z4)
    (h₂ : ∀ (c : QStar) (z : Z4), D₂ (smulZ c z) = smulZ c (D₂ z)) :
    commD (smulDer c D₁) D₂ = smulDer c (commD D₁ D₂) := by
  funext z
  show addZ (smulZ c (D₁ (D₂ z))) (negZ (D₂ (smulZ c (D₁ z)))) = smulZ c (addZ (D₁ (D₂ z)) (negZ (D₂ (D₁ z))))
  rw [h₂]
  apply Z4_ext
  exact eqZ_of_check (valT [toZ8 (D₁ (D₂ z)), toZ8 (D₂ (D₁ z)), toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z,
    toZ8 z, toZ8 z, toZ8 z, ⟨c, c, c, c, c, c, c, c⟩]) cA_comm_smulL

/-- Right homogeneity, for a homogeneous left factor. -/
theorem commD_smul_right (c : QStar) (D₁ D₂ : Z4 → Z4)
    (h₁ : ∀ (c : QStar) (z : Z4), D₁ (smulZ c z) = smulZ c (D₁ z)) :
    commD D₁ (smulDer c D₂) = smulDer c (commD D₁ D₂) := by
  funext z
  show addZ (D₁ (smulZ c (D₂ z))) (negZ (smulZ c (D₂ (D₁ z)))) = smulZ c (addZ (D₁ (D₂ z)) (negZ (D₂ (D₁ z))))
  rw [h₁]
  apply Z4_ext
  exact eqZ_of_check (valT [toZ8 (D₁ (D₂ z)), toZ8 (D₂ (D₁ z)), toZ8 z, toZ8 z, toZ8 z, toZ8 z, toZ8 z,
    toZ8 z, toZ8 z, toZ8 z, ⟨c, c, c, c, c, c, c, c⟩]) cA_comm_smulL

/-- **Jacobi identity for the operator commutator** of additive maps:
`[[D₁, D₂], D₃] + [[D₂, D₃], D₁] + [[D₃, D₁], D₂] = 0`.  Only additivity and (via homogeneity)
compatibility with negation are used; the triple composites are associative as composition of
functions. -/
theorem commD_jacobi {D₁ D₂ D₃ : Z4 → Z4} (h₁ : LinearDerivation D₁) (h₂ : LinearDerivation D₂)
    (h₃ : LinearDerivation D₃) :
    addDer (addDer (commD (commD D₁ D₂) D₃) (commD (commD D₂ D₃) D₁)) (commD (commD D₃ D₁) D₂) = zeroDer := by
  funext z
  show addZ (addZ (addZ (addZ (D₁ (D₂ (D₃ z))) (negZ (D₂ (D₁ (D₃ z)))))
      (negZ (D₃ (addZ (D₁ (D₂ z)) (negZ (D₂ (D₁ z)))))))
    (addZ (addZ (D₂ (D₃ (D₁ z))) (negZ (D₃ (D₂ (D₁ z)))))
      (negZ (D₁ (addZ (D₂ (D₃ z)) (negZ (D₃ (D₂ z))))))))
    (addZ (addZ (D₃ (D₁ (D₂ z))) (negZ (D₁ (D₃ (D₂ z)))))
      (negZ (D₂ (addZ (D₃ (D₁ z)) (negZ (D₁ (D₃ z))))))) = zeroZ
  rw [h₃.map_add, h₁.map_add, h₂.map_add, map_negZ h₃.map_smul, map_negZ h₁.map_smul,
    map_negZ h₂.map_smul]
  apply Z4_ext
  repeat rw [toZ8_add]
  repeat rw [toZ8_neg]
  repeat rw [toZ8_add]
  repeat rw [toZ8_neg]
  exact eqZ_of_check (valT [toZ8 (D₁ (D₂ (D₃ z))), toZ8 (D₂ (D₁ (D₃ z))), toZ8 (D₃ (D₁ (D₂ z))),
    toZ8 (D₃ (D₂ (D₁ z))), toZ8 (D₂ (D₃ (D₁ z))), toZ8 (D₁ (D₃ (D₂ z)))]) cA_jacobi

end Zorn
end LocalStar
end
