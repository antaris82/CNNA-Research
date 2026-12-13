module

public import LocalStar.Operators

@[expose] public section

/-!
# Child permutations and the relabelling of the labelled star carrier (narrow interface)

Task 13 import repair: the child-permutation infrastructure previously defined in
`LocalStar.ComplexStructure` (`swapC`) and `LocalStar.PermutationClassification` (`CPerm`,
`lvMap`, ...), moved without any change of name, namespace, statement or proof, so that the
generic history modules can use relabellings without importing the spectral, complex-structure or
classification modules.

* `swapC` (transposition of two children) and `swapC_eq_left/right/self`, `swapC_left`,
  `swapC_invol`;
* `CPerm` (mutually inverse maps of the child alphabet), `CPerm.id`, `CPerm.inv`, `CPerm.comp`,
  `CPerm.swap`, `CPerm.fwd_injective`;
* `card_perm`, `lvMap`, `lvMap_inv`, `lvMap_inv'`, `delta_perm`, `respR_perm`, `sumV_perm`.
-/

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

variable {b : TreeN}

/-- The transposition of two children. -/
def swapC (i j : Child b) (l : Child b) : Child b :=
  match Child.decEq l i with
  | isTrue _ => j
  | isFalse _ =>
    match Child.decEq l j with
    | isTrue _ => i
    | isFalse _ => l

theorem swapC_eq_left {i j l : Child b} (h : l = i) : swapC i j l = j := by
  unfold swapC
  cases Child.decEq l i with
  | isTrue _ => rfl
  | isFalse n => exact absurd h n

theorem swapC_eq_right {i j l : Child b} (h1 : l ≠ i) (h2 : l = j) : swapC i j l = i := by
  unfold swapC
  cases Child.decEq l i with
  | isTrue e => exact absurd e h1
  | isFalse _ =>
    cases Child.decEq l j with
    | isTrue _ => rfl
    | isFalse n => exact absurd h2 n

theorem swapC_eq_self {i j l : Child b} (h1 : l ≠ i) (h2 : l ≠ j) : swapC i j l = l := by
  unfold swapC
  cases Child.decEq l i with
  | isTrue e => exact absurd e h1
  | isFalse _ =>
    cases Child.decEq l j with
    | isTrue e => exact absurd e h2
    | isFalse _ => rfl

theorem swapC_left (i j : Child b) : swapC i j i = j := swapC_eq_left rfl

theorem swapC_invol (i j l : Child b) : swapC i j (swapC i j l) = l := by
  cases Child.decEq l i with
  | isTrue e =>
    rw [swapC_eq_left e]
    cases Child.decEq j i with
    | isTrue e' => rw [swapC_eq_left e', e', e]
    | isFalse n => rw [swapC_eq_right n rfl, e]
  | isFalse n =>
    cases Child.decEq l j with
    | isTrue e => rw [swapC_eq_right n e, swapC_eq_left rfl, e]
    | isFalse n' => rw [swapC_eq_self n n', swapC_eq_self n n']

/-! ## Child permutations -/

/-- A permutation of the child alphabet (mutually inverse maps). -/
structure CPerm (b : TreeN) where
  fwd : Child b → Child b
  bwd : Child b → Child b
  bf : ∀ i, bwd (fwd i) = i
  fb : ∀ i, fwd (bwd i) = i

namespace CPerm

def id (b : TreeN) : CPerm b := ⟨fun i => i, fun i => i, fun _ => rfl, fun _ => rfl⟩

def inv (σ : CPerm b) : CPerm b := ⟨σ.bwd, σ.fwd, σ.fb, σ.bf⟩

def comp (σ τ : CPerm b) : CPerm b :=
  ⟨fun i => σ.fwd (τ.fwd i), fun i => τ.bwd (σ.bwd i),
    fun i => by show τ.bwd (σ.bwd (σ.fwd (τ.fwd i))) = i; rw [σ.bf, τ.bf],
    fun i => by show σ.fwd (τ.fwd (τ.bwd (σ.bwd i))) = i; rw [τ.fb, σ.fb]⟩

def swap (i j : Child b) : CPerm b := ⟨swapC i j, swapC i j, swapC_invol i j, swapC_invol i j⟩

theorem fwd_injective (σ : CPerm b) {i j : Child b} (h : σ.fwd i = σ.fwd j) : i = j := by
  rw [← σ.bf i, h, σ.bf]

end CPerm

theorem card_perm (σ : CPerm b) {A A' : Child b → Bool} (h : ∀ i, A' (σ.fwd i) = A i) :
    card (K := QStar) b A = card b A' := by
  rw [card_eq_sum, card_eq_sum, ← sumC_perm σ.fwd σ.bwd σ.fb σ.bf (fun i => ind (A' i))]
  exact sumC_congr fun i => by rw [h]

/-- The induced relabelling of the labelled carrier (center fixed). -/
def lvMap (σ : CPerm b) : LV b → LV b
  | LV.center => LV.center
  | LV.leaf i => LV.leaf (σ.fwd i)

theorem lvMap_inv (σ : CPerm b) (x : LV b) : lvMap (CPerm.inv σ) (lvMap σ x) = x := by
  cases x with
  | center => rfl
  | leaf i => show LV.leaf (σ.bwd (σ.fwd i)) = _; rw [σ.bf]

theorem lvMap_inv' (σ : CPerm b) (x : LV b) : lvMap σ (lvMap (CPerm.inv σ) x) = x := by
  cases x with
  | center => rfl
  | leaf i => show LV.leaf (σ.fwd (σ.bwd i)) = _; rw [σ.fb]

theorem delta_perm (σ : CPerm b) (i j : Child b) (a : QStar) :
    delta (σ.fwd j) a (σ.fwd i) = delta j a i := by
  cases Child.decEq i j with
  | isTrue e => rw [e, delta_self, delta_self]
  | isFalse n => rw [delta_ne _ n, delta_ne _ (fun e => n (σ.fwd_injective e))]

theorem respR_perm (σ : CPerm b) {A A' : Child b → Bool} (h : ∀ i, A' (σ.fwd i) = A i)
    (u w : LV b) : respR A' (lvMap σ u) (lvMap σ w) = respR A u w := by
  cases u with
  | center =>
    cases w with
    | center => exact (card_perm σ h).symm
    | leaf j => show -ind (A' (σ.fwd j)) = -ind (A j); rw [h]
  | leaf i =>
    cases w with
    | center => show -ind (A' (σ.fwd i)) = -ind (A i); rw [h]
    | leaf j =>
      show ind (A' (σ.fwd i)) * delta (σ.fwd j) 𝟙 (σ.fwd i) = ind (A i) * delta j 𝟙 i
      rw [h, delta_perm]

theorem sumV_perm (σ : CPerm b) (g : LV b → QStar) : sumV b (fun x => g (lvMap σ x)) = sumV b g := by
  show g LV.center + sumC b (fun i => g (LV.leaf (σ.fwd i))) = g LV.center + sumC b (fun i => g (LV.leaf i))
  rw [sumC_perm σ.fwd σ.bwd σ.fb σ.bf (fun i => g (LV.leaf i))]

end LocalStar
end
