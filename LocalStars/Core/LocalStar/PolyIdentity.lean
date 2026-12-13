module

public import DimensionFoundation.FiniteSums

@[expose] public section

/-!
# Kernel-checked polynomial identities over an arbitrary commutative ring (Task 14)

The Zorn-algebra identities of Task 14 (norm composition, alternativity, …) are polynomial
identities of moderate size in the coordinates.  Since the source policy excludes every
automatic ring tactic, this module provides a small **certificate checker**:

* `PE` — symbolic ring expressions with variables indexed by the Foundation's unary naturals
  `TreeN` (no other numerical carrier);
* `PE.eval ρ` — evaluation in any `CRing` (in Task 14: the Foundation field `QStar`);
* `toPoly` — expansion into a list of signed monomials, `normPoly` — sorting the variables of
  every monomial and cancelling opposite monomials;
* `polyCheck e₁ e₂ : Bool` — `true` iff `e₁ − e₂` expands to the empty list.

**Soundness** (`polyCheck_sound`): `polyCheck e₁ e₂ = true → eval ρ e₁ = eval ρ e₂` for every
commutative ring and every valuation.  The proof only uses the `CRing` law fields.  The checker
is never trusted: a `true` is computed by the Lean kernel (`decide +kernel`) and turned into an
equation by the proved soundness lemma.  Nothing here is a number system — coefficients are
never formed; monomials are kept with multiplicity and cancelled in opposite pairs.  The
checker is incomplete by design only in the sense that it may answer `false`; it is never used
to derive a negative statement.
-/

open CSR CRing

namespace LocalStar
namespace PolyId

/-- Symbolic commutative-ring expressions. -/
inductive PE : Type where
  | var : TreeN → PE
  | zero : PE
  | one : PE
  | add : PE → PE → PE
  | mul : PE → PE → PE
  | neg : PE → PE

instance : Add PE := ⟨PE.add⟩
instance : Mul PE := ⟨PE.mul⟩
instance : Neg PE := ⟨PE.neg⟩

section Eval

variable {K : Type} [CRing K]

/-- Evaluation in a commutative ring. -/
def PE.eval (ρ : TreeN → K) : PE → K
  | PE.var i => ρ i
  | PE.zero => 𝟘
  | PE.one => 𝟙
  | PE.add a c => PE.eval ρ a + PE.eval ρ c
  | PE.mul a c => PE.eval ρ a * PE.eval ρ c
  | PE.neg a => -PE.eval ρ a

end Eval

/-! ## Signed monomials -/

/-- A signed monomial: `(s, [i₁, …, iₖ])` stands for `± ρ i₁ ⋯ ρ iₖ` (`s = true`: negative). -/
abbrev Mono : Type := Bool × List TreeN

/-- Boolean equality of unary naturals. -/
def teq : TreeN → TreeN → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | _ :: a, _ :: c => teq a c

/-- Boolean comparison of unary naturals (only used to sort; soundness does not depend on it). -/
def tle : TreeN → TreeN → Bool
  | [], _ => true
  | _ :: _, [] => false
  | _ :: a, _ :: c => tle a c

def leq : List TreeN → List TreeN → Bool
  | [], [] => true
  | [], _ :: _ => false
  | _ :: _, [] => false
  | i :: l, j :: m => teq i j && leq l m

theorem teq_sound : (a c : TreeN) → teq a c = true → a = c
  | [], [], _ => rfl
  | x :: a, y :: c, h => by
    rw [UnitChild.eq x y, teq_sound a c h]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

theorem leq_sound : (l m : List TreeN) → leq l m = true → l = m
  | [], [], _ => rfl
  | i :: l, j :: m, h => by
    have h1 : teq i j = true := (Bool.and_eq_true_iff.mp h).1
    have h2 : leq l m = true := (Bool.and_eq_true_iff.mp h).2
    rw [teq_sound i j h1, leq_sound l m h2]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

/-- Insertion of a variable into a monomial. -/
def ins (i : TreeN) : List TreeN → List TreeN
  | [] => [i]
  | j :: l => if tle i j then i :: j :: l else j :: ins i l

def sortV : List TreeN → List TreeN
  | [] => []
  | i :: l => ins i (sortV l)

def mulMono (m n : Mono) : Mono := (xor m.1 n.1, m.2 ++ n.2)

def mulPoly1 (m : Mono) : List Mono → List Mono
  | [] => []
  | n :: q => mulMono m n :: mulPoly1 m q

def mulPoly : List Mono → List Mono → List Mono
  | [], _ => []
  | m :: p, q => mulPoly1 m q ++ mulPoly p q

def negPoly : List Mono → List Mono
  | [] => []
  | m :: p => (!m.1, m.2) :: negPoly p

/-- Expansion into signed monomials. -/
def toPoly : PE → List Mono
  | PE.var i => [(false, [i])]
  | PE.zero => []
  | PE.one => [(false, [])]
  | PE.add a c => toPoly a ++ toPoly c
  | PE.mul a c => mulPoly (toPoly a) (toPoly c)
  | PE.neg a => negPoly (toPoly a)

def sortPoly : List Mono → List Mono
  | [] => []
  | m :: p => (m.1, sortV m.2) :: sortPoly p

/-- Remove the first monomial opposite to `m`, if any. -/
def removeOpp (m : Mono) : List Mono → Option (List Mono)
  | [] => none
  | n :: p =>
    match (xor m.1 n.1) && leq m.2 n.2 with
    | true => some p
    | false => match removeOpp m p with
      | some p' => some (n :: p')
      | none => none

/-- Pairwise cancellation, with explicit fuel (the input list itself). -/
def cancelF : List Mono → List Mono → List Mono
  | [], p => p
  | _ :: _, [] => []
  | _ :: fuel, m :: p =>
    match removeOpp m p with
    | some p' => cancelF fuel p'
    | none => m :: cancelF fuel p

def normPoly (p : List Mono) : List Mono := cancelF p (sortPoly p)

def isNil : List Mono → Bool
  | [] => true
  | _ :: _ => false

/-- The certificate test: `e₁ − e₂` cancels completely. -/
def polyCheck (e₁ e₂ : PE) : Bool := isNil (normPoly (toPoly e₁ ++ negPoly (toPoly e₂)))

/-! ## Soundness -/

section Sound

variable {K : Type} [CRing K] (ρ : TreeN → K)

def evalV : List TreeN → K
  | [] => 𝟙
  | i :: l => ρ i * evalV l

def evalM (m : Mono) : K := match m.1 with
  | true => -evalV ρ m.2
  | false => evalV ρ m.2

def evalP : List Mono → K
  | [] => 𝟘
  | m :: p => evalM ρ m + evalP p

theorem evalP_append : (p q : List Mono) → evalP ρ (p ++ q) = evalP ρ p + evalP ρ q
  | [], q => (zero_add _).symm
  | m :: p, q => by
    show evalM ρ m + evalP ρ (p ++ q) = evalM ρ m + evalP ρ p + evalP ρ q
    rw [evalP_append p q, add_assoc]

theorem evalV_append : (l m : List TreeN) → evalV ρ (l ++ m) = evalV ρ l * evalV ρ m
  | [], m => (one_mul _).symm
  | i :: l, m => by
    show ρ i * evalV ρ (l ++ m) = ρ i * evalV ρ l * evalV ρ m
    rw [evalV_append l m, mul_assoc]

theorem evalM_mulMono (m n : Mono) : evalM ρ (mulMono m n) = evalM ρ m * evalM ρ n := by
  obtain ⟨s, l⟩ := m
  obtain ⟨t, k⟩ := n
  show evalM ρ (xor s t, l ++ k) = evalM ρ (s, l) * evalM ρ (t, k)
  cases s <;> cases t
  · exact evalV_append ρ l k
  · show -evalV ρ (l ++ k) = evalV ρ l * -evalV ρ k
    rw [evalV_append, mul_neg]
  · show -evalV ρ (l ++ k) = -evalV ρ l * evalV ρ k
    rw [evalV_append, neg_mul]
  · show evalV ρ (l ++ k) = -evalV ρ l * -evalV ρ k
    rw [evalV_append, neg_mul_neg]

theorem evalP_mulPoly1 (m : Mono) : (q : List Mono) → evalP ρ (mulPoly1 m q) = evalM ρ m * evalP ρ q
  | [] => (mul_zero _).symm
  | n :: q => by
    show evalM ρ (mulMono m n) + evalP ρ (mulPoly1 m q) = evalM ρ m * (evalM ρ n + evalP ρ q)
    rw [evalM_mulMono, evalP_mulPoly1 m q, left_distrib]

theorem evalP_mulPoly : (p q : List Mono) → evalP ρ (mulPoly p q) = evalP ρ p * evalP ρ q
  | [], q => (zero_mul _).symm
  | m :: p, q => by
    show evalP ρ (mulPoly1 m q ++ mulPoly p q) = (evalM ρ m + evalP ρ p) * evalP ρ q
    rw [evalP_append, evalP_mulPoly1, evalP_mulPoly p q, right_distrib]

theorem evalM_neg (m : Mono) : evalM ρ (!m.1, m.2) = -evalM ρ m := by
  obtain ⟨s, l⟩ := m
  cases s
  · rfl
  · exact (neg_neg _).symm

theorem evalP_negPoly : (p : List Mono) → evalP ρ (negPoly p) = -evalP ρ p
  | [] => neg_zero.symm
  | m :: p => by
    show evalM ρ (!m.1, m.2) + evalP ρ (negPoly p) = -(evalM ρ m + evalP ρ p)
    rw [evalM_neg, evalP_negPoly p, neg_add]

theorem evalP_toPoly : (e : PE) → evalP ρ (toPoly e) = e.eval ρ
  | PE.var i => by
    show ρ i * 𝟙 + 𝟘 = ρ i
    rw [add_zero, mul_one]
  | PE.zero => rfl
  | PE.one => add_zero _
  | PE.add a c => by
    show evalP ρ (toPoly a ++ toPoly c) = a.eval ρ + c.eval ρ
    rw [evalP_append, evalP_toPoly a, evalP_toPoly c]
  | PE.mul a c => by
    show evalP ρ (mulPoly (toPoly a) (toPoly c)) = a.eval ρ * c.eval ρ
    rw [evalP_mulPoly, evalP_toPoly a, evalP_toPoly c]
  | PE.neg a => by
    show evalP ρ (negPoly (toPoly a)) = -a.eval ρ
    rw [evalP_negPoly, evalP_toPoly a]

theorem evalV_ins (i : TreeN) : (l : List TreeN) → evalV ρ (ins i l) = ρ i * evalV ρ l
  | [] => rfl
  | j :: l => by
    show evalV ρ (if tle i j then i :: j :: l else j :: ins i l) = ρ i * (ρ j * evalV ρ l)
    cases tle i j
    · show ρ j * evalV ρ (ins i l) = ρ i * (ρ j * evalV ρ l)
      rw [evalV_ins i l, mul_left_comm]
    · rfl

theorem evalV_sortV : (l : List TreeN) → evalV ρ (sortV l) = evalV ρ l
  | [] => rfl
  | i :: l => by
    show evalV ρ (ins i (sortV l)) = ρ i * evalV ρ l
    rw [evalV_ins, evalV_sortV l]

theorem evalP_sortPoly : (p : List Mono) → evalP ρ (sortPoly p) = evalP ρ p
  | [] => rfl
  | m :: p => by
    obtain ⟨s, l⟩ := m
    show evalM ρ (s, sortV l) + evalP ρ (sortPoly p) = evalM ρ (s, l) + evalP ρ p
    rw [evalP_sortPoly p]
    cases s
    · show evalV ρ (sortV l) + _ = evalV ρ l + _
      rw [evalV_sortV]
    · show -evalV ρ (sortV l) + _ = -evalV ρ l + _
      rw [evalV_sortV]

theorem evalM_opp {m n : Mono} (h : ((xor m.1 n.1) && leq m.2 n.2) = true) :
    evalM ρ m + evalM ρ n = 𝟘 := by
  obtain ⟨s, l⟩ := m
  obtain ⟨t, k⟩ := n
  have hx : xor s t = true := (Bool.and_eq_true_iff.mp h).1
  have hl : l = k := leq_sound l k (Bool.and_eq_true_iff.mp h).2
  rw [hl]
  cases s <;> cases t
  · exact Bool.noConfusion hx
  · exact add_neg_cancel _
  · exact neg_add_cancel _
  · exact Bool.noConfusion hx

theorem removeOpp_sound (m : Mono) : (p p' : List Mono) → removeOpp m p = some p' →
    evalM ρ m + evalP ρ p = evalP ρ p'
  | [], _, h => by cases h
  | n :: p, p', h => by
    unfold removeOpp at h
    revert h
    cases hc : ((xor m.1 n.1) && leq m.2 n.2)
    · intro h
      cases hr : removeOpp m p with
      | none => rw [hr] at h; cases h
      | some q =>
        rw [hr] at h
        have hq : n :: q = p' := Option.some.inj h
        rw [← hq]
        show evalM ρ m + (evalM ρ n + evalP ρ p) = evalM ρ n + evalP ρ q
        rw [add_left_comm, removeOpp_sound m p q hr]
    · intro h
      have hq : p = p' := Option.some.inj h
      rw [← hq]
      show evalM ρ m + (evalM ρ n + evalP ρ p) = evalP ρ p
      rw [← add_assoc, evalM_opp ρ hc, zero_add]

theorem cancelF_sound : (fuel p : List Mono) → evalP ρ (cancelF fuel p) = evalP ρ p
  | [], p => rfl
  | _ :: fuel, [] => rfl
  | _ :: fuel, m :: p => by
    unfold cancelF
    cases hr : removeOpp m p with
    | some q =>
      show evalP ρ (cancelF fuel q) = evalM ρ m + evalP ρ p
      rw [cancelF_sound fuel q, removeOpp_sound ρ m p q hr]
    | none =>
      show evalM ρ m + evalP ρ (cancelF fuel p) = evalM ρ m + evalP ρ p
      rw [cancelF_sound fuel p]

theorem evalP_normPoly (p : List Mono) : evalP ρ (normPoly p) = evalP ρ p := by
  unfold normPoly
  rw [cancelF_sound, evalP_sortPoly]

/-- **Soundness of the certificate checker.** -/
theorem polyCheck_sound {e₁ e₂ : PE} (h : polyCheck e₁ e₂ = true) : e₁.eval ρ = e₂.eval ρ := by
  have h0 : normPoly (toPoly e₁ ++ negPoly (toPoly e₂)) = [] := by
    unfold polyCheck at h
    revert h
    cases normPoly (toPoly e₁ ++ negPoly (toPoly e₂))
    · intro _; rfl
    · intro h; exact Bool.noConfusion h
  have h1 := evalP_normPoly ρ (toPoly e₁ ++ negPoly (toPoly e₂))
  rw [h0, evalP_append, evalP_negPoly, evalP_toPoly, evalP_toPoly] at h1
  exact (eq_of_add_neg_eq_zero h1.symm)

end Sound

/-! ## Variable lists and valuations -/

/-- Valuation from a list of values (default `𝟘`). -/
def lookup {K : Type} [CRing K] : List K → TreeN → K
  | [], _ => 𝟘
  | x :: _, [] => x
  | _ :: l, _ :: n => lookup l n

end PolyId
end LocalStar
end
