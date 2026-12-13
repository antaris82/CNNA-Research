module

public import LocalStar.InformationFibers
public import DimensionFoundation.ProjectionLaws

@[expose] public section

/-!
# Task 15 — Part VIII. The longitudinal/transverse split as an information map

On the Foundation child-coordinate module `ChildModule.F K b = Child b → K` over any field
interface `K` (for the project: `QStar`), with the existing projections `projL`, `projS`
(`projL x = (coordSum x / b) · u`, which uses the scalar inverse of `natCast b`; `b ≥ 1`):

* the pair `(projL, projS)` is a **lossless** encoding: it is injective with explicit left
  inverse `(l, s) ↦ l + s` (`split_leftInv`, `split_injective`);
* each projection alone **loses** the other component: `projS` identifies the constant vector
  `u` with `0` (`projS_collision`, `b ≥ 1`), and `projL` identifies the transverse vector
  `e₀ − e₁` with `0` (`projL_collision`, `b ≥ 2`); for `b = 1` the transverse part is zero, so
  `projL` is injective (`projL_injective_arity_one`).

The scalar field is an input of this level (the module operations and `inv (natCast b)`), not a
consequence of word concatenation.
-/

open CSR CRing TField FinSum

namespace LocalStar
namespace LinInfo

open Info ChildModule

variable {K : Type} [TField K] {b : TreeN}

/-- The split map `x ↦ (projL x, projS x)`. -/
def split (x : F K b) : F K b × F K b := (projL x, projS x)

theorem split_leftInv (x : F K b) : addV (split x).1 (split x).2 = x := (decomposition x).symm

theorem split_injective : Function.Injective (split (K := K) (b := b)) :=
  injective_of_leftInv (g := fun p => addV p.1 p.2) split_leftInv

theorem u_ne_zero (hb : TreeN.PathLT TreeN.zero b) : u K b ≠ zeroV := fun h =>
  TField.zero_ne_one (congrFun h (Child.first hb)).symm

/-- **The transverse projection forgets the longitudinal component.** -/
def projS_collision (hb : TreeN.PathLT TreeN.zero b) : Collision (projS (K := K) (b := b)) (fun x => x) :=
  Collision.ofDistinct (x := u K b) (x' := zeroV)
    ((projS_of_inL hb inL_u).trans (projS_of_inL hb zeroV_inL).symm) (u_ne_zero hb)

/-- The transverse test vector `e₀ − e₁`. -/
def dif01 (h1 : TreeN.PathLT TreeN.one b) : F K b :=
  addV (e (Child.first (TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) h1))) (negV (e (Child.second h1)))

theorem dif01_inS (h1 : TreeN.PathLT TreeN.one b) : InS (dif01 (K := K) h1) := by
  show coordSum (addV _ (negV _)) = 𝟘
  rw [coordSum_addV, coordSum_negV, coordSum_e, coordSum_e, add_neg_cancel]

theorem dif01_ne_zero (h1 : TreeN.PathLT TreeN.one b) : dif01 (K := K) h1 ≠ zeroV := by
  intro h
  have e0 := congrFun h (Child.first (TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) h1))
  have e1 : dif01 (K := K) h1 (Child.first (TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) h1)) = 𝟙 := by
    show delta _ 𝟙 _ + -delta _ 𝟙 _ = 𝟙
    rw [delta_self, delta_ne _ (Child.first_ne_second _ h1), neg_zero, add_zero]
  rw [e1] at e0
  exact TField.zero_ne_one e0.symm

/-- **The longitudinal projection forgets the transverse component** (`b ≥ 2`). -/
def projL_collision (h1 : TreeN.PathLT TreeN.one b) : Collision (projL (K := K) (b := b)) (fun x => x) :=
  Collision.ofDistinct (x := dif01 h1) (x' := zeroV)
    ((projL_of_inS (TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) h1) (dif01_inS h1)).trans
      (projL_of_inS (TreeN.lt_trans (TreeN.zero_lt_succ TreeN.zero) h1) inS_zero).symm)
    (dif01_ne_zero h1)

/-- For arity one every vector is longitudinal, so `projL` is injective. -/
theorem projL_injective_arity_one : Function.Injective (projL (K := K) (b := TreeN.one)) := by
  intro x y h
  have hb : TreeN.PathLT TreeN.zero TreeN.one := TreeN.zero_lt_succ TreeN.zero
  have hx : InL x := ⟨x (Child.first hb), funext fun i => by
    rw [Child.one_unique i]
    exact (mul_one _).symm⟩
  have hy : InL y := ⟨y (Child.first hb), funext fun i => by
    rw [Child.one_unique i]
    exact (mul_one _).symm⟩
  rw [← projL_of_inL hb hx, ← projL_of_inL hb hy, h]

end LinInfo
end LocalStar
end
