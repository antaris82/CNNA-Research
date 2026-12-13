module

public import LocalStar.GreenProjective

@[expose] public section

/-!
# Response-induced duality of the grounded finite-terminal limit (Task 10, Part X.D, Map H)

For a nonempty duplicate-free terminal enumeration `B` of the fixed tree (`1 < b`), the existing
grounded limit response `Klim B` (Task 04/05) induces the current functional of a terminal
potential,

  `λ_B(f)(x) = Σ_{y ∈ B} Klim_B(x, y) f(y)`   (`klimCur`, i.e. the existing `mv B (Klim B)`),

and the pairing `⟨g, λ_B f⟩ = Σ_{x∈B} g(x) λ_B(f)(x)` (`klimPair`).

* `klimPair_symm` — the pairing is symmetric (from `Klim_symm`).
* `klim_dual_injective` — **no gauge quotient is needed**: `λ_B f = 0` on `B` forces `f = 0`
  on `B` (from the existing grounded positivity `Klim_pos_def`).  Contrast with the ungrounded
  local responses `R_A`, `P_A`, whose kernels contain the constants on their retained carrier.
* `klim_dual_surjective` — every current functional `j` on `B` is `λ_B` of the explicit potential
  `G_B j` (`Ginv`): the inverse of the duality map is the existing Green kernel.
* `klim_dual_inverse_projective` — for `B ⊆ C` and currents supported on `B`, the inverse duality
  maps agree on `B` (from `Ginv_projective`).  Note the variance: potentials restrict from `C`
  to `B`, while current functionals supported on `B` push forward to `C` by zero extension.

The algebraic dual here is the finite one (functionals on the terminal list); nothing is asserted
about continuous duals of any completion.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)

namespace LocalStar

namespace Green

open FTree Ground Shunt

variable {b : TreeN}

/-- Current functional induced by a terminal potential through the grounded limit response. -/
def klimCur (B : Terminals b) (f : Word (Child b) → QStar) (x : Word (Child b)) : QStar :=
  mv B (Klim B) f x

/-- The response pairing on the terminal carrier. -/
def klimPair (B : Terminals b) (f g : Word (Child b) → QStar) : QStar :=
  sumL B.list (fun x => g x * klimCur B f x)

theorem klimCur_lin (B : Terminals b) (f g : Word (Child b) → QStar) (s t : QStar) (x : Word (Child b)) :
    klimCur B (fun y => s * f y + t * g y) x = s * klimCur B f x + t * klimCur B g x := by
  unfold klimCur mv
  rw [← sumL_mul_left, ← sumL_mul_left, ← sumL_add]
  refine sumL_congr fun y _ => ?_
  rw [left_distrib, mul_left_comm, mul_left_comm (Klim B x y) t]

theorem klimPair_symm (hb : PathLT TreeN.one b) (B : Terminals b) (f g : Word (Child b) → QStar) :
    klimPair B f g = klimPair B g f := by
  unfold klimPair klimCur mv
  rw [sumL_congr (fun x _ => (sumL_mul_left B.list (g x) _).symm), sumL_swap]
  refine sumL_congr fun y _ => ?_
  rw [← sumL_mul_left]
  refine sumL_congr fun x _ => ?_
  rw [Klim_symm hb B x y, mul_comm (Klim B y x) (f y), mul_left_comm, mul_comm (g x)]

/-- **Nondegeneracy of the grounded response duality** (trivial kernel, no gauge quotient). -/
theorem klim_dual_injective (hb : PathLT TreeN.one b) (B : Terminals b) {f : Word (Child b) → QStar}
    (h : ∀ x, InL x B.list → klimCur B f x = 𝟘) : ∀ x, InL x B.list → f x = 𝟘 := by
  intro x hx
  cases decEqK (f x) 𝟘 with
  | isTrue e => exact e
  | isFalse hne =>
    have hpos := Klim_pos_def hb B hx hne
    have h0 : QB B (Klim B) f = 𝟘 := by
      rw [QB_eq_mv]
      exact sumL_eq_zero fun z hz => by
        show f z * klimCur B f z = 𝟘
        rw [h z hz, mul_zero]
    rw [h0] at hpos
    exact absurd hpos (lt_irrefl _)

/-- **Surjectivity with explicit inverse**: the Green kernel inverts the duality map. -/
theorem klim_dual_surjective (hb : PathLT TreeN.one b) (B : Terminals b) (j : Word (Child b) → QStar)
    {x : Word (Child b)} (hx : InL x B.list) :
    klimCur B (fun y => sumL B.list (fun z => Ginv B y z * j z)) x = j x := by
  unfold klimCur mv
  rw [sumL_congr (fun y _ => (sumL_mul_left B.list (Klim B x y) _).symm), sumL_swap]
  rw [sumL_congr (g := fun z => pt x z * j z) (fun z hz => by
    rw [sumL_congr (g := fun y => (Klim B x y * Ginv B y z) * j z) (fun y _ => (mul_assoc _ _ _).symm),
      sumL_mul_right]
    show _ = pt x z * j z
    refine congr (congrArg HMul.hMul ?_) rfl
    exact (Ginv_right hb B x z hx hz).trans (pt_comm z x))]
  exact sumL_pt_mem B.nodup hx j

/-- Uniqueness of the potential representing a current functional. -/
theorem klim_dual_unique (hb : PathLT TreeN.one b) (B : Terminals b) {f g : Word (Child b) → QStar}
    (h : ∀ x, InL x B.list → klimCur B f x = klimCur B g x) : ∀ x, InL x B.list → f x = g x := by
  intro x hx
  have h0 := klim_dual_injective hb B (f := fun y => 𝟙 * f y + -𝟙 * g y) (fun y hy => by
    rw [klimCur_lin, h y hy, neg_mul, one_mul, add_neg_cancel]) x hx
  have h0' : 𝟙 * f x + -𝟙 * g x = 𝟘 := h0
  have e : 𝟙 * f x + -𝟙 * g x + g x = g x := by rw [h0', zero_add]
  rw [neg_mul, one_mul, one_mul, sub_add_cancel'] at e
  exact e

/-- **Projectivity of the inverse duality maps**: currents supported on `B ⊆ C` are represented by
potentials that agree on `B`. -/
theorem klim_dual_inverse_projective (hb : PathLT TreeN.one b) {B C : Terminals b}
    (hsub : ∀ z, InL z B.list → InL z C.list) (j : Word (Child b) → QStar)
    (hj : ∀ z, InL z C.list → ¬ InL z B.list → j z = 𝟘) {x : Word (Child b)} (hx : InL x B.list) :
    sumL C.list (fun z => Ginv C x z * j z) = sumL B.list (fun z => Ginv B x z * j z) := by
  rw [← sumL_sub_carrier B.nodup C.nodup hsub (f := fun z => Ginv C x z * j z)
    (fun z hz hn => by show Ginv C x z * j z = 𝟘; rw [hj z hz hn, mul_zero])]
  exact sumL_congr fun z hz => by rw [Ginv_projective hb hsub hx hz]

end Green

end LocalStar
end
