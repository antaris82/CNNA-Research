module

public import LocalStar.CliffordCore

@[expose] public section

/-!
# Task 34, Phase E — the concrete Clifford model: transfer and algebra laws

See `LocalStar.CliffordCore` for the construction.  This module turns the kernel-checked
certificates into equations in `C4 K` for an arbitrary commutative ring `K` and arbitrary diagonal
parameters `d₁, …, d₄`.
-/

open CSR CRing

namespace LocalStar
namespace Cliff

open Zorn PolyId

section Transfer

variable {K : Type} [CRing K]

/-- A map between levels commuting with all operations (scalars evaluated by `ρ`). -/
structure IsHom {A B : Type} (ρ : TreeN → K) (L : Lv PE A) (L' : Lv K B) (f : A → B) : Prop where
  add : ∀ x y, f (L.add x y) = L'.add (f x) (f y)
  mul : ∀ x y, f (L.mul x y) = L'.mul (f x) (f y)
  neg : ∀ x, f (L.neg x) = L'.neg (f x)
  hat : ∀ x, f (L.hat x) = L'.hat (f x)
  zero : f L.zero = L'.zero
  one : f L.one = L'.one
  scal : ∀ s, f (L.scal s) = L'.scal (s.eval ρ)

/-- Componentwise map on pairs. -/
def pmap {A B : Type} (f : A → B) (x : P2 A) : P2 B := ⟨f x.fst, f x.snd⟩

theorem isHom_base (ρ : TreeN → K) : IsHom ρ (base PE.zero PE.one) (base 𝟘 𝟙) (PE.eval ρ) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, rfl, fun _ => rfl⟩

theorem isHom_next {A B : Type} {ρ : TreeN → K} {L : Lv PE A} {L' : Lv K B} {f : A → B}
    (h : IsHom ρ L L' f) (dl : PE) : IsHom ρ (next L dl) (next L' (dl.eval ρ)) (pmap f) where
  add x y := by
    show (⟨f (L.add x.fst y.fst), f (L.add x.snd y.snd)⟩ : P2 B) =
      ⟨L'.add (f x.fst) (f y.fst), L'.add (f x.snd) (f y.snd)⟩
    rw [h.add, h.add]
  mul x y := by
    show (⟨f (L.add (L.mul x.fst y.fst) (L.mul (L.scal dl) (L.mul x.snd (L.hat y.snd)))),
        f (L.add (L.mul x.fst y.snd) (L.mul x.snd (L.hat y.fst)))⟩ : P2 B) =
      ⟨L'.add (L'.mul (f x.fst) (f y.fst)) (L'.mul (L'.scal (dl.eval ρ)) (L'.mul (f x.snd) (L'.hat (f y.snd)))),
        L'.add (L'.mul (f x.fst) (f y.snd)) (L'.mul (f x.snd) (L'.hat (f y.fst)))⟩
    rw [h.add, h.add, h.mul (L.scal dl), h.scal, h.mul x.snd, h.hat, h.mul x.snd, h.hat, h.mul x.fst,
      h.mul x.fst]
  neg x := by
    show (⟨f (L.neg x.fst), f (L.neg x.snd)⟩ : P2 B) = ⟨L'.neg (f x.fst), L'.neg (f x.snd)⟩
    rw [h.neg, h.neg]
  hat x := by
    show (⟨f (L.hat x.fst), f (L.neg (L.hat x.snd))⟩ : P2 B) = ⟨L'.hat (f x.fst), L'.neg (L'.hat (f x.snd))⟩
    rw [h.hat, h.neg, h.hat]
  zero := by
    show (⟨f L.zero, f L.zero⟩ : P2 B) = ⟨L'.zero, L'.zero⟩
    rw [h.zero]
  one := by
    show (⟨f L.one, f L.zero⟩ : P2 B) = ⟨L'.one, L'.zero⟩
    rw [h.one, h.zero]
  scal s := by
    show (⟨f (L.scal s), f L.zero⟩ : P2 B) = ⟨L'.scal (s.eval ρ), L'.zero⟩
    rw [h.scal, h.zero]

/-- Coordinatewise evaluation. -/
def evC (ρ : TreeN → K) : C4 PE → C4 K := pmap (pmap (pmap (pmap (PE.eval ρ))))

theorem checkL_sound (ρ : TreeN → K) : (l m : List PE) → checkL l m = true →
    l.map (PE.eval ρ) = m.map (PE.eval ρ)
  | [], [], _ => rfl
  | a :: l, b :: m, h => by
    have e := Bool.and_eq_true_iff.mp h
    show PE.eval ρ a :: l.map (PE.eval ρ) = PE.eval ρ b :: m.map (PE.eval ρ)
    rw [polyCheck_sound ρ e.1, checkL_sound ρ l m e.2]
  | [], _ :: _, h => Bool.noConfusion h
  | _ :: _, [], h => Bool.noConfusion h

theorem coords_evC (ρ : TreeN → K) (x : C4 PE) : coords (evC ρ x) = (coords x).map (PE.eval ρ) := rfl

omit [CRing K] in
theorem coords_inj {x y : C4 K} (h : coords x = coords y) : x = y := by
  obtain ⟨⟨⟨⟨x0, x1⟩, ⟨x2, x3⟩⟩, ⟨⟨x4, x5⟩, ⟨x6, x7⟩⟩⟩, ⟨⟨⟨x8, x9⟩, ⟨x10, x11⟩⟩, ⟨⟨x12, x13⟩, ⟨x14, x15⟩⟩⟩⟩ := x
  obtain ⟨⟨⟨⟨y0, y1⟩, ⟨y2, y3⟩⟩, ⟨⟨y4, y5⟩, ⟨y6, y7⟩⟩⟩, ⟨⟨⟨y8, y9⟩, ⟨y10, y11⟩⟩, ⟨⟨y12, y13⟩, ⟨y14, y15⟩⟩⟩⟩ := y
  injection h with e0 h
  injection h with e1 h
  injection h with e2 h
  injection h with e3 h
  injection h with e4 h
  injection h with e5 h
  injection h with e6 h
  injection h with e7 h
  injection h with e8 h
  injection h with e9 h
  injection h with e10 h
  injection h with e11 h
  injection h with e12 h
  injection h with e13 h
  injection h with e14 h
  injection h with e15 h
  cases e0; cases e1; cases e2; cases e3; cases e4; cases e5; cases e6; cases e7
  cases e8; cases e9; cases e10; cases e11; cases e12; cases e13; cases e14; cases e15
  rfl

/-- **Transfer**: a successful sixteen-coordinate check gives an equation in `C4 K`. -/
theorem eqC_of_check (ρ : TreeN → K) {x y : C4 PE} (h : checkC x y = true) : evC ρ x = evC ρ y :=
  coords_inj ((coords_evC ρ x).trans ((checkL_sound ρ _ _ h).trans (coords_evC ρ y).symm))

/-- The concrete Clifford model over `K` for the diagonal form `(d₁, d₂, d₃, d₄)`. -/
def clK (d1 d2 d3 d4 : K) : Lv K (C4 K) := cl4 𝟘 𝟙 d1 d2 d3 d4

/-- The valuation of `sX, sY, sZ, sD1..sD4`. -/
def valC3 (x y z : C4 K) (d1 d2 d3 d4 : K) : TreeN → K :=
  lookup (coords x ++ (coords y ++ (coords z ++ [d1, d2, d3, d4])))

theorem evC_sX (x y z : C4 K) (d1 d2 d3 d4 : K) : evC (valC3 x y z d1 d2 d3 d4) sX = x := rfl
theorem evC_sY (x y z : C4 K) (d1 d2 d3 d4 : K) : evC (valC3 x y z d1 d2 d3 d4) sY = y := rfl
theorem evC_sZ (x y z : C4 K) (d1 d2 d3 d4 : K) : evC (valC3 x y z d1 d2 d3 d4) sZ = z := rfl

/-- The symbolic operations with arbitrary symbolic diagonal parameters. -/
def LPd (a b c e : PE) : Lv PE (C4 PE) := cl4 PE.zero PE.one a b c e

theorem isHom_cl4 (ρ : TreeN → K) (a b c e : PE) :
    IsHom ρ (LPd a b c e) (clK (a.eval ρ) (b.eval ρ) (c.eval ρ) (e.eval ρ)) (evC ρ) :=
  isHom_next (isHom_next (isHom_next (isHom_next (isHom_base ρ) a) b) c) e

theorem evC_mulD (ρ : TreeN → K) (a b c e : PE) (x y : C4 PE) :
    evC ρ ((LPd a b c e).mul x y) = (clK (a.eval ρ) (b.eval ρ) (c.eval ρ) (e.eval ρ)).mul (evC ρ x) (evC ρ y) :=
  (isHom_cl4 ρ a b c e).mul x y

theorem evC_addD (ρ : TreeN → K) (a b c e : PE) (x y : C4 PE) :
    evC ρ ((LPd a b c e).add x y) = (clK (a.eval ρ) (b.eval ρ) (c.eval ρ) (e.eval ρ)).add (evC ρ x) (evC ρ y) :=
  (isHom_cl4 ρ a b c e).add x y

theorem evC_negD (ρ : TreeN → K) (a b c e : PE) (x : C4 PE) :
    evC ρ ((LPd a b c e).neg x) = (clK (a.eval ρ) (b.eval ρ) (c.eval ρ) (e.eval ρ)).neg (evC ρ x) :=
  (isHom_cl4 ρ a b c e).neg x

theorem evC_hatD (ρ : TreeN → K) (a b c e : PE) (x : C4 PE) :
    evC ρ ((LPd a b c e).hat x) = (clK (a.eval ρ) (b.eval ρ) (c.eval ρ) (e.eval ρ)).hat (evC ρ x) :=
  (isHom_cl4 ρ a b c e).hat x

theorem evC_scalD (ρ : TreeN → K) (a b c e s : PE) :
    evC ρ ((LPd a b c e).scal s) = (clK (a.eval ρ) (b.eval ρ) (c.eval ρ) (e.eval ρ)).scal (s.eval ρ) :=
  (isHom_cl4 ρ a b c e).scal s

theorem evC_oneD (ρ : TreeN → K) (a b c e : PE) :
    evC ρ (LPd a b c e).one = (clK (a.eval ρ) (b.eval ρ) (c.eval ρ) (e.eval ρ)).one :=
  (isHom_cl4 ρ a b c e).one

theorem evC_vecG (ρ : TreeN → K) (y1 y2 y3 y4 : PE) :
    evC ρ (vecG PE.zero y1 y2 y3 y4) = vecG 𝟘 (y1.eval ρ) (y2.eval ρ) (y3.eval ρ) (y4.eval ρ) := rfl

theorem evC_topG (ρ : TreeN → K) (c : PE) : evC ρ (topG PE.zero c) = topG 𝟘 (c.eval ρ) := rfl

theorem assocC (ρ : TreeN → K) : evC ρ lhsA = evC ρ rhsA := by
  apply C4_ext
  · exact polyCheck_sound ρ c_assoc0
  · exact polyCheck_sound ρ c_assoc1
  · exact polyCheck_sound ρ c_assoc2
  · exact polyCheck_sound ρ c_assoc3
  · exact polyCheck_sound ρ c_assoc4
  · exact polyCheck_sound ρ c_assoc5
  · exact polyCheck_sound ρ c_assoc6
  · exact polyCheck_sound ρ c_assoc7
  · exact polyCheck_sound ρ c_assoc8
  · exact polyCheck_sound ρ c_assoc9
  · exact polyCheck_sound ρ c_assoc10
  · exact polyCheck_sound ρ c_assoc11
  · exact polyCheck_sound ρ c_assoc12
  · exact polyCheck_sound ρ c_assoc13
  · exact polyCheck_sound ρ c_assoc14
  · exact polyCheck_sound ρ c_assoc15

theorem ev_d1 (x y z : C4 K) (d1 d2 d3 d4 : K) : sD1.eval (valC3 x y z d1 d2 d3 d4) = d1 := rfl
theorem ev_d2 (x y z : C4 K) (d1 d2 d3 d4 : K) : sD2.eval (valC3 x y z d1 d2 d3 d4) = d2 := rfl
theorem ev_d3 (x y z : C4 K) (d1 d2 d3 d4 : K) : sD3.eval (valC3 x y z d1 d2 d3 d4) = d3 := rfl
theorem ev_d4 (x y z : C4 K) (d1 d2 d3 d4 : K) : sD4.eval (valC3 x y z d1 d2 d3 d4) = d4 := rfl

/-- **E1. Associativity** of the concrete Clifford model (any `K`, any diagonal form). -/
theorem cmul_assoc (d1 d2 d3 d4 : K) (x y z : C4 K) :
    (clK d1 d2 d3 d4).mul ((clK d1 d2 d3 d4).mul x y) z = (clK d1 d2 d3 d4).mul x ((clK d1 d2 d3 d4).mul y z) := by
  have h := assocC (valC3 x y z d1 d2 d3 d4)
  have e : LP = LPd sD1 sD2 sD3 sD4 := rfl
  unfold lhsA rhsA at h
  rw [e, evC_mulD, evC_mulD, evC_mulD, evC_mulD, evC_sX, evC_sY, evC_sZ, ev_d1, ev_d2, ev_d3, ev_d4] at h
  exact h

/-! ## Further laws (sixteen-coordinate certificates) -/

/-- A symbolic scalar (index `k48 + 4`). -/
def sS : PE := PE.var (vs (vs (vs (vs k48))))

abbrev LPs : Lv PE (C4 PE) := LPd sD1 sD2 sD3 sD4

theorem c_one_mul : checkC (LPs.mul LPs.one sX) sX = true := by decide +kernel
theorem c_mul_one : checkC (LPs.mul sX LPs.one) sX = true := by decide +kernel
theorem c_mul_add : checkC (LPs.mul sX (LPs.add sY sZ)) (LPs.add (LPs.mul sX sY) (LPs.mul sX sZ)) = true := by
  decide +kernel
theorem c_add_mul : checkC (LPs.mul (LPs.add sX sY) sZ) (LPs.add (LPs.mul sX sZ) (LPs.mul sY sZ)) = true := by
  decide +kernel
theorem c_hat_mul : checkC (LPs.hat (LPs.mul sX sY)) (LPs.mul (LPs.hat sX) (LPs.hat sY)) = true := by
  decide +kernel
theorem c_scal_comm : checkC (LPs.mul (LPs.scal sS) sX) (LPs.mul sX (LPs.scal sS)) = true := by decide +kernel
theorem c_neg_mul : checkC (LPs.mul (LPs.neg sX) sY) (LPs.neg (LPs.mul sX sY)) = true := by decide +kernel
theorem c_mul_neg : checkC (LPs.mul sX (LPs.neg sY)) (LPs.neg (LPs.mul sX sY)) = true := by decide +kernel

/-- The valuation of `sX, sY, sZ, sD1..sD4, sS`. -/
def valS (x y z : C4 K) (d1 d2 d3 d4 s : K) : TreeN → K :=
  lookup (coords x ++ (coords y ++ (coords z ++ [d1, d2, d3, d4, s])))

theorem evS_x (x y z : C4 K) (d1 d2 d3 d4 s : K) : evC (valS x y z d1 d2 d3 d4 s) sX = x := rfl
theorem evS_y (x y z : C4 K) (d1 d2 d3 d4 s : K) : evC (valS x y z d1 d2 d3 d4 s) sY = y := rfl
theorem evS_z (x y z : C4 K) (d1 d2 d3 d4 s : K) : evC (valS x y z d1 d2 d3 d4 s) sZ = z := rfl
theorem evS_d1 (x y z : C4 K) (d1 d2 d3 d4 s : K) : sD1.eval (valS x y z d1 d2 d3 d4 s) = d1 := rfl
theorem evS_d2 (x y z : C4 K) (d1 d2 d3 d4 s : K) : sD2.eval (valS x y z d1 d2 d3 d4 s) = d2 := rfl
theorem evS_d3 (x y z : C4 K) (d1 d2 d3 d4 s : K) : sD3.eval (valS x y z d1 d2 d3 d4 s) = d3 := rfl
theorem evS_d4 (x y z : C4 K) (d1 d2 d3 d4 s : K) : sD4.eval (valS x y z d1 d2 d3 d4 s) = d4 := rfl
theorem evS_s (x y z : C4 K) (d1 d2 d3 d4 s : K) : sS.eval (valS x y z d1 d2 d3 d4 s) = s := rfl

section Laws
variable (d1 d2 d3 d4 : K)

theorem one_cmul (x : C4 K) : (clK d1 d2 d3 d4).mul (clK d1 d2 d3 d4).one x = x := by
  have h := eqC_of_check (valS x x x d1 d2 d3 d4 𝟘) c_one_mul
  rw [evC_mulD, evC_oneD, evS_x, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem cmul_one (x : C4 K) : (clK d1 d2 d3 d4).mul x (clK d1 d2 d3 d4).one = x := by
  have h := eqC_of_check (valS x x x d1 d2 d3 d4 𝟘) c_mul_one
  rw [evC_mulD, evC_oneD, evS_x, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem cmul_add (x y z : C4 K) :
    (clK d1 d2 d3 d4).mul x ((clK d1 d2 d3 d4).add y z) =
      (clK d1 d2 d3 d4).add ((clK d1 d2 d3 d4).mul x y) ((clK d1 d2 d3 d4).mul x z) := by
  have h := eqC_of_check (valS x y z d1 d2 d3 d4 𝟘) c_mul_add
  rw [evC_mulD, evC_addD, evC_addD, evC_mulD, evC_mulD, evS_x, evS_y, evS_z, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem add_cmul (x y z : C4 K) :
    (clK d1 d2 d3 d4).mul ((clK d1 d2 d3 d4).add x y) z =
      (clK d1 d2 d3 d4).add ((clK d1 d2 d3 d4).mul x z) ((clK d1 d2 d3 d4).mul y z) := by
  have h := eqC_of_check (valS x y z d1 d2 d3 d4 𝟘) c_add_mul
  rw [evC_mulD, evC_addD, evC_addD, evC_mulD, evC_mulD, evS_x, evS_y, evS_z, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

/-- The grade involution is an algebra automorphism. -/
theorem hat_cmul (x y : C4 K) :
    (clK d1 d2 d3 d4).hat ((clK d1 d2 d3 d4).mul x y) =
      (clK d1 d2 d3 d4).mul ((clK d1 d2 d3 d4).hat x) ((clK d1 d2 d3 d4).hat y) := by
  have h := eqC_of_check (valS x y y d1 d2 d3 d4 𝟘) c_hat_mul
  rw [evC_hatD, evC_mulD, evC_mulD, evC_hatD, evC_hatD, evS_x, evS_y, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

/-- Scalars are central. -/
theorem scal_cmul_comm (s : K) (x : C4 K) :
    (clK d1 d2 d3 d4).mul ((clK d1 d2 d3 d4).scal s) x = (clK d1 d2 d3 d4).mul x ((clK d1 d2 d3 d4).scal s) := by
  have h := eqC_of_check (valS x x x d1 d2 d3 d4 s) c_scal_comm
  rw [evC_mulD, evC_mulD, evC_scalD, evS_x, evS_s, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem neg_cmul (x y : C4 K) :
    (clK d1 d2 d3 d4).mul ((clK d1 d2 d3 d4).neg x) y = (clK d1 d2 d3 d4).neg ((clK d1 d2 d3 d4).mul x y) := by
  have h := eqC_of_check (valS x y y d1 d2 d3 d4 𝟘) c_neg_mul
  rw [evC_mulD, evC_negD, evC_negD, evC_mulD, evS_x, evS_y, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem cmul_neg (x y : C4 K) :
    (clK d1 d2 d3 d4).mul x ((clK d1 d2 d3 d4).neg y) = (clK d1 d2 d3 d4).neg ((clK d1 d2 d3 d4).mul x y) := by
  have h := eqC_of_check (valS x y y d1 d2 d3 d4 𝟘) c_mul_neg
  rw [evC_mulD, evC_negD, evC_negD, evC_mulD, evS_x, evS_y, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

end Laws

/-! ## The Clifford relation and the top element -/

/-- Symbolic vectors `y = (i0..i3)`, `y' = (i4..i7)`, parameters `i8..i11`, scalar `i12`. -/
abbrev vY : C4 PE := vecG PE.zero (vv i0) (vv i1) (vv i2) (vv i3)
abbrev vY' : C4 PE := vecG PE.zero (vv i4) (vv i5) (vv i6) (vv i7)
abbrev LPv : Lv PE (C4 PE) := LPd (vv i8) (vv i9) (vv i10) (vv i11)

def qd {α : Type} [Add α] [Mul α] (d1 d2 d3 d4 y1 y2 y3 y4 y1' y2' y3' y4' : α) : α :=
  d1 * y1 * y1' + d2 * y2 * y2' + d3 * y3 * y3' + d4 * y4 * y4'

theorem c_vec_sq : checkC (LPv.mul vY vY)
    (LPv.scal (qd (vv i8) (vv i9) (vv i10) (vv i11) (vv i0) (vv i1) (vv i2) (vv i3) (vv i0) (vv i1) (vv i2) (vv i3))) =
    true := by decide +kernel

theorem c_vec_polar : checkC (LPv.add (LPv.mul vY vY') (LPv.mul vY' vY))
    (LPv.scal ((PE.one + PE.one) *
      qd (vv i8) (vv i9) (vv i10) (vv i11) (vv i0) (vv i1) (vv i2) (vv i3) (vv i4) (vv i5) (vv i6) (vv i7))) =
    true := by decide +kernel

theorem c_top_mul : checkC (LPs.mul (topG PE.zero sS) sX) (LPs.mul (LPs.hat sX) (topG PE.zero sS)) = true := by
  decide +kernel

theorem c_top_sq : checkC (LPv.mul (topG PE.zero (vv i12)) (topG PE.zero (vv i12)))
    (LPv.scal (vv i12 * vv i12 * (vv i8 * vv i9 * vv i10 * vv i11))) = true := by decide +kernel

def gen1 {α : Type} (z o : α) : C4 α := vecG z o z z z
def gen2 {α : Type} (z o : α) : C4 α := vecG z z o z z
def gen3 {α : Type} (z o : α) : C4 α := vecG z z z o z
def gen4 {α : Type} (z o : α) : C4 α := vecG z z z z o

theorem c_top_eq : checkC (LPv.mul (LPv.mul (LPv.mul (gen1 PE.zero PE.one) (gen2 PE.zero PE.one)) (gen3 PE.zero PE.one))
    (gen4 PE.zero PE.one)) (topG PE.zero PE.one) = true := by decide +kernel

/-- The valuation `[y₁..y₄, y₁'..y₄', d₁..d₄, c]` (padded to the variables of `sX`). -/
def valV (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : TreeN → K :=
  lookup [y1, y2, y3, y4, y1', y2', y3', y4', d1, d2, d3, d4, c]

theorem evV_y1 (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i0).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = y1 := rfl
theorem evV_y2 (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i1).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = y2 := rfl
theorem evV_y3 (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i2).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = y3 := rfl
theorem evV_y4 (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i3).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = y4 := rfl
theorem evV_y1p (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i4).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = y1' := rfl
theorem evV_y2p (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i5).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = y2' := rfl
theorem evV_y3p (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i6).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = y3' := rfl
theorem evV_y4p (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i7).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = y4' := rfl
theorem evV_d1 (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i8).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = d1 := rfl
theorem evV_d2 (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i9).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = d2 := rfl
theorem evV_d3 (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i10).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = d3 := rfl
theorem evV_d4 (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i11).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = d4 := rfl
theorem evV_c (y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c : K) : (vv i12).eval (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 c) = c := rfl

theorem eval_qd (ρ : TreeN → K) (d1 d2 d3 d4 y1 y2 y3 y4 y1' y2' y3' y4' : PE) :
    (qd d1 d2 d3 d4 y1 y2 y3 y4 y1' y2' y3' y4').eval ρ =
      qd (d1.eval ρ) (d2.eval ρ) (d3.eval ρ) (d4.eval ρ) (y1.eval ρ) (y2.eval ρ) (y3.eval ρ) (y4.eval ρ)
        (y1'.eval ρ) (y2'.eval ρ) (y3'.eval ρ) (y4'.eval ρ) := rfl

theorem eval_two_mul (ρ : TreeN → K) (q : PE) : ((PE.one + PE.one) * q).eval ρ = (𝟙 + 𝟙) * q.eval ρ := rfl

theorem evC_top1 (ρ : TreeN → K) : evC ρ (topG PE.zero PE.one) = topG 𝟘 𝟙 := rfl
theorem evC_gen1 (ρ : TreeN → K) : evC ρ (gen1 PE.zero PE.one) = gen1 𝟘 𝟙 := rfl
theorem evC_gen2 (ρ : TreeN → K) : evC ρ (gen2 PE.zero PE.one) = gen2 𝟘 𝟙 := rfl
theorem evC_gen3 (ρ : TreeN → K) : evC ρ (gen3 PE.zero PE.one) = gen3 𝟘 𝟙 := rfl
theorem evC_gen4 (ρ : TreeN → K) : evC ρ (gen4 PE.zero PE.one) = gen4 𝟘 𝟙 := rfl

section Rel
variable (d1 d2 d3 d4 : K)

/-- **E1. Clifford relation** `v² = Q(v) · 1` for the diagonal form. -/
theorem vec_sq (y1 y2 y3 y4 : K) :
    (clK d1 d2 d3 d4).mul (vecG 𝟘 y1 y2 y3 y4) (vecG 𝟘 y1 y2 y3 y4) =
      (clK d1 d2 d3 d4).scal (qd d1 d2 d3 d4 y1 y2 y3 y4 y1 y2 y3 y4) := by
  have h := eqC_of_check (valV y1 y2 y3 y4 𝟘 𝟘 𝟘 𝟘 d1 d2 d3 d4 𝟘) c_vec_sq
  rw [evC_mulD, evC_scalD, evC_vecG, eval_qd, evV_y1, evV_y2, evV_y3, evV_y4, evV_d1, evV_d2, evV_d3, evV_d4] at h
  exact h

/-- **E1. Polarised Clifford relation** `u v + v u = 2 B(u, v) · 1`. -/
theorem vec_polar (y1 y2 y3 y4 y1' y2' y3' y4' : K) :
    (clK d1 d2 d3 d4).add ((clK d1 d2 d3 d4).mul (vecG 𝟘 y1 y2 y3 y4) (vecG 𝟘 y1' y2' y3' y4'))
        ((clK d1 d2 d3 d4).mul (vecG 𝟘 y1' y2' y3' y4') (vecG 𝟘 y1 y2 y3 y4)) =
      (clK d1 d2 d3 d4).scal ((𝟙 + 𝟙) * qd d1 d2 d3 d4 y1 y2 y3 y4 y1' y2' y3' y4') := by
  have h := eqC_of_check (valV y1 y2 y3 y4 y1' y2' y3' y4' d1 d2 d3 d4 𝟘) c_vec_polar
  rw [evC_addD, evC_mulD, evC_mulD, evC_scalD, evC_vecG, evC_vecG, eval_two_mul, eval_qd, evV_y1, evV_y2, evV_y3, evV_y4, evV_y1p, evV_y2p, evV_y3p, evV_y4p, evV_d1, evV_d2, evV_d3, evV_d4] at h
  exact h

/-- **E2.** The top element is the product of the generators. -/
theorem top_eq :
    (clK d1 d2 d3 d4).mul ((clK d1 d2 d3 d4).mul ((clK d1 d2 d3 d4).mul (gen1 𝟘 𝟙) (gen2 𝟘 𝟙)) (gen3 𝟘 𝟙))
      (gen4 𝟘 𝟙) = topG 𝟘 𝟙 := by
  have h := eqC_of_check (valV 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 d1 d2 d3 d4 𝟘) c_top_eq
  have e1 := evC_mulD (valV 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 d1 d2 d3 d4 𝟘) (vv i8) (vv i9) (vv i10) (vv i11)
    (gen1 PE.zero PE.one) (gen2 PE.zero PE.one)
  have e2 := evC_mulD (valV 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 d1 d2 d3 d4 𝟘) (vv i8) (vv i9) (vv i10) (vv i11)
    (LPv.mul (gen1 PE.zero PE.one) (gen2 PE.zero PE.one)) (gen3 PE.zero PE.one)
  have e3 := evC_mulD (valV 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 d1 d2 d3 d4 𝟘) (vv i8) (vv i9) (vv i10) (vv i11)
    (LPv.mul (LPv.mul (gen1 PE.zero PE.one) (gen2 PE.zero PE.one)) (gen3 PE.zero PE.one)) (gen4 PE.zero PE.one)
  rw [evV_d1, evV_d2, evV_d3, evV_d4, evC_gen1, evC_gen2] at e1
  rw [evV_d1, evV_d2, evV_d3, evV_d4, evC_gen3, e1] at e2
  rw [evV_d1, evV_d2, evV_d3, evV_d4, evC_gen4, e2] at e3
  exact e3.symm.trans (h.trans (evC_top1 _))

/-- **E2.** The (scaled) top element `c·g₁₂₃₄` satisfies `ω x = x̂ ω`: it commutes with even and
anticommutes with odd elements. -/
theorem top_cmul (c : K) (x : C4 K) :
    (clK d1 d2 d3 d4).mul (topG 𝟘 c) x = (clK d1 d2 d3 d4).mul ((clK d1 d2 d3 d4).hat x) (topG 𝟘 c) := by
  have h := eqC_of_check (valS x x x d1 d2 d3 d4 c) c_top_mul
  rw [evC_mulD, evC_mulD, evC_hatD, evC_topG, evS_x, evS_s, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

/-- **E2.** `(c g₁₂₃₄)² = c² d₁ d₂ d₃ d₄ · 1`. -/
theorem top_sq (c : K) :
    (clK d1 d2 d3 d4).mul (topG 𝟘 c) (topG 𝟘 c) = (clK d1 d2 d3 d4).scal (c * c * (d1 * d2 * d3 * d4)) := by
  have h := eqC_of_check (valV 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘 d1 d2 d3 d4 c) c_top_sq
  rw [evC_mulD, evC_scalD, evC_topG, evV_d1, evV_d2, evV_d3, evV_d4, evV_c] at h
  exact h

end Rel

end Transfer

end Cliff
end LocalStar
end
