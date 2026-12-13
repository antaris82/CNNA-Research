module

public import LocalStar.CliffordSpinCerts
public import LocalStar.ShellSymmetry
public import LocalStar.TransverseQuaternion

@[expose] public section

/-!
# Task 34, Phases E–F — the concrete Clifford model of the nonroot five-neighbour shell

**Carrier and form.**  The shell relative space is `Child four → QStar` (`a ↦ Σ a_d (e_d − e_parent)`,
the zero-sum model `shellZ` of `LocalStar.ShellSymmetry`) with the measured resistance-polarisation
form `gramQuad = I₄ + J₄` (`gramQuad_measured`).  In the rational orthogonal frame
`b₁ = e₁ − e₂, b₂ = e₃ − e₄, b₃ = e₁ + e₂ − e₃ − e₄, b₄ = e₁ + e₂ + e₃ + e₄` (rescaled by `1/2, 1/2,
1/4, 1/4`) the form is diagonal with squares `(1/2, 1/2, 1/4, 5/4)`; the concrete Clifford model is
`LS = clK (2t², 2t², t², 5t²)` with `t = 1/2` and `phi a = Σ yᵢ genᵢ`,
`y = (a₁ − a₂, a₃ − a₄, a₁ + a₂ − a₃ − a₄, Σ a)`.

**E1.** `phi a · phi a = gramQuad(a, a) · 1` (`phi_sq`) and `phi a phi b + phi b phi a =
2 gramQuad(a, b) · 1` (`phi_polar`), for the actual shell Gram form (no new resistance).  Associativity,
unit and distributivity are the generic laws of `LocalStar.CliffordModel`.  This is a **concrete
Clifford model**; no universal property is claimed.

**E2.** The pseudoscalar `ω = −8 g₁₂₃₄` (`omegaS`) is the top-grade part of the Clifford product of the
four shell basis vectors (`wedge_top`): `ω = v₁ ∧ v₂ ∧ v₃ ∧ v₄`.  `ω² = 5 · 1`
(`omega_sq`), where `5 = det(I₄ + J₄)` is the shell Gram determinant.  `ω x = x̂ ω` (`omega_cmul`):
`ω` is central in the even subalgebra (`omega_comm_even`) but anticommutes with vectors
(`omega_anticomm`) and is **not** central in the full algebra (`omega_not_central`).

**E3.** `(a + b ω)(c + d ω) = (a c + 5 b d) + (a d + b c) ω` (`zomega_mul`), commutative
(`zomega_comm`): a **quadratic algebra** over `QStar`.  Whether it is a field depends on `5` not being a
square in `QStar`, which is not proved in this module; it is proved in `LocalStar.FiveNonSquare`
(`five_not_square`), and the field structure in `LocalStar.QuadraticOmega`.  No square root of `5`
in `QStar` or `TreeR QStar` is constructed.

**F.** For the chosen order `(parent, q₁, q₂, q₃, q₄)` and the simple roots `e_{q1} − e_parent,
e_{q2} − e_{q1}, e_{q3} − e_{q2}, e_{q4} − e_{q3}` (each of square `2`), the normalised lift
`u = (1/4) φ(α₁) φ(α₂) φ(α₃) φ(α₄)` (`uS`, `uS_lift`) satisfies `u⁵ = −1` (`upow_five`), `u¹⁰ = 1`
(`upow_ten`) and has **exact order ten** (`upow_ne_one`); conjugation by `u` acts on the shell vectors
by the Coxeter transformation (`conj_phi`), which is the coordinate permutation by `cyc5⁻¹` of
Phase C (`shellZ_coxF`).  The opposite lift `−u` has the same conjugation action (`conj_neg`) but
`(−u)⁵ = +1` (`nupow_five`): the sign of a lift is extra data.  This is a lift of a rotation of the
**positive-definite** A4 shell form; it is **not** a Spin(1,3) element (the `(1,3)` scalar-square form
of Phase D is a different quadratic form).
-/

open CSR CRing TField TOField

namespace LocalStar
namespace Cliff

open Zorn PolyId Shell

/-- The concrete Clifford model of the shell form (`t = 1/2`). -/
abbrev LS : Lv QStar (C4 QStar) := clK (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2)

/-- The shell vector with shell coordinates `a` (coefficients of `e_d − e_parent`). -/
def phi (a : Child four → QStar) : C4 QStar := phiG 𝟘 (a q1) (a q2) (a q3) (a q4)

/-! ## E1: the Clifford relation for the measured shell form -/

def pa1 : PE := vv i1
def pa2 : PE := vv i2
def pa3 : PE := vv i3
def pa4 : PE := vv i4
def pb1 : PE := vv i5
def pb2 : PE := vv i6
def pb3 : PE := vv i7
def pb4 : PE := vv i8

theorem c_shell_qd : polyCheck
    (qd (dG1 PE.one tv) (dG1 PE.one tv) (dG3 tv) (dG4 PE.one tv) (pa1 + -pa2) (pa3 + -pa4)
      (pa1 + pa2 + -pa3 + -pa4) (pa1 + pa2 + pa3 + pa4) (pb1 + -pb2) (pb3 + -pb4) (pb1 + pb2 + -pb3 + -pb4)
      (pb1 + pb2 + pb3 + pb4))
    ((tv * (PE.one + PE.one)) * (tv * (PE.one + PE.one)) *
      ((PE.zero + pa1 * pb1 + pa2 * pb2 + pa3 * pb3 + pa4 * pb4) +
        (PE.zero + pa1 + pa2 + pa3 + pa4) * (PE.zero + pb1 + pb2 + pb3 + pb4))) = true := by decide +kernel

/-- The diagonal form evaluated on the frame coordinates is the measured shell Gram form. -/
theorem shell_qd (a b : Child four → QStar) :
    qd (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (a q1 + -a q2) (a q3 + -a q4)
      (a q1 + a q2 + -a q3 + -a q4) (a q1 + a q2 + a q3 + a q4) (b q1 + -b q2) (b q3 + -b q4)
      (b q1 + b q2 + -b q3 + -b q4) (b q1 + b q2 + b q3 + b q4) = gramQuad a b := by
  rw [gramQuad_eq]
  have e : qd (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (a q1 + -a q2) (a q3 + -a q4)
      (a q1 + a q2 + -a q3 + -a q4) (a q1 + a q2 + a q3 + a q4) (b q1 + -b q2) (b q3 + -b q4)
      (b q1 + b q2 + -b q3 + -b q4) (b q1 + b q2 + b q3 + b q4) =
      (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) *
        ((𝟘 + a q1 * b q1 + a q2 * b q2 + a q3 * b q3 + a q4 * b q4) +
          (𝟘 + a q1 + a q2 + a q3 + a q4) * (𝟘 + b q1 + b q2 + b q3 + b q4)) :=
    polyCheck_sound (lookup [Quat.h2, a q1, a q2, a q3, a q4, b q1, b q2, b q3, b q4]) c_shell_qd
  rw [Quat.h2_two, one_mul, one_mul] at e
  exact e

/-- **E1. Clifford relation for the shell**: `phi(a)² = gramQuad(a, a) · 1`. -/
theorem phi_sq (a : Child four → QStar) : LS.mul (phi a) (phi a) = LS.scal (gramQuad a a) := by
  have h := vec_sq (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (a q1 + -a q2) (a q3 + -a q4)
    (a q1 + a q2 + -a q3 + -a q4) (a q1 + a q2 + a q3 + a q4)
  rw [shell_qd] at h
  exact h

/-- **E1. Polarised relation**: `phi a phi b + phi b phi a = 2 gramQuad(a, b) · 1`. -/
theorem phi_polar (a b : Child four → QStar) :
    LS.add (LS.mul (phi a) (phi b)) (LS.mul (phi b) (phi a)) = LS.scal ((𝟙 + 𝟙) * gramQuad a b) := by
  have h := vec_polar (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (a q1 + -a q2) (a q3 + -a q4)
    (a q1 + a q2 + -a q3 + -a q4) (a q1 + a q2 + a q3 + a q4) (b q1 + -b q2) (b q3 + -b q4)
    (b q1 + b q2 + -b q3 + -b q4) (b q1 + b q2 + b q3 + b q4)
  rw [shell_qd] at h
  exact h

/-! ## E2: the pseudoscalar -/

/-- `8`. -/
def eight : QStar := (𝟙 + 𝟙) * ((𝟙 + 𝟙) * (𝟙 + 𝟙))

/-- The pseudoscalar `ω = −8 g₁₂₃₄`. -/
def omegaS : C4 QStar := topG 𝟘 (-eight)

def pw : PE := vv i1

theorem c_omega_scalar : polyCheck
    (-(pw * (pw * pw)) * -(pw * (pw * pw)) * (tv * tv * pw * (tv * tv * pw) * (tv * tv) * (tv * tv * fiveG PE.one)))
    (fiveG PE.one * ((tv * pw) * (tv * pw) * (tv * pw) * (tv * pw) * (tv * pw) * (tv * pw) * (tv * pw) * (tv * pw))) =
    true := by decide +kernel

/-- The scalar `(−8)² · d₁ d₂ d₃ d₄ = 5`. -/
theorem omega_scalar :
    -eight * -eight * (dG1 𝟙 Quat.h2 * dG1 𝟙 Quat.h2 * dG3 Quat.h2 * dG4 𝟙 Quat.h2) = fiveG 𝟙 := by
  have e : -eight * -eight * (dG1 𝟙 Quat.h2 * dG1 𝟙 Quat.h2 * dG3 Quat.h2 * dG4 𝟙 Quat.h2) =
      fiveG 𝟙 * ((Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) *
        (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙))) :=
    polyCheck_sound (lookup [Quat.h2, 𝟙 + 𝟙]) c_omega_scalar
  rw [Quat.h2_two, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul, one_mul, mul_one] at e
  exact e

/-- **E2.** `ω² = 5 · 1`. -/
theorem omega_sq : LS.mul omegaS omegaS = LS.scal (fiveG 𝟙) := by
  have h := top_sq (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (-eight)
  rw [omega_scalar] at h
  exact h

/-- **E2.** `ω x = x̂ ω`. -/
theorem omega_cmul (x : C4 QStar) : LS.mul omegaS x = LS.mul (LS.hat x) omegaS :=
  top_cmul (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (-eight) x

/-- **E2. Centrality in the even subalgebra.** -/
theorem omega_comm_even (x : C4 QStar) (hx : LS.hat x = x) : LS.mul omegaS x = LS.mul x omegaS := by
  rw [omega_cmul, hx]

theorem c_hat_vec : checkC (LPv.hat vY) (LPv.neg vY) = true := by decide +kernel

theorem hat_vecG {K : Type} [CRing K] (d1 d2 d3 d4 y1 y2 y3 y4 : K) :
    (clK d1 d2 d3 d4).hat (vecG 𝟘 y1 y2 y3 y4) = (clK d1 d2 d3 d4).neg (vecG 𝟘 y1 y2 y3 y4) := by
  have h := eqC_of_check (valV y1 y2 y3 y4 𝟘 𝟘 𝟘 𝟘 d1 d2 d3 d4 𝟘) c_hat_vec
  rw [evC_hatD, evC_negD, evC_vecG, evV_y1, evV_y2, evV_y3, evV_y4, evV_d1, evV_d2, evV_d3, evV_d4] at h
  exact h

/-- **E2.** `ω` anticommutes with every vector of the frame model. -/
theorem omega_anticommG (a1 a2 a3 a4 : QStar) :
    LS.mul omegaS (phiG 𝟘 a1 a2 a3 a4) = LS.neg (LS.mul (phiG 𝟘 a1 a2 a3 a4) omegaS) := by
  rw [omega_cmul]
  have e : LS.hat (phiG 𝟘 a1 a2 a3 a4) = LS.neg (phiG 𝟘 a1 a2 a3 a4) := hat_vecG _ _ _ _ _ _ _ _
  rw [e]
  exact neg_cmul _ _ _ _ _ _

/-- **E2.** `ω` anticommutes with every shell vector. -/
theorem omega_anticomm (a : Child four → QStar) :
    LS.mul omegaS (phi a) = LS.neg (LS.mul (phi a) omegaS) := omega_anticommG _ _ _ _

theorem c_not_central : polyCheck
    (LT.mul (phiP PE.one PE.zero PE.zero PE.zero)
      (topG PE.zero (-((PE.one + PE.one) * ((PE.one + PE.one) * (PE.one + PE.one)))))).snd.fst.snd.snd
    (-(PE.one + PE.one) * ((tv * (PE.one + PE.one)) * (tv * (PE.one + PE.one)))) = true := by decide +kernel

theorem ev_dG1 (l : List QStar) : (dG1 PE.one tv).eval (lookup (Quat.h2 :: l)) = dG1 𝟙 Quat.h2 := rfl
theorem ev_dG3 (l : List QStar) : (dG3 tv).eval (lookup (Quat.h2 :: l)) = dG3 Quat.h2 := rfl
theorem ev_dG4 (l : List QStar) : (dG4 PE.one tv).eval (lookup (Quat.h2 :: l)) = dG4 𝟙 Quat.h2 := rfl

/-- The unit shell vector `e_{q1} − e_parent`. -/
def eB1 : C4 QStar := phiG 𝟘 𝟙 𝟘 𝟘 𝟘
def eB2 : C4 QStar := phiG 𝟘 𝟘 𝟙 𝟘 𝟘
def eB3 : C4 QStar := phiG 𝟘 𝟘 𝟘 𝟙 𝟘
def eB4 : C4 QStar := phiG 𝟘 𝟘 𝟘 𝟘 𝟙

theorem ev_eB1 (l : List QStar) : evC (lookup l) (phiP PE.one PE.zero PE.zero PE.zero) = eB1 := rfl
theorem ev_eB2 (l : List QStar) : evC (lookup l) (phiP PE.zero PE.one PE.zero PE.zero) = eB2 := rfl
theorem ev_eB3 (l : List QStar) : evC (lookup l) (phiP PE.zero PE.zero PE.one PE.zero) = eB3 := rfl
theorem ev_eB4 (l : List QStar) : evC (lookup l) (phiP PE.zero PE.zero PE.zero PE.one) = eB4 := rfl
theorem ev_omega (l : List QStar) :
    evC (lookup l) (topG PE.zero (-((PE.one + PE.one) * ((PE.one + PE.one) * (PE.one + PE.one))))) = omegaS := rfl

/-- `LT`-products evaluate to `LS`-products. -/
theorem evT_mul (l : List QStar) (x y : C4 PE) :
    evC (lookup (Quat.h2 :: l)) (LT.mul x y) = LS.mul (evC (lookup (Quat.h2 :: l)) x) (evC (lookup (Quat.h2 :: l)) y) := by
  have e := evC_mulD (lookup (Quat.h2 :: l)) (dG1 PE.one tv) (dG1 PE.one tv) (dG3 tv) (dG4 PE.one tv) x y
  rw [ev_dG1, ev_dG3, ev_dG4] at e
  exact e

theorem two_mul_ne_zero' : -(𝟙 + 𝟙 : QStar) * ((Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙))) ≠ 𝟘 := by
  rw [Quat.h2_two, mul_one, mul_one]
  intro h
  exact two_ne_zero' (K := QStar) (by rw [← neg_neg (𝟙 + 𝟙 : QStar), h, neg_zero])

theorem neg_coord11 (Y : C4 QStar) : (LS.neg Y).snd.fst.snd.snd = -(Y.snd.fst.snd.snd) := rfl

theorem omega_not_central : LS.mul omegaS eB1 ≠ LS.mul eB1 omegaS := by
  intro h
  have h1 : LS.mul omegaS eB1 = LS.neg (LS.mul eB1 omegaS) := omega_anticommG 𝟙 𝟘 𝟘 𝟘
  have hc := congrArg (fun X : C4 QStar => X.snd.fst.snd.snd) (h.symm.trans h1)
  have hc' : (LS.mul eB1 omegaS).snd.fst.snd.snd = -((LS.mul eB1 omegaS).snd.fst.snd.snd) :=
    hc.trans (neg_coord11 _)
  have hv : (LS.mul eB1 omegaS).snd.fst.snd.snd = -(𝟙 + 𝟙) * ((Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙))) := by
    have e := evT_mul [] (phiP PE.one PE.zero PE.zero PE.zero)
      (topG PE.zero (-((PE.one + PE.one) * ((PE.one + PE.one) * (PE.one + PE.one)))))
    rw [ev_eB1, ev_omega] at e
    have p := polyCheck_sound (lookup [Quat.h2]) c_not_central
    exact (congrArg (fun X : C4 QStar => X.snd.fst.snd.snd) e).symm.trans p
  exact two_mul_ne_zero' (hv.symm.trans (Quat.eq_zero_of_eq_neg hc'))

/-- The coordinate the top element contributes to the product of the four shell basis vectors. -/
theorem c_wedge : polyCheck
    (LT.mul (LT.mul (LT.mul (phiP PE.one PE.zero PE.zero PE.zero) (phiP PE.zero PE.one PE.zero PE.zero))
      (phiP PE.zero PE.zero PE.one PE.zero)) (phiP PE.zero PE.zero PE.zero PE.one)).snd.snd.snd.snd
    (-((PE.one + PE.one) * ((PE.one + PE.one) * (PE.one + PE.one)))) = true := by decide +kernel

/-- **E2. `ω = v₁ ∧ v₂ ∧ v₃ ∧ v₄`**: the top-grade coordinate of the Clifford product of the four shell
basis vectors `e_{q_i} − e_parent` equals that of `ω` (namely `−8 = det` of the frame coordinates),
and `ω` has no other component (`omegaS` is `topG`). -/
theorem wedge_top :
    (LS.mul (LS.mul (LS.mul eB1 eB2) eB3) eB4).snd.snd.snd.snd = omegaS.snd.snd.snd.snd := by
  have e1 := evT_mul [] (phiP PE.one PE.zero PE.zero PE.zero) (phiP PE.zero PE.one PE.zero PE.zero)
  have e2 := evT_mul [] (LT.mul (phiP PE.one PE.zero PE.zero PE.zero) (phiP PE.zero PE.one PE.zero PE.zero))
    (phiP PE.zero PE.zero PE.one PE.zero)
  have e3 := evT_mul [] (LT.mul (LT.mul (phiP PE.one PE.zero PE.zero PE.zero) (phiP PE.zero PE.one PE.zero PE.zero))
    (phiP PE.zero PE.zero PE.one PE.zero)) (phiP PE.zero PE.zero PE.zero PE.one)
  rw [ev_eB1, ev_eB2] at e1
  rw [e1, ev_eB3] at e2
  rw [e2, ev_eB4] at e3
  have p := polyCheck_sound (lookup [Quat.h2]) c_wedge
  exact (congrArg (fun X : C4 QStar => X.snd.snd.snd.snd) e3).symm.trans p

/-! ## E3: the quadratic algebra generated by `1` and `ω` -/

theorem c_zomega : checkC
    (LPv.mul (LPv.add (LPv.scal (vv i0)) (LPv.mul (LPv.scal (vv i1)) (topG PE.zero (vv i12))))
      (LPv.add (LPv.scal (vv i2)) (LPv.mul (LPv.scal (vv i3)) (topG PE.zero (vv i12)))))
    (LPv.add (LPv.scal (vv i0 * vv i2 + vv i12 * vv i12 * (vv i8 * vv i9 * vv i10 * vv i11) * (vv i1 * vv i3)))
      (LPv.mul (LPv.scal (vv i0 * vv i3 + vv i1 * vv i2)) (topG PE.zero (vv i12)))) = true := by decide +kernel

/-- **E3.** `(a + b ω)(c + d ω) = (a c + 5 b d) + (a d + b c) ω`. -/
theorem evZ {K : Type} [CRing K] (ρ : TreeN → K) (p q : PE) :
    evC ρ (LPv.add (LPv.scal p) (LPv.mul (LPv.scal q) (topG PE.zero (vv i12)))) =
      (clK ((vv i8).eval ρ) ((vv i9).eval ρ) ((vv i10).eval ρ) ((vv i11).eval ρ)).add
        ((clK ((vv i8).eval ρ) ((vv i9).eval ρ) ((vv i10).eval ρ) ((vv i11).eval ρ)).scal (p.eval ρ))
        ((clK ((vv i8).eval ρ) ((vv i9).eval ρ) ((vv i10).eval ρ) ((vv i11).eval ρ)).mul
          ((clK ((vv i8).eval ρ) ((vv i9).eval ρ) ((vv i10).eval ρ) ((vv i11).eval ρ)).scal (q.eval ρ))
          (topG 𝟘 ((vv i12).eval ρ))) :=
  (evC_addD ρ (vv i8) (vv i9) (vv i10) (vv i11) (LPv.scal p) (LPv.mul (LPv.scal q) (topG PE.zero (vv i12)))).trans
    (congr (congrArg (clK ((vv i8).eval ρ) ((vv i9).eval ρ) ((vv i10).eval ρ) ((vv i11).eval ρ)).add
      (evC_scalD ρ (vv i8) (vv i9) (vv i10) (vv i11) p))
      ((evC_mulD ρ (vv i8) (vv i9) (vv i10) (vv i11) (LPv.scal q) (topG PE.zero (vv i12))).trans
        (congr (congrArg (clK ((vv i8).eval ρ) ((vv i9).eval ρ) ((vv i10).eval ρ) ((vv i11).eval ρ)).mul
          (evC_scalD ρ (vv i8) (vv i9) (vv i10) (vv i11) q)) (evC_topG ρ (vv i12)))))

/-- **E3.** `(a + b ω)(c + d ω) = (a c + 5 b d) + (a d + b c) ω`. -/
theorem zomega_mul (a b c d : QStar) :
    LS.mul (LS.add (LS.scal a) (LS.mul (LS.scal b) omegaS)) (LS.add (LS.scal c) (LS.mul (LS.scal d) omegaS)) =
      LS.add (LS.scal (a * c + fiveG 𝟙 * (b * d))) (LS.mul (LS.scal (a * d + b * c)) omegaS) := by
  have h := eqC_of_check (valV a b c d 𝟘 𝟘 𝟘 𝟘 (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (-eight))
    c_zomega
  have h2 := (evC_mulD (valV a b c d 𝟘 𝟘 𝟘 𝟘 (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (-eight))
    (vv i8) (vv i9) (vv i10) (vv i11)
    (LPv.add (LPv.scal (vv i0)) (LPv.mul (LPv.scal (vv i1)) (topG PE.zero (vv i12))))
    (LPv.add (LPv.scal (vv i2)) (LPv.mul (LPv.scal (vv i3)) (topG PE.zero (vv i12))))).symm.trans h
  have e5 : (-eight) * (-eight) * (dG1 𝟙 Quat.h2 * dG1 𝟙 Quat.h2 * dG3 Quat.h2 * dG4 𝟙 Quat.h2) * (b * d) =
      fiveG 𝟙 * (b * d) := by rw [omega_scalar]
  have hs : (vv i0 * vv i2 + vv i12 * vv i12 * (vv i8 * vv i9 * vv i10 * vv i11) * (vv i1 * vv i3)).eval
      (valV a b c d 𝟘 𝟘 𝟘 𝟘 (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (-eight)) =
      a * c + fiveG 𝟙 * (b * d) := by
    show a * c + (-eight) * (-eight) * (dG1 𝟙 Quat.h2 * dG1 𝟙 Quat.h2 * dG3 Quat.h2 * dG4 𝟙 Quat.h2) * (b * d) = _
    rw [e5]
  have hs2 : (vv i0 * vv i3 + vv i1 * vv i2).eval
      (valV a b c d 𝟘 𝟘 𝟘 𝟘 (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) (-eight)) =
      a * d + b * c := rfl
  rw [evZ, evZ, evZ, hs, hs2, evV_d1, evV_d2, evV_d3, evV_d4, evV_c, evV_y1, evV_y2, evV_y3, evV_y4] at h2
  have ho : omegaS = topG 𝟘 (-eight) := rfl
  rw [ho]
  have hL : LS = clK (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) := rfl
  rw [hL]
  exact h2

/-- **E3.** The algebra `QStar[ω]` is commutative. -/
theorem zomega_comm (a b c d : QStar) :
    LS.mul (LS.add (LS.scal a) (LS.mul (LS.scal b) omegaS)) (LS.add (LS.scal c) (LS.mul (LS.scal d) omegaS)) =
      LS.mul (LS.add (LS.scal c) (LS.mul (LS.scal d) omegaS)) (LS.add (LS.scal a) (LS.mul (LS.scal b) omegaS)) := by
  rw [zomega_mul, zomega_mul, mul_comm a c, mul_comm b d, mul_comm a d, mul_comm b c, add_comm (d * a)]

/-! ## F: the spin lift of the Coxeter element -/

/-- The normalised lift `u` (explicit coordinates, `t = 1/2`). -/
abbrev uS : C4 QStar := uPow1 𝟘 𝟙 Quat.h2

/-- `uⁿ`. -/
def upow : TreeN → C4 QStar
  | [] => LS.one
  | _ :: n => LS.mul (upow n) uS

theorem upow_succ (n : TreeN) : upow (vs n) = LS.mul (upow n) uS := rfl

/-- Coordinatewise evaluation of `withR`. -/
theorem evW (ρ : TreeN → QStar) (f : PE) (q r : C4 PE) :
    evC ρ (withR f q r) = withR (f.eval ρ) (evC ρ q) (evC ρ r) := rfl

theorem withR_zero (q r : C4 QStar) : withR 𝟘 q r = q := by
  apply C4_ext
  all_goals exact (congrArg (fun w => _ + w) (zero_mul _)).trans (add_zero _)

theorem fz (l : List QStar) : (tv + tv + -PE.one).eval (lookup (Quat.h2 :: l)) = 𝟘 := by
  show Quat.h2 + Quat.h2 + -𝟙 = 𝟘
  rw [Quat.h2_add, add_neg_cancel]

theorem ev_u1 (l : List QStar) : evC (lookup (Quat.h2 :: l)) (uPow1 PE.zero PE.one tv) = uPow1 𝟘 𝟙 Quat.h2 := rfl
theorem ev_u2 (l : List QStar) : evC (lookup (Quat.h2 :: l)) (uPow2 PE.zero PE.one tv) = uPow2 𝟘 𝟙 Quat.h2 := rfl
theorem ev_u3 (l : List QStar) : evC (lookup (Quat.h2 :: l)) (uPow3 PE.zero PE.one tv) = uPow3 𝟘 𝟙 Quat.h2 := rfl
theorem ev_u4 (l : List QStar) : evC (lookup (Quat.h2 :: l)) (uPow4 PE.zero PE.one tv) = uPow4 𝟘 𝟙 Quat.h2 := rfl
theorem ev_u5 (l : List QStar) : evC (lookup (Quat.h2 :: l)) (uPow5 PE.zero PE.one) = uPow5 𝟘 𝟙 := rfl
theorem ev_u6 (l : List QStar) : evC (lookup (Quat.h2 :: l)) (uPow6 PE.zero PE.one tv) = uPow6 𝟘 𝟙 Quat.h2 := rfl
theorem ev_u7 (l : List QStar) : evC (lookup (Quat.h2 :: l)) (uPow7 PE.zero PE.one tv) = uPow7 𝟘 𝟙 Quat.h2 := rfl
theorem ev_u8 (l : List QStar) : evC (lookup (Quat.h2 :: l)) (uPow8 PE.zero PE.one tv) = uPow8 𝟘 𝟙 Quat.h2 := rfl
theorem ev_u9 (l : List QStar) : evC (lookup (Quat.h2 :: l)) (uPow9 PE.zero PE.one tv) = uPow9 𝟘 𝟙 Quat.h2 := rfl
theorem ev_u10 (l : List QStar) : evC (lookup (Quat.h2 :: l)) (uPow10 PE.zero PE.one) = uPow10 𝟘 𝟙 := rfl

theorem step1 : LS.mul (uPow1 𝟘 𝟙 Quat.h2) (uPow1 𝟘 𝟙 Quat.h2) = uPow2 𝟘 𝟙 Quat.h2 := by
  have h := eqC_of_check (lookup [Quat.h2]) c_p1
  rw [evT_mul [] (uPow1 PE.zero PE.one tv) (uPow1 PE.zero PE.one tv), evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow2 PE.zero PE.one tv) R_p1,
    ev_u1 [], ev_u2 [], fz [], withR_zero] at h
  exact h

theorem step2 : LS.mul (uPow2 𝟘 𝟙 Quat.h2) (uPow1 𝟘 𝟙 Quat.h2) = uPow3 𝟘 𝟙 Quat.h2 := by
  have h := eqC_of_check (lookup [Quat.h2]) c_p2
  rw [evT_mul [] (uPow2 PE.zero PE.one tv) (uPow1 PE.zero PE.one tv), evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow3 PE.zero PE.one tv) R_p2,
    ev_u2 [], ev_u1 [], ev_u3 [], fz [], withR_zero] at h
  exact h

theorem step3 : LS.mul (uPow3 𝟘 𝟙 Quat.h2) (uPow1 𝟘 𝟙 Quat.h2) = uPow4 𝟘 𝟙 Quat.h2 := by
  have h := eqC_of_check (lookup [Quat.h2]) c_p3
  rw [evT_mul [] (uPow3 PE.zero PE.one tv) (uPow1 PE.zero PE.one tv), evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow4 PE.zero PE.one tv) R_p3,
    ev_u3 [], ev_u1 [], ev_u4 [], fz [], withR_zero] at h
  exact h

theorem step4 : LS.mul (uPow4 𝟘 𝟙 Quat.h2) (uPow1 𝟘 𝟙 Quat.h2) = uPow5 𝟘 𝟙 := by
  have h := eqC_of_check (lookup [Quat.h2]) c_p4
  rw [evT_mul [] (uPow4 PE.zero PE.one tv) (uPow1 PE.zero PE.one tv), evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow5 PE.zero PE.one) R_p4,
    ev_u4 [], ev_u1 [], ev_u5 [], fz [], withR_zero] at h
  exact h

theorem step5 : LS.mul (uPow5 𝟘 𝟙) (uPow1 𝟘 𝟙 Quat.h2) = uPow6 𝟘 𝟙 Quat.h2 := by
  have h := eqC_of_check (lookup [Quat.h2]) c_p5
  rw [evT_mul [] (uPow5 PE.zero PE.one) (uPow1 PE.zero PE.one tv), evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow6 PE.zero PE.one tv) R_p5,
    ev_u5 [], ev_u1 [], ev_u6 [], fz [], withR_zero] at h
  exact h

theorem step6 : LS.mul (uPow6 𝟘 𝟙 Quat.h2) (uPow1 𝟘 𝟙 Quat.h2) = uPow7 𝟘 𝟙 Quat.h2 := by
  have h := eqC_of_check (lookup [Quat.h2]) c_p6
  rw [evT_mul [] (uPow6 PE.zero PE.one tv) (uPow1 PE.zero PE.one tv), evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow7 PE.zero PE.one tv) R_p6,
    ev_u6 [], ev_u1 [], ev_u7 [], fz [], withR_zero] at h
  exact h

theorem step7 : LS.mul (uPow7 𝟘 𝟙 Quat.h2) (uPow1 𝟘 𝟙 Quat.h2) = uPow8 𝟘 𝟙 Quat.h2 := by
  have h := eqC_of_check (lookup [Quat.h2]) c_p7
  rw [evT_mul [] (uPow7 PE.zero PE.one tv) (uPow1 PE.zero PE.one tv), evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow8 PE.zero PE.one tv) R_p7,
    ev_u7 [], ev_u1 [], ev_u8 [], fz [], withR_zero] at h
  exact h

theorem step8 : LS.mul (uPow8 𝟘 𝟙 Quat.h2) (uPow1 𝟘 𝟙 Quat.h2) = uPow9 𝟘 𝟙 Quat.h2 := by
  have h := eqC_of_check (lookup [Quat.h2]) c_p8
  rw [evT_mul [] (uPow8 PE.zero PE.one tv) (uPow1 PE.zero PE.one tv), evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow9 PE.zero PE.one tv) R_p8,
    ev_u8 [], ev_u1 [], ev_u9 [], fz [], withR_zero] at h
  exact h

theorem step9 : LS.mul (uPow9 𝟘 𝟙 Quat.h2) (uPow1 𝟘 𝟙 Quat.h2) = uPow10 𝟘 𝟙 := by
  have h := eqC_of_check (lookup [Quat.h2]) c_p9
  rw [evT_mul [] (uPow9 PE.zero PE.one tv) (uPow1 PE.zero PE.one tv), evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow10 PE.zero PE.one) R_p9,
    ev_u9 [], ev_u1 [], ev_u10 [], fz [], withR_zero] at h
  exact h

theorem upow_1 : upow n1 = uS := one_cmul _ _ _ _ _

theorem upow_2 : upow n2 = uPow2 𝟘 𝟙 Quat.h2 := by
  rw [show n2 = vs n1 from rfl, upow_succ, upow_1]
  exact step1

theorem upow_3 : upow n3 = uPow3 𝟘 𝟙 Quat.h2 := by
  rw [show n3 = vs n2 from rfl, upow_succ, upow_2]
  exact step2

theorem upow_4 : upow n4 = uPow4 𝟘 𝟙 Quat.h2 := by
  rw [show n4 = vs n3 from rfl, upow_succ, upow_3]
  exact step3

theorem upow_5 : upow n5 = uPow5 𝟘 𝟙 := by
  rw [show n5 = vs n4 from rfl, upow_succ, upow_4]
  exact step4

theorem upow_6 : upow n6 = uPow6 𝟘 𝟙 Quat.h2 := by
  rw [show n6 = vs n5 from rfl, upow_succ, upow_5]
  exact step5

theorem upow_7 : upow n7 = uPow7 𝟘 𝟙 Quat.h2 := by
  rw [show n7 = vs n6 from rfl, upow_succ, upow_6]
  exact step6

theorem upow_8 : upow n8 = uPow8 𝟘 𝟙 Quat.h2 := by
  rw [show n8 = vs n7 from rfl, upow_succ, upow_7]
  exact step7

theorem upow_9 : upow n9 = uPow9 𝟘 𝟙 Quat.h2 := by
  rw [show n9 = vs n8 from rfl, upow_succ, upow_8]
  exact step8

theorem upow_10 : upow n10 = uPow10 𝟘 𝟙 := by
  rw [show n10 = vs n9 from rfl, upow_succ, upow_9]
  exact step9

/-- **F. `u⁵ = −1`.** -/
theorem upow_five : upow n5 = LS.scal (-𝟙) := upow_5

/-- **F. `u¹⁰ = 1`.** -/
theorem upow_ten : upow n10 = LS.one := upow_10

theorem negtwo_ne_zero : -(𝟙 + 𝟙 : QStar) ≠ 𝟘 := fun h =>
  two_ne_zero' (K := QStar) (by rw [← neg_neg (𝟙 + 𝟙 : QStar), h, neg_zero])

theorem one_ne_negone : (𝟙 : QStar) ≠ -𝟙 := Quat.ne_neg_self one_ne_zero'

/-- **F. Exact order ten**: `uᵏ ≠ 1` for `k = 1, …, 9`. -/
theorem upow_ne_one :
    upow n1 ≠ LS.one ∧ upow n2 ≠ LS.one ∧ upow n3 ≠ LS.one ∧ upow n4 ≠ LS.one ∧ upow n5 ≠ LS.one ∧
      upow n6 ≠ LS.one ∧ upow n7 ≠ LS.one ∧ upow n8 ≠ LS.one ∧ upow n9 ≠ LS.one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [upow_1] at h
    exact negtwo_ne_zero (congrArg (fun X : C4 QStar => X.snd.snd.snd.snd) h)
  · intro h
    rw [upow_2] at h
    exact negtwo_ne_zero (congrArg (fun X : C4 QStar => X.snd.snd.snd.snd) h)
  · intro h
    rw [upow_3] at h
    exact two_ne_zero' (K := QStar) (congrArg (fun X : C4 QStar => X.snd.snd.snd.snd) h)
  · intro h
    rw [upow_4] at h
    exact two_ne_zero' (K := QStar) (congrArg (fun X : C4 QStar => X.snd.snd.snd.snd) h)
  · intro h
    rw [upow_5] at h
    exact one_ne_negone (congrArg (fun X : C4 QStar => X.fst.fst.fst.fst) h).symm
  · intro h
    rw [upow_6] at h
    exact two_ne_zero' (K := QStar) (congrArg (fun X : C4 QStar => X.snd.snd.snd.snd) h)
  · intro h
    rw [upow_7] at h
    exact two_ne_zero' (K := QStar) (congrArg (fun X : C4 QStar => X.snd.snd.snd.snd) h)
  · intro h
    rw [upow_8] at h
    exact negtwo_ne_zero (congrArg (fun X : C4 QStar => X.snd.snd.snd.snd) h)
  · intro h
    rw [upow_9] at h
    exact negtwo_ne_zero (congrArg (fun X : C4 QStar => X.snd.snd.snd.snd) h)

theorem ev_tt (l : List QStar) : (tv * tv).eval (lookup (Quat.h2 :: l)) = Quat.h2 * Quat.h2 := rfl

theorem evT_scal (l : List QStar) (s : PE) :
    evC (lookup (Quat.h2 :: l)) (LT.scal s) = LS.scal (s.eval (lookup (Quat.h2 :: l))) := by
  have e := evC_scalD (lookup (Quat.h2 :: l)) (dG1 PE.one tv) (dG1 PE.one tv) (dG3 tv) (dG4 PE.one tv) s
  rw [ev_dG1, ev_dG3, ev_dG4] at e
  exact e

theorem ev_r2 (l : List QStar) : evC (lookup l) (phiP (-PE.one) PE.one PE.zero PE.zero) = phiG 𝟘 (-𝟙) 𝟙 𝟘 𝟘 := rfl
theorem ev_r3 (l : List QStar) : evC (lookup l) (phiP PE.zero (-PE.one) PE.one PE.zero) = phiG 𝟘 𝟘 (-𝟙) 𝟙 𝟘 := rfl
theorem ev_r4 (l : List QStar) : evC (lookup l) (phiP PE.zero PE.zero (-PE.one) PE.one) = phiG 𝟘 𝟘 𝟘 (-𝟙) 𝟙 := rfl

/-- **F. The lift**: `u = (1/4) φ(α₁) φ(α₂) φ(α₃) φ(α₄)` for the simple roots `α₁ = e_{q1} − e_parent`,
`α₂ = e_{q2} − e_{q1}`, `α₃ = e_{q3} − e_{q2}`, `α₄ = e_{q4} − e_{q3}` (shell coordinates). -/
theorem uS_lift :
    LS.mul (LS.scal (Quat.h2 * Quat.h2)) (LS.mul (LS.mul (LS.mul eB1 (phiG 𝟘 (-𝟙) 𝟙 𝟘 𝟘)) (phiG 𝟘 𝟘 (-𝟙) 𝟙 𝟘))
      (phiG 𝟘 𝟘 𝟘 (-𝟙) 𝟙)) = uS := by
  have h := eqC_of_check (lookup [Quat.h2]) c_u1
  have e0 := evT_mul [] (LT.scal (tv * tv)) (LT.mul (LT.mul (LT.mul (phiP PE.one PE.zero PE.zero PE.zero)
    (phiP (-PE.one) PE.one PE.zero PE.zero)) (phiP PE.zero (-PE.one) PE.one PE.zero)) (phiP PE.zero PE.zero (-PE.one) PE.one))
  have e1 := evT_mul [] (LT.mul (LT.mul (phiP PE.one PE.zero PE.zero PE.zero)
    (phiP (-PE.one) PE.one PE.zero PE.zero)) (phiP PE.zero (-PE.one) PE.one PE.zero)) (phiP PE.zero PE.zero (-PE.one) PE.one)
  have e2 := evT_mul [] (LT.mul (phiP PE.one PE.zero PE.zero PE.zero)
    (phiP (-PE.one) PE.one PE.zero PE.zero)) (phiP PE.zero (-PE.one) PE.one PE.zero)
  have e3 := evT_mul [] (phiP PE.one PE.zero PE.zero PE.zero) (phiP (-PE.one) PE.one PE.zero PE.zero)
  rw [ev_eB1, ev_r2] at e3
  rw [e3, ev_r3] at e2
  rw [e2, ev_r4] at e1
  rw [e1, evT_scal, ev_tt] at e0
  rw [e0, evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow1 PE.zero PE.one tv) R_u1, ev_u1 [], fz [], withR_zero] at h
  exact h

/-- **F.** `u · u⁹ = 1` (so `u⁹ = u⁻¹` on both sides, with `step9`). -/
theorem u_inv : LS.mul uS (uPow9 𝟘 𝟙 Quat.h2) = LS.one := by
  have h := eqC_of_check (lookup [Quat.h2]) c_inv
  rw [evT_mul [] (uPow1 PE.zero PE.one tv) (uPow9 PE.zero PE.one tv), evW (lookup [Quat.h2]) (tv + tv + -PE.one) (uPow10 PE.zero PE.one) R_inv,
    ev_u1 [], ev_u9 [], ev_u10 [], fz [], withR_zero] at h
  exact h

theorem ev_phiP (a1 a2 a3 a4 : QStar) :
    evC (lookup [Quat.h2, a1, a2, a3, a4]) (phiP (vv i1) (vv i2) (vv i3) (vv i4)) = phiG 𝟘 a1 a2 a3 a4 := rfl

theorem ev_phiCox (a1 a2 a3 a4 : QStar) :
    evC (lookup [Quat.h2, a1, a2, a3, a4]) (phiP (coxA (vv i1) (vv i2) (vv i3) (vv i4)).1
      (coxA (vv i1) (vv i2) (vv i3) (vv i4)).2.1 (coxA (vv i1) (vv i2) (vv i3) (vv i4)).2.2.1
      (coxA (vv i1) (vv i2) (vv i3) (vv i4)).2.2.2) =
    phiG 𝟘 (coxA a1 a2 a3 a4).1 (coxA a1 a2 a3 a4).2.1 (coxA a1 a2 a3 a4).2.2.1 (coxA a1 a2 a3 a4).2.2.2 := rfl

/-- **F. Conjugation by `u`** acts on the frame vectors by the Coxeter transformation `coxA`. -/
theorem conj_phiG (a1 a2 a3 a4 : QStar) :
    LS.mul (LS.mul uS (phiG 𝟘 a1 a2 a3 a4)) (uPow9 𝟘 𝟙 Quat.h2) =
      phiG 𝟘 (coxA a1 a2 a3 a4).1 (coxA a1 a2 a3 a4).2.1 (coxA a1 a2 a3 a4).2.2.1 (coxA a1 a2 a3 a4).2.2.2 := by
  -- Each certificate contains only one Clifford multiplication.  We combine
  -- the evaluated equalities, not the gigantic polynomial product.
  have hL := eqC_of_check (lookup [Quat.h2, a1, a2, a3, a4]) c_conj_left
  rw [evT_mul [a1, a2, a3, a4]
        (uPow1 PE.zero PE.one tv) (phiP (vv i1) (vv i2) (vv i3) (vv i4)),
      evW (lookup [Quat.h2, a1, a2, a3, a4])
        (tv + tv + -PE.one) conjMid R_conj_left,
      ev_u1 [a1, a2, a3, a4], ev_phiP,
      fz [a1, a2, a3, a4], withR_zero] at hL
  have hR := eqC_of_check (lookup [Quat.h2, a1, a2, a3, a4]) c_conj_right
  rw [evT_mul [a1, a2, a3, a4] conjMid (uPow9 PE.zero PE.one tv),
      evW (lookup [Quat.h2, a1, a2, a3, a4]) (tv + tv + -PE.one)
        (phiP (coxA (vv i1) (vv i2) (vv i3) (vv i4)).1
          (coxA (vv i1) (vv i2) (vv i3) (vv i4)).2.1
          (coxA (vv i1) (vv i2) (vv i3) (vv i4)).2.2.1
          (coxA (vv i1) (vv i2) (vv i3) (vv i4)).2.2.2)
        R_conj_right,
      ev_u9 [a1, a2, a3, a4], ev_phiCox,
      fz [a1, a2, a3, a4], withR_zero] at hR
  have hu : uS = uPow1 𝟘 𝟙 Quat.h2 := rfl
  rw [hu, hL]
  exact hR

/-- The Coxeter transformation on shell coordinates, read through the chosen five-cycle of Phase C:
`(coxF a)_d = (shellZ a)(cyc5⁻¹ d)`. -/
def coxF (a : Child four → QStar) : Child four → QStar := fun d => shellZ a (cyc5rev (some d))

theorem c_sum_neg : polyCheck (-(PE.zero + vv i0 + vv i1 + vv i2 + vv i3)) (-vv i0 + -vv i1 + -vv i2 + -vv i3) = true := by
  decide +kernel

theorem coxF_q1 (a : Child four → QStar) : coxF a q1 = -a q1 + -a q2 + -a q3 + -a q4 := by
  show shellZ a (cyc5rev (some q1)) = _
  rw [show cyc5rev (some q1) = none from by decide]
  exact polyCheck_sound (lookup [a q1, a q2, a q3, a q4]) c_sum_neg

theorem coxF_q2 (a : Child four → QStar) : coxF a q2 = a q1 := by
  show shellZ a (cyc5rev (some q2)) = _
  rw [show cyc5rev (some q2) = some q1 from by decide]
  rfl

theorem coxF_q3 (a : Child four → QStar) : coxF a q3 = a q2 := by
  show shellZ a (cyc5rev (some q3)) = _
  rw [show cyc5rev (some q3) = some q2 from by decide]
  rfl

theorem coxF_q4 (a : Child four → QStar) : coxF a q4 = a q3 := by
  show shellZ a (cyc5rev (some q4)) = _
  rw [show cyc5rev (some q4) = some q3 from by decide]
  rfl

/-- **F. Conjugation by the spin lift realises the Coxeter element of Phase C** on shell vectors:
`u · phi(a) · u⁻¹ = phi(coxF a)`. -/
theorem conj_phi (a : Child four → QStar) : LS.mul (LS.mul uS (phi a)) (uPow9 𝟘 𝟙 Quat.h2) = phi (coxF a) := by
  have h := conj_phiG (a q1) (a q2) (a q3) (a q4)
  unfold phi
  rw [coxF_q1, coxF_q2, coxF_q3, coxF_q4]
  exact h

theorem c_cox_none : polyCheck (-(PE.zero + (-vv i0 + -vv i1 + -vv i2 + -vv i3) + vv i0 + vv i1 + vv i2)) (vv i3) = true := by
  decide +kernel

/-- **F (comparison with C2).** In the zero-sum model, `coxF` is exactly the Coxeter element `cox`
of Phase C, i.e. the coordinate permutation by `cyc5⁻¹` (`cox_apply`). -/
theorem shellZ_coxF (a : Child four → QStar) : shellZ (coxF a) = cox (shellZ a) := by
  funext y
  rw [cox_apply]
  cases y with
  | none =>
    show -(𝟘 + coxF a q1 + coxF a q2 + coxF a q3 + coxF a q4) = shellZ a (cyc5rev none)
    rw [coxF_q1, coxF_q2, coxF_q3, coxF_q4]
    exact polyCheck_sound (lookup [a q1, a q2, a q3, a q4]) c_cox_none
  | some d => rfl

/-! ### The sign of the lift -/

theorem c_neg_neg : checkC (LPs.neg (LPs.neg sX)) sX = true := by decide +kernel
theorem c_neg_scal : checkC (LPs.neg (LPs.scal sS)) (LPs.scal (-sS)) = true := by decide +kernel

theorem neg_negC (x : C4 QStar) : LS.neg (LS.neg x) = x := by
  have h := eqC_of_check (valS x x x (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) 𝟘) c_neg_neg
  rw [evC_negD, evC_negD, evS_x, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem neg_scalC (s : QStar) : LS.neg (LS.scal s) = LS.scal (-s) := by
  have h := eqC_of_check (valS LS.one LS.one LS.one (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) s)
    c_neg_scal
  rw [evC_negD, evC_scalD, evC_scalD, evS_s, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

/-- **Lift-sign control**: `u` and `−u` induce the same conjugation `x ↦ g x g⁻¹`. -/
theorem conj_neg (g x g' : C4 QStar) :
    LS.mul (LS.mul (LS.neg g) x) (LS.neg g') = LS.mul (LS.mul g x) g' := by
  rw [neg_cmul, cmul_neg, neg_cmul, neg_negC]

/-- `(−u)ⁿ`. -/
def nupow : TreeN → C4 QStar
  | [] => LS.one
  | _ :: n => LS.mul (nupow n) (LS.neg uS)

theorem nupow_1 : nupow n1 = LS.neg uS := one_cmul _ _ _ _ _

theorem nupow_2 : nupow n2 = uPow2 𝟘 𝟙 Quat.h2 := by
  show LS.mul (nupow n1) (LS.neg uS) = _
  rw [nupow_1, neg_cmul, cmul_neg, neg_negC]
  exact step1

theorem nupow_3 : nupow n3 = LS.neg (uPow3 𝟘 𝟙 Quat.h2) := by
  show LS.mul (nupow n2) (LS.neg uS) = _
  rw [nupow_2, cmul_neg]
  exact congrArg LS.neg step2

theorem nupow_4 : nupow n4 = uPow4 𝟘 𝟙 Quat.h2 := by
  show LS.mul (nupow n3) (LS.neg uS) = _
  rw [nupow_3, neg_cmul, cmul_neg, neg_negC]
  exact step3

/-- **Lift-sign control**: `(−u)⁵ = +1`, whereas `u⁵ = −1`: the two lifts of the same rotation have
orders five and ten. -/
theorem nupow_five : nupow n5 = LS.one := by
  show LS.mul (nupow n4) (LS.neg uS) = _
  rw [nupow_4, cmul_neg]
  have e : LS.mul (uPow4 𝟘 𝟙 Quat.h2) uS = LS.scal (-𝟙) := step4
  rw [e, neg_scalC, neg_neg]
  rfl

theorem negu_ne_u : LS.neg uS ≠ uS := by
  intro h
  have e := congrArg (fun X : C4 QStar => X.snd.snd.snd.snd) h
  exact negtwo_ne_zero (Quat.eq_zero_of_eq_neg e.symm)

end Cliff
end LocalStar
end
