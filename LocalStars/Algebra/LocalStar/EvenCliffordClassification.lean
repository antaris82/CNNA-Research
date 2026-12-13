module

public import LocalStar.QuadraticOmega
public import LocalStar.CliffordBivectorLie

@[expose] public section

/-!
# Task 35, Phase B — the even Clifford algebra of the shell model and its quaternion structure

**Even part (eight coordinates).**  `IsEven x :≡ LS.hat x = x` on the Task-34 sixteen-coordinate shell
Clifford model `LS` (diagonal form `(1/2, 1/2, 1/4, 5/4)`, i.e. `I₄ + J₄` in the chosen frame).  It is
closed under `0`, `1`, `+`, negation, `QStar` scaling and multiplication (`isEven_*`).  Every even
element equals `evenOf 0 (evenPart x)` (`even_eq_evenOf`): eight coordinates — scalar, the six
`gᵢgⱼ` (`evBasis_g12 … evBasis_g34`, products of the generators) and the top element `g₁g₂g₃g₄` —
with uniqueness `evenOf_injective` and `isEven_iff`.

**The quadratic field `Kω = QStar[ω]`.**  `KW = KP QStar` (pairs `re + im ω`), `kmulW` uses `ω² = 5`;
commutative-ring laws are certified (`kmulW_comm`, `kmulW_assoc`, `kmulW_add`, …) and every nonzero
element has the explicit inverse `kinvW` (`kmulW_inv`, from `five_not_square` via `norm5_ne_zero`).
`kemb k = zom k.re k.im` is an injective unital ring homomorphism into the even part
(`kemb_mul`, `kemb_add`, `kemb_one`, `kemb_injective`, `kemb_even`), central there
(`kemb_central`), and **the even center is exactly `kemb Kω`** (`even_center`, via
`even_center_of_comm`: commuting with `I` and `J` already forces membership).

**Hamilton classification (closed).**  With `I = 2 g₁g₂`, `J = 2 g₁g₃ + 2 g₂g₃` (rational change of
generators from the diagonal frame; the generic Hilbert parameters are `α = −p² d₁d₂`,
`β = −q² (d₁ + d₂) d₃`, `γ = r² d₁d₂d₃d₄`, certified once symbolically in `c_fwd_mul`), one has
`I² = J² = −1`, `IJ = −JI` (`IS_sq`, `JS_sq`, `IS_JS_anti`).  The map
`fwdS (c₀, c₁, c₂, c₃) = c₀ + c₁ I + c₂ J + c₃ IJ` (`c_k ∈ Kω` through `kemb`) is additive, unital,
`Kω`-linear and multiplicative for **Hamilton's product over `Kω`** (`hamW`, `hamW_eq` with the
textbook formulas), lands in the even part, and has the explicit two-sided inverse `invH`
(`invH_fwdS`, `fwdS_invH`); see `even_clifford_hamilton` and the `Kω`-basis statement
`even_kw_basis`.  Hence the even Clifford algebra is isomorphic, as a unital associative
`Kω`-algebra, to Hamilton's quaternions over `QStar[ω]`.

**Comparisons.**  Phase A (`σ = −1`): `quatH_mul`, `quatH_injective`, `quatH_bracket` embed the
rational quaternion product and its commutator.  Phase C: pure (trace-zero) elements of `HW` are
exactly the bivectors (`fwdS_pure`, `biv_pure`), and the Clifford commutator of bivectors is
`2 · bivC (bbrS …)` (`pure_bracket`, `lsComm_biv`): the six-`QStar`-dimensional bivector Lie
algebra is the three-`Kω`-dimensional trace-zero quaternion Lie algebra, with the half-bracket.

**Phase E.**  The order-ten element `u = uS` (`u⁵ = −1`, `u¹⁰ = 1`) is a group element.  Conjugation
`conjU x = u x u⁹` is a unital algebra automorphism (`conjU_mul`, `conjU_add`, `conjU_one`), a Lie
automorphism of the commutator (`conjU_lsComm`), fixes `Kω` (`conjU_kemb`), preserves the even part,
the scalar and top coordinates, hence maps bivectors to bivectors (`conjU_biv`), inducing a Lie
automorphism `conjB` of the half-bracket (`conjB_bbr`).  No exponential, logarithm or Lie algebra is
produced from `u`; the positive shell form, `qnorm`, `bqs` and the resistance metrics stay separate.
-/

open CSR CRing TField TOField

namespace LocalStar
namespace Cliff

open Zorn PolyId Shell FiveSq
open Quat (pc1 pc2 pc3 pc1_add pc2_add pc3_add pc1_smul pc2_smul pc3_smul pc1_neg pc2_neg pc3_neg ofP ofP_pc gT_pc)

/-! ## Generic carriers: the quadratic extension and generalized quaternions -/

/-- Pairs `re + im·ω` (coordinates of the quadratic extension). -/
structure KP (S : Type) where
  re : S
  im : S

/-- Quaternion coordinates over the quadratic extension: `c₀ + c₁ I + c₂ J + c₃ IJ`. -/
structure HQ (S : Type) where
  c0 : KP S
  c1 : KP S
  c2 : KP S
  c3 : KP S

section GenOps
variable {S : Type} [Add S] [Mul S] [Neg S]

def kaddG (x y : KP S) : KP S := ⟨x.re + y.re, x.im + y.im⟩
def knegG (x : KP S) : KP S := ⟨-x.re, -x.im⟩
/-- `(x + y ω)(u + v ω) = (x u + γ y v) + (x v + y u) ω` with `ω² = γ`. -/
def kmulG (g : S) (x y : KP S) : KP S := ⟨x.re * y.re + g * (x.im * y.im), x.re * y.im + x.im * y.re⟩
def ksmulG (c : S) (x : KP S) : KP S := ⟨c * x.re, c * x.im⟩

/-- **The generalized quaternion product** `(α, β)` over `K_γ`: `I² = α`, `J² = β`, `IJ = −JI`. -/
def hmulG (al be g : S) (a b : HQ S) : HQ S :=
  ⟨kaddG (kaddG (kaddG (kmulG g a.c0 b.c0) (ksmulG al (kmulG g a.c1 b.c1))) (ksmulG be (kmulG g a.c2 b.c2)))
      (ksmulG (-(al * be)) (kmulG g a.c3 b.c3)),
   kaddG (kaddG (kaddG (kmulG g a.c0 b.c1) (kmulG g a.c1 b.c0)) (ksmulG (-be) (kmulG g a.c2 b.c3)))
      (ksmulG be (kmulG g a.c3 b.c2)),
   kaddG (kaddG (kaddG (kmulG g a.c0 b.c2) (kmulG g a.c2 b.c0)) (ksmulG al (kmulG g a.c1 b.c3)))
      (ksmulG (-al) (kmulG g a.c3 b.c1)),
   kaddG (kaddG (kaddG (kmulG g a.c0 b.c3) (kmulG g a.c3 b.c0)) (kmulG g a.c1 b.c2))
      (knegG (kmulG g a.c2 b.c1))⟩

end GenOps

section Fwd
variable {S A : Type}

/-- `x + y W` inside a level. -/
def zKG (L : Lv S A) (W : A) (x : KP S) : A := L.add (L.scal x.re) (L.mul (L.scal x.im) W)

/-- **The forward map** `c₀ + c₁ I + c₂ J + c₃ (I J)` with `c_k ∈ span{1, W}`. -/
def fwdG (L : Lv S A) (I J W : A) (a : HQ S) : A :=
  L.add (L.add (L.add (zKG L W a.c0) (L.mul (zKG L W a.c1) I)) (L.mul (zKG L W a.c2) J))
    (L.mul (zKG L W a.c3) (L.mul I J))

end Fwd

/-! ## The master certificate -/

def ix27 : TreeN := vs ix26

def sHa : HQ PE := ⟨⟨vv i0, vv i1⟩, ⟨vv i2, vv i3⟩, ⟨vv i4, vv i5⟩, ⟨vv i6, vv i7⟩⟩
def sHb : HQ PE := ⟨⟨vv i8, vv i9⟩, ⟨vv i10, vv i11⟩, ⟨vv i12, vv i13⟩, ⟨vv i14, vv i15⟩⟩
def hp : PE := vv i16
def hq : PE := vv i17
def hr : PE := vv ix18
def hd1 : PE := vv ix19
def hd2 : PE := vv ix20
def hd3 : PE := vv ix21
def hd4 : PE := vv ix22

abbrev LH : Lv PE (C4 PE) := LPd hd1 hd2 hd3 hd4
def sI : C4 PE := bivC PE.zero ⟨hp, PE.zero, PE.zero, PE.zero, PE.zero, PE.zero⟩
def sJ : C4 PE := bivC PE.zero ⟨PE.zero, hq, hq, PE.zero, PE.zero, PE.zero⟩
def sW : C4 PE := topG PE.zero hr
def sAl : PE := -(hp * hp * (hd1 * hd2))
def sBe : PE := -(hq * hq * ((hd1 + hd2) * hd3))
def sGa : PE := hr * hr * (hd1 * hd2 * hd3 * hd4)

theorem c_fwd_mul : checkC (LH.mul (fwdG LH sI sJ sW sHa) (fwdG LH sI sJ sW sHb))
    (fwdG LH sI sJ sW (hmulG sAl sBe sGa sHa sHb)) = true := by decide +kernel


/-! ## Transfer to a commutative ring -/

section EvalH
variable {K : Type} [CRing K]

def evK (ρ : TreeN → K) (x : KP PE) : KP K := ⟨x.re.eval ρ, x.im.eval ρ⟩
def evH (ρ : TreeN → K) (a : HQ PE) : HQ K := ⟨evK ρ a.c0, evK ρ a.c1, evK ρ a.c2, evK ρ a.c3⟩

theorem evH_hmul (ρ : TreeN → K) (al be g : PE) (a b : HQ PE) :
    evH ρ (hmulG al be g a b) = hmulG (al.eval ρ) (be.eval ρ) (g.eval ρ) (evH ρ a) (evH ρ b) := rfl

theorem fwdG_hom {A B : Type} {ρ : TreeN → K} {L : Lv PE A} {L' : Lv K B} {f : A → B}
    (h : IsHom ρ L L' f) (I J W : A) (a : HQ PE) :
    f (fwdG L I J W a) = fwdG L' (f I) (f J) (f W) (evH ρ a) := by
  unfold fwdG zKG
  repeat (first | rw [h.add] | rw [h.mul] | rw [h.scal])
  rfl

theorem evC_fwdH (ρ : TreeN → K) (x : HQ PE) :
    evC ρ (fwdG LH sI sJ sW x) =
      fwdG (clK (hd1.eval ρ) (hd2.eval ρ) (hd3.eval ρ) (hd4.eval ρ)) (evC ρ sI) (evC ρ sJ) (evC ρ sW) (evH ρ x) :=
  fwdG_hom (isHom_cl4 ρ hd1 hd2 hd3 hd4) sI sJ sW x

end EvalH

/-! ## The shell specialization -/

/-- `I = 2 g₁ g₂`. -/
def IS : C4 QStar := bivC 𝟘 ⟨𝟙 + 𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩
/-- `J = 2 g₁ g₃ + 2 g₂ g₃`. -/
def JS : C4 QStar := bivC 𝟘 ⟨𝟘, 𝟙 + 𝟙, 𝟙 + 𝟙, 𝟘, 𝟘, 𝟘⟩

/-- The quadratic field `Kω = QStar[ω]` as coordinate pairs `re + im ω`. -/
abbrev KW : Type := KP QStar
/-- Quaternion coordinates over `Kω`. -/
abbrev HW : Type := HQ QStar

/-- **The forward map** `HW → C4 QStar`, `(c₀, c₁, c₂, c₃) ↦ c₀ + c₁ I + c₂ J + c₃ I J`, the `c_k` acting
through the embedded field `zom`. -/
def fwdS (a : HW) : C4 QStar := fwdG LS IS JS omegaS a

/-- **Hamilton's product over `Kω`** (`I² = J² = −1`, `IJ = −JI`, `ω² = 5`). -/
def hamW (a b : HW) : HW := hmulG (-𝟙) (-𝟙) fiveQ a b

def valH (a b : HW) (p q r d1 d2 d3 d4 : QStar) : TreeN → QStar :=
  lookup [a.c0.re, a.c0.im, a.c1.re, a.c1.im, a.c2.re, a.c2.im, a.c3.re, a.c3.im,
    b.c0.re, b.c0.im, b.c1.re, b.c1.im, b.c2.re, b.c2.im, b.c3.re, b.c3.im, p, q, r, d1, d2, d3, d4]

def tq : PE := vv i0
def tt2 : PE := PE.one + PE.one

theorem c_al : polyCheck (tt2 * tt2 * (dG1 PE.one tq * dG1 PE.one tq))
    ((tq * tt2) * (tq * tt2) * (tq * tt2) * (tq * tt2)) = true := by decide +kernel
theorem c_be : polyCheck (tt2 * tt2 * ((dG1 PE.one tq + dG1 PE.one tq) * dG3 tq))
    ((tq * tt2) * (tq * tt2) * (tq * tt2) * (tq * tt2)) = true := by decide +kernel

theorem shell_alpha : -((𝟙 + 𝟙) * (𝟙 + 𝟙) * (dS1 * dS1)) = -(𝟙 : QStar) := by
  have e : (𝟙 + 𝟙) * (𝟙 + 𝟙) * (dS1 * dS1) =
      (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) :=
    polyCheck_sound (lookup [Quat.h2]) c_al
  rw [e, Quat.h2_two, mul_one, mul_one, mul_one]

theorem shell_beta : -((𝟙 + 𝟙) * (𝟙 + 𝟙) * ((dS1 + dS1) * dS3)) = -(𝟙 : QStar) := by
  have e : (𝟙 + 𝟙) * (𝟙 + 𝟙) * ((dS1 + dS1) * dS3) =
      (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) :=
    polyCheck_sound (lookup [Quat.h2]) c_be
  rw [e, Quat.h2_two, mul_one, mul_one, mul_one]

theorem shell_gamma : -eight * -eight * (dS1 * dS1 * dS3 * dS4) = fiveQ := omega_scalar

/-- **`fwdS` is multiplicative**: `fwdS a · fwdS b = fwdS (a ⋆_Hamilton b)`. -/
theorem fwdS_mul (a b : HW) : LS.mul (fwdS a) (fwdS b) = fwdS (hamW a b) := by
  have h := eqC_of_check (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) c_fwd_mul
  rw [evC_mulD, evC_fwdH, evC_fwdH, evC_fwdH, evH_hmul] at h
  have e1 : sAl.eval (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = -𝟙 := shell_alpha
  have e2 : sBe.eval (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = -𝟙 := shell_beta
  have e3 : sGa.eval (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = fiveQ := shell_gamma
  have r1 : hd1.eval (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = dS1 := rfl
  have r2 : hd2.eval (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = dS1 := rfl
  have r3 : hd3.eval (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = dS3 := rfl
  have r4 : hd4.eval (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = dS4 := rfl
  have rI : evC (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) sI = IS := rfl
  have rJ : evC (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) sJ = JS := rfl
  have rW : evC (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) sW = omegaS := rfl
  have ra : evH (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) sHa = a := rfl
  have rb : evH (valH a b (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) sHb = b := rfl
  rw [e1, e2, e3, r1, r2, r3, r4, rI, rJ, rW, ra, rb] at h
  have t1 : fwdS a = fwdG (clK dS1 dS1 dS3 dS4) IS JS omegaS a := rfl
  have t2 : fwdS b = fwdG (clK dS1 dS1 dS3 dS4) IS JS omegaS b := rfl
  have t3 : hamW a b = hmulG (-𝟙) (-𝟙) fiveQ a b := rfl
  have t4 : LS = clK dS1 dS1 dS3 dS4 := rfl
  rw [t1, t2, t3, t4]
  exact h

/-! ## The even part: closure, eight coordinates, basis -/

/-- Even coordinates: scalar, the six bivector coordinates, and the top (grade-four) coordinate. -/
structure Ev (K : Type) where
  sc : K
  bv : Biv K
  tp : K

section EvGen
variable {S : Type}

/-- The even element with coordinates `e` (positions `0; 3, 5, 6, 9, 10, 12; 15`). -/
def evenOf (z : S) (e : Ev S) : C4 S :=
  ⟨⟨⟨⟨e.sc, z⟩, ⟨z, e.bv.b12⟩⟩, ⟨⟨z, e.bv.b13⟩, ⟨e.bv.b23, z⟩⟩⟩,
   ⟨⟨⟨z, e.bv.b14⟩, ⟨e.bv.b24, z⟩⟩, ⟨⟨e.bv.b34, z⟩, ⟨z, e.tp⟩⟩⟩⟩

/-- The even coordinates of an arbitrary element. -/
def evenPart (x : C4 S) : Ev S :=
  ⟨x.fst.fst.fst.fst, ⟨x.fst.fst.snd.snd, x.fst.snd.fst.snd, x.fst.snd.snd.fst, x.snd.fst.fst.snd,
    x.snd.fst.snd.fst, x.snd.snd.fst.fst⟩, x.snd.snd.snd.snd⟩

def dblEv [Add S] (e : Ev S) : Ev S :=
  ⟨e.sc + e.sc, ⟨e.bv.b12 + e.bv.b12, e.bv.b13 + e.bv.b13, e.bv.b23 + e.bv.b23, e.bv.b14 + e.bv.b14,
    e.bv.b24 + e.bv.b24, e.bv.b34 + e.bv.b34⟩, e.tp + e.tp⟩

theorem evenPart_evenOf (z : S) (e : Ev S) : evenPart (evenOf z e) = e := rfl

end EvGen

theorem c_hat_add : checkC (LPs.hat (LPs.add sX sY)) (LPs.add (LPs.hat sX) (LPs.hat sY)) = true := by decide +kernel
theorem c_hat_neg : checkC (LPs.hat (LPs.neg sX)) (LPs.neg (LPs.hat sX)) = true := by decide +kernel
theorem c_hat_scal : checkC (LPs.hat (LPs.scal sS)) (LPs.scal sS) = true := by decide +kernel
theorem c_hat_split : checkC (LPs.add sX (LPs.hat sX)) (evenOf PE.zero (dblEv (evenPart sX))) = true := by
  decide +kernel
theorem c_hat_even : checkC (LPs.hat (evenOf PE.zero (evenPart sX))) (evenOf PE.zero (evenPart sX)) = true := by
  decide +kernel

section EvLaws
variable {K : Type} [CRing K] (d1 d2 d3 d4 : K)

theorem hat_add (x y : C4 K) :
    (clK d1 d2 d3 d4).hat ((clK d1 d2 d3 d4).add x y) =
      (clK d1 d2 d3 d4).add ((clK d1 d2 d3 d4).hat x) ((clK d1 d2 d3 d4).hat y) := by
  have h := eqC_of_check (valS x y y d1 d2 d3 d4 𝟘) c_hat_add
  rw [evC_hatD, evC_addD, evC_addD, evC_hatD, evC_hatD, evS_x, evS_y, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem hat_neg (x : C4 K) :
    (clK d1 d2 d3 d4).hat ((clK d1 d2 d3 d4).neg x) = (clK d1 d2 d3 d4).neg ((clK d1 d2 d3 d4).hat x) := by
  have h := eqC_of_check (valS x x x d1 d2 d3 d4 𝟘) c_hat_neg
  rw [evC_hatD, evC_negD, evC_negD, evC_hatD, evS_x, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem hat_scal (s : K) : (clK d1 d2 d3 d4).hat ((clK d1 d2 d3 d4).scal s) = (clK d1 d2 d3 d4).scal s := by
  have h := eqC_of_check (valS (evenOf 𝟘 ⟨𝟘, zeroB 𝟘, 𝟘⟩) (evenOf 𝟘 ⟨𝟘, zeroB 𝟘, 𝟘⟩) (evenOf 𝟘 ⟨𝟘, zeroB 𝟘, 𝟘⟩)
    d1 d2 d3 d4 s) c_hat_scal
  rw [evC_hatD, evC_scalD, evS_s, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem hat_split (x : C4 K) :
    (clK d1 d2 d3 d4).add x ((clK d1 d2 d3 d4).hat x) = evenOf 𝟘 (dblEv (evenPart x)) := by
  have h := eqC_of_check (valS x x x d1 d2 d3 d4 𝟘) c_hat_split
  rw [evC_addD, evC_hatD, evS_x, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem hat_evenOf (e : Ev K) : (clK d1 d2 d3 d4).hat (evenOf 𝟘 e) = evenOf 𝟘 e := by
  have h := eqC_of_check (valS (evenOf 𝟘 e) (evenOf 𝟘 e) (evenOf 𝟘 e) d1 d2 d3 d4 𝟘) c_hat_even
  rw [evC_hatD, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

end EvLaws

/-- **The even part** of the shell Clifford model: fixed points of the parity involution. -/
def IsEven (x : C4 QStar) : Prop := LS.hat x = x

theorem isEven_zero : IsEven LS.zero := by
  have h := hat_scal (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) 𝟘
  exact h
theorem isEven_scal (s : QStar) : IsEven (LS.scal s) := hat_scal _ _ _ _ s
theorem isEven_one : IsEven LS.one := hat_scal _ _ _ _ 𝟙
theorem isEven_add {x y : C4 QStar} (hx : IsEven x) (hy : IsEven y) : IsEven (LS.add x y) := by
  unfold IsEven at *
  rw [hat_add, hx, hy]
theorem isEven_neg {x : C4 QStar} (hx : IsEven x) : IsEven (LS.neg x) := by
  unfold IsEven at *
  rw [hat_neg, hx]
theorem isEven_mul {x y : C4 QStar} (hx : IsEven x) (hy : IsEven y) : IsEven (LS.mul x y) := by
  unfold IsEven at *
  rw [hat_cmul, hx, hy]
theorem isEven_smul (s : QStar) {x : C4 QStar} (hx : IsEven x) : IsEven (LS.mul (LS.scal s) x) :=
  isEven_mul (isEven_scal s) hx
theorem isEven_evenOf (e : Ev QStar) : IsEven (evenOf 𝟘 e) := hat_evenOf _ _ _ _ e

theorem two_ne' : (𝟙 + 𝟙 : QStar) ≠ 𝟘 := ne_of_pos' two_pos'

theorem dbl_zero {a : QStar} (h : a + a = 𝟘) : a = 𝟘 := by
  have e : (𝟙 + 𝟙) * a = 𝟘 := by rw [right_distrib, one_mul, h]
  have e2 := solve_lin two_ne' e
  rw [zero_mul] at e2
  exact e2

/-- **Spanning**: every even element is `evenOf` of its eight even coordinates (the odd ones vanish). -/
theorem even_eq_evenOf {x : C4 QStar} (hx : IsEven x) : x = evenOf 𝟘 (evenPart x) := by
  have h := hat_split (dG1 𝟙 Quat.h2) (dG1 𝟙 Quat.h2) (dG3 Quat.h2) (dG4 𝟙 Quat.h2) x
  unfold IsEven at hx
  rw [hx] at h
  apply C4_ext
  · rfl
  · exact dbl_zero (congrArg (fun z : C4 QStar => z.fst.fst.fst.snd) h)
  · exact dbl_zero (congrArg (fun z : C4 QStar => z.fst.fst.snd.fst) h)
  · rfl
  · exact dbl_zero (congrArg (fun z : C4 QStar => z.fst.snd.fst.fst) h)
  · rfl
  · rfl
  · exact dbl_zero (congrArg (fun z : C4 QStar => z.fst.snd.snd.snd) h)
  · exact dbl_zero (congrArg (fun z : C4 QStar => z.snd.fst.fst.fst) h)
  · rfl
  · rfl
  · exact dbl_zero (congrArg (fun z : C4 QStar => z.snd.fst.snd.snd) h)
  · rfl
  · exact dbl_zero (congrArg (fun z : C4 QStar => z.snd.snd.fst.snd) h)
  · exact dbl_zero (congrArg (fun z : C4 QStar => z.snd.snd.snd.fst) h)
  · rfl

/-- **Uniqueness of even coordinates.** -/
theorem evenOf_injective {e f : Ev QStar} (h : evenOf 𝟘 e = evenOf 𝟘 f) : e = f := by
  rw [← evenPart_evenOf 𝟘 e, ← evenPart_evenOf 𝟘 f, h]

/-- **The even part is exactly the image of `evenOf`** (an eight-coordinate carrier). -/
theorem isEven_iff (x : C4 QStar) : IsEven x ↔ ∃ e : Ev QStar, x = evenOf 𝟘 e :=
  ⟨fun hx => ⟨evenPart x, even_eq_evenOf hx⟩, fun ⟨e, he⟩ => he ▸ isEven_evenOf e⟩

/-- The eight explicit basis elements: `1`, the six `gᵢ gⱼ`, and `g₁ g₂ g₃ g₄`. -/
def evBasis1 : C4 QStar := evenOf 𝟘 ⟨𝟙, zeroB 𝟘, 𝟘⟩
def evBasisTop : C4 QStar := evenOf 𝟘 ⟨𝟘, zeroB 𝟘, 𝟙⟩

theorem evBasis1_eq : evBasis1 = LS.one := rfl
theorem evBasisTop_eq : evBasisTop = topG 𝟘 𝟙 := rfl
theorem evBasis_g12 : LS.mul (gen1 𝟘 𝟙) (gen2 𝟘 𝟙) = evenOf 𝟘 ⟨𝟘, ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩, 𝟘⟩ := gen_mul_gen_12 _ _ _ _
theorem evBasis_g13 : LS.mul (gen1 𝟘 𝟙) (gen3 𝟘 𝟙) = evenOf 𝟘 ⟨𝟘, ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩, 𝟘⟩ := gen_mul_gen_13 _ _ _ _
theorem evBasis_g23 : LS.mul (gen2 𝟘 𝟙) (gen3 𝟘 𝟙) = evenOf 𝟘 ⟨𝟘, ⟨𝟘, 𝟘, 𝟙, 𝟘, 𝟘, 𝟘⟩, 𝟘⟩ := gen_mul_gen_23 _ _ _ _
theorem evBasis_g14 : LS.mul (gen1 𝟘 𝟙) (gen4 𝟘 𝟙) = evenOf 𝟘 ⟨𝟘, ⟨𝟘, 𝟘, 𝟘, 𝟙, 𝟘, 𝟘⟩, 𝟘⟩ := gen_mul_gen_14 _ _ _ _
theorem evBasis_g24 : LS.mul (gen2 𝟘 𝟙) (gen4 𝟘 𝟙) = evenOf 𝟘 ⟨𝟘, ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟙, 𝟘⟩, 𝟘⟩ := gen_mul_gen_24 _ _ _ _
theorem evBasis_g34 : LS.mul (gen3 𝟘 𝟙) (gen4 𝟘 𝟙) = evenOf 𝟘 ⟨𝟘, ⟨𝟘, 𝟘, 𝟘, 𝟘, 𝟘, 𝟙⟩, 𝟘⟩ := gen_mul_gen_34 _ _ _ _


/-! ## Coordinates of the forward map, the explicit inverse, bijectivity -/

section Coord
variable {S : Type} [Add S] [Mul S] [Neg S]

/-- Even coordinates of `fwdG` for `I = p g₁g₂`, `J = q (g₁g₃ + g₂g₃)`, `W = r g₁g₂g₃g₄` (with `d₂` and
`d₁` the first two parameters). -/
def fwdCoordG (p q r d1 d2 d3 : S) (a : HQ S) : Ev S :=
  ⟨a.c0.re,
   ⟨p * a.c1.re,
    q * a.c2.re + (p * q * d2) * a.c3.re,
    q * a.c2.re + (-(p * q * d1)) * a.c3.re,
    (-(q * r * (d2 * d3))) * a.c2.im + (p * q * r * (d1 * d2 * d3)) * a.c3.im,
    (q * r * (d1 * d3)) * a.c2.im + (p * q * r * (d1 * d2 * d3)) * a.c3.im,
    (-(p * r * (d1 * d2))) * a.c1.im⟩,
   r * a.c0.im⟩

end Coord

theorem c_fwd_coord : checkC (fwdG LH sI sJ sW sHa) (evenOf PE.zero (fwdCoordG hp hq hr hd1 hd2 hd3 sHa)) = true := by
  decide +kernel


def h8c : PE := tq * tt2

theorem c_k13 : polyCheck (tt2 * tt2 * dG1 PE.one tq) (tt2 * (h8c * h8c)) = true := by decide +kernel
theorem c_k23 : polyCheck (-(tt2 * tt2 * dG1 PE.one tq)) (-(tt2 * (h8c * h8c))) = true := by decide +kernel
theorem c_k14a : polyCheck (-(tt2 * -(tt2 * (tt2 * tt2)) * (dG1 PE.one tq * dG3 tq)))
    (tt2 * (h8c * h8c * h8c * h8c)) = true := by decide +kernel
theorem c_k24a : polyCheck (tt2 * -(tt2 * (tt2 * tt2)) * (dG1 PE.one tq * dG3 tq))
    (-(tt2 * (h8c * h8c * h8c * h8c))) = true := by decide +kernel
theorem c_k14b : polyCheck (tt2 * tt2 * -(tt2 * (tt2 * tt2)) * (dG1 PE.one tq * dG1 PE.one tq * dG3 tq))
    (-(tt2 * (h8c * h8c * h8c * h8c * h8c * h8c))) = true := by decide +kernel
theorem c_k34 : polyCheck (-(tt2 * -(tt2 * (tt2 * tt2)) * (dG1 PE.one tq * dG1 PE.one tq)))
    (tt2 * tt2 * (h8c * h8c * h8c * h8c)) = true := by decide +kernel

def valh : TreeN → QStar := lookup [Quat.h2]

theorem k13 : (𝟙 + 𝟙) * (𝟙 + 𝟙) * dS1 = (𝟙 + 𝟙 : QStar) := by
  have e : (𝟙 + 𝟙) * (𝟙 + 𝟙) * dS1 = (𝟙 + 𝟙) * ((Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙))) :=
    polyCheck_sound valh c_k13
  rw [e, Quat.h2_two, mul_one, mul_one]
theorem k23 : -((𝟙 + 𝟙) * (𝟙 + 𝟙) * dS1) = -(𝟙 + 𝟙 : QStar) := by rw [k13]
theorem k14a : -((𝟙 + 𝟙) * -eight * (dS1 * dS3)) = (𝟙 + 𝟙 : QStar) := by
  have e : -((𝟙 + 𝟙) * -eight * (dS1 * dS3)) = (𝟙 + 𝟙) * ((Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) *
      (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙))) := polyCheck_sound valh c_k14a
  rw [e, Quat.h2_two, mul_one, mul_one, mul_one, mul_one]
theorem k24a : (𝟙 + 𝟙) * -eight * (dS1 * dS3) = -(𝟙 + 𝟙 : QStar) := by
  have e : (𝟙 + 𝟙) * -eight * (dS1 * dS3) = -((𝟙 + 𝟙) * ((Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) *
      (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)))) := polyCheck_sound valh c_k24a
  rw [e, Quat.h2_two, mul_one, mul_one, mul_one, mul_one]
theorem k14b : (𝟙 + 𝟙) * (𝟙 + 𝟙) * -eight * (dS1 * dS1 * dS3) = -(𝟙 + 𝟙 : QStar) := by
  have e : (𝟙 + 𝟙) * (𝟙 + 𝟙) * -eight * (dS1 * dS1 * dS3) = -((𝟙 + 𝟙) * ((Quat.h2 * (𝟙 + 𝟙)) *
      (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) *
      (Quat.h2 * (𝟙 + 𝟙)))) := polyCheck_sound valh c_k14b
  rw [e, Quat.h2_two, mul_one, mul_one, mul_one, mul_one, mul_one, mul_one]
theorem k34 : -((𝟙 + 𝟙) * -eight * (dS1 * dS1)) = (𝟙 + 𝟙) * (𝟙 + 𝟙 : QStar) := by
  have e : -((𝟙 + 𝟙) * -eight * (dS1 * dS1)) = (𝟙 + 𝟙) * (𝟙 + 𝟙) * ((Quat.h2 * (𝟙 + 𝟙)) *
      (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙))) := polyCheck_sound valh c_k34
  rw [e, Quat.h2_two, mul_one, mul_one, mul_one, mul_one]

/-- **Explicit even coordinates of `fwdS`**: with `t = 2`,
`c₀ + c₁ I + c₂ J + c₃ IJ ↦ (c₀ʳ; t c₁ʳ, t c₂ʳ + t c₃ʳ, t c₂ʳ − t c₃ʳ, t c₂ⁱ − t c₃ⁱ, −t c₂ⁱ − t c₃ⁱ, 4 c₁ⁱ; −8 c₀ⁱ)`. -/
def evS (a : HW) : Ev QStar :=
  ⟨a.c0.re,
   ⟨(𝟙 + 𝟙) * a.c1.re,
    (𝟙 + 𝟙) * a.c2.re + (𝟙 + 𝟙) * a.c3.re,
    (𝟙 + 𝟙) * a.c2.re + -(𝟙 + 𝟙) * a.c3.re,
    (𝟙 + 𝟙) * a.c2.im + -(𝟙 + 𝟙) * a.c3.im,
    -(𝟙 + 𝟙) * a.c2.im + -(𝟙 + 𝟙) * a.c3.im,
    (𝟙 + 𝟙) * (𝟙 + 𝟙) * a.c1.im⟩,
   -eight * a.c0.im⟩

theorem fwdCoord_shell (a : HW) : fwdCoordG (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 a = evS a := by
  unfold fwdCoordG
  rw [k23, k13, k14a, k24a, k14b, k34]
  rfl

theorem fwdS_coords (a : HW) : fwdS a = evenOf 𝟘 (evS a) := by
  have h := eqC_of_check (valH a a (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) c_fwd_coord
  rw [evC_fwdH] at h
  have r1 : evC (valH a a (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) (evenOf PE.zero (fwdCoordG hp hq hr hd1 hd2 hd3 sHa)) =
      evenOf 𝟘 (fwdCoordG (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 a) := rfl
  have r2 : hd1.eval (valH a a (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = dS1 := rfl
  have r3 : hd2.eval (valH a a (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = dS1 := rfl
  have r4 : hd3.eval (valH a a (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = dS3 := rfl
  have r5 : hd4.eval (valH a a (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) = dS4 := rfl
  have rI : evC (valH a a (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) sI = IS := rfl
  have rJ : evC (valH a a (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) sJ = JS := rfl
  have rW : evC (valH a a (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) sW = omegaS := rfl
  have ra : evH (valH a a (𝟙 + 𝟙) (𝟙 + 𝟙) (-eight) dS1 dS1 dS3 dS4) sHa = a := rfl
  rw [r1, r2, r3, r4, r5, rI, rJ, rW, ra, fwdCoord_shell] at h
  have t1 : fwdS a = fwdG (clK dS1 dS1 dS3 dS4) IS JS omegaS a := rfl
  rw [t1]
  exact h

/-- `1/4` and `1/8`. -/
def h4 : QStar := Quat.h2 * Quat.h2
def h8 : QStar := Quat.h2 * Quat.h2 * Quat.h2

/-- **The explicit inverse** on even coordinates. -/
def invS (e : Ev QStar) : HW :=
  ⟨⟨e.sc, -(e.tp * h8)⟩, ⟨e.bv.b12 * Quat.h2, e.bv.b34 * h4⟩,
   ⟨(e.bv.b13 + e.bv.b23) * h4, (e.bv.b14 + -e.bv.b24) * h4⟩,
   ⟨(e.bv.b13 + -e.bv.b23) * h4, -((e.bv.b14 + e.bv.b24) * h4)⟩⟩

theorem ev_ext {e f : Ev QStar} (h0 : e.sc = f.sc) (hb : e.bv = f.bv) (ht : e.tp = f.tp) : e = f := by
  cases e
  cases f
  cases h0
  cases hb
  cases ht
  rfl

theorem kp_ext {x y : KP QStar} (h1 : x.re = y.re) (h2 : x.im = y.im) : x = y := by
  cases x
  cases y
  cases h1
  cases h2
  rfl

theorem hq_ext {a b : HW} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) : a = b := by
  cases a
  cases b
  cases h0
  cases h1
  cases h2
  cases h3
  rfl

def u1 : PE := vv i1
def u2 : PE := vv i2

theorem c_i1 : polyCheck (tt2 * (u1 * tq)) (u1 * h8c) = true := by decide +kernel
theorem c_i2 : polyCheck (tt2 * ((u1 + u2) * (tq * tq)) + tt2 * ((u1 + -u2) * (tq * tq))) (u1 * (h8c * h8c)) = true := by
  decide +kernel
theorem c_i3 : polyCheck (tt2 * ((u1 + u2) * (tq * tq)) + -tt2 * ((u1 + -u2) * (tq * tq))) (u2 * (h8c * h8c)) = true := by
  decide +kernel
theorem c_i4 : polyCheck (tt2 * ((u1 + -u2) * (tq * tq)) + -tt2 * -((u1 + u2) * (tq * tq))) (u1 * (h8c * h8c)) = true := by
  decide +kernel
theorem c_i5 : polyCheck (-tt2 * ((u1 + -u2) * (tq * tq)) + -tt2 * -((u1 + u2) * (tq * tq))) (u2 * (h8c * h8c)) = true := by
  decide +kernel
theorem c_i6 : polyCheck (tt2 * tt2 * (u1 * (tq * tq))) (u1 * (h8c * h8c)) = true := by decide +kernel
theorem c_i7 : polyCheck (-(tt2 * (tt2 * tt2)) * -(u1 * (tq * tq * tq))) (u1 * (h8c * h8c * h8c)) = true := by
  decide +kernel

def valu (x y : QStar) : TreeN → QStar := lookup [Quat.h2, x, y]

theorem fin1 (x : QStar) : x * (Quat.h2 * (𝟙 + 𝟙)) = x := by rw [Quat.h2_two, mul_one]
theorem fin2 (x : QStar) : x * ((Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙))) = x := by
  rw [Quat.h2_two, mul_one, mul_one]
theorem fin3 (x : QStar) : x * ((Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙))) = x := by
  rw [Quat.h2_two, mul_one, mul_one, mul_one]

/-- `evS ∘ invS = id`. -/
theorem evS_invS (e : Ev QStar) : evS (invS e) = e := by
  apply ev_ext
  · rfl
  · apply biv_ext
    · exact (polyCheck_sound (valu e.bv.b12 𝟘) c_i1).trans (fin1 _)
    · exact (polyCheck_sound (valu e.bv.b13 e.bv.b23) c_i2).trans (fin2 _)
    · exact (polyCheck_sound (valu e.bv.b13 e.bv.b23) c_i3).trans (fin2 _)
    · exact (polyCheck_sound (valu e.bv.b14 e.bv.b24) c_i4).trans (fin2 _)
    · exact (polyCheck_sound (valu e.bv.b14 e.bv.b24) c_i5).trans (fin2 _)
    · exact (polyCheck_sound (valu e.bv.b34 𝟘) c_i6).trans (fin2 _)
  · exact (polyCheck_sound (valu e.tp 𝟘) c_i7).trans (fin3 _)

theorem c_j1 : polyCheck (-((-(tt2 * (tt2 * tt2)) * u1) * (tq * tq * tq))) (u1 * (h8c * h8c * h8c)) = true := by
  decide +kernel
theorem c_j2 : polyCheck ((tt2 * u1) * tq) (u1 * h8c) = true := by decide +kernel
theorem c_j3 : polyCheck ((tt2 * tt2 * u1) * (tq * tq)) (u1 * (h8c * h8c)) = true := by decide +kernel
theorem c_j4 : polyCheck (((tt2 * u1 + tt2 * u2) + (tt2 * u1 + -tt2 * u2)) * (tq * tq)) (u1 * (h8c * h8c)) = true := by
  decide +kernel
theorem c_j5 : polyCheck (((tt2 * u1 + -tt2 * u2) + -(-tt2 * u1 + -tt2 * u2)) * (tq * tq)) (u1 * (h8c * h8c)) = true := by
  decide +kernel
theorem c_j6 : polyCheck (((tt2 * u1 + tt2 * u2) + -(tt2 * u1 + -tt2 * u2)) * (tq * tq)) (u2 * (h8c * h8c)) = true := by
  decide +kernel
theorem c_j7 : polyCheck (-(((tt2 * u1 + -tt2 * u2) + (-tt2 * u1 + -tt2 * u2)) * (tq * tq))) (u2 * (h8c * h8c)) = true := by
  decide +kernel

/-- `invS ∘ evS = id`. -/
theorem invS_evS (a : HW) : invS (evS a) = a := by
  apply hq_ext
  · exact kp_ext rfl ((polyCheck_sound (valu a.c0.im 𝟘) c_j1).trans (fin3 _))
  · exact kp_ext ((polyCheck_sound (valu a.c1.re 𝟘) c_j2).trans (fin1 _))
      ((polyCheck_sound (valu a.c1.im 𝟘) c_j3).trans (fin2 _))
  · exact kp_ext ((polyCheck_sound (valu a.c2.re a.c3.re) c_j4).trans (fin2 _))
      ((polyCheck_sound (valu a.c2.im a.c3.im) c_j5).trans (fin2 _))
  · exact kp_ext ((polyCheck_sound (valu a.c2.re a.c3.re) c_j6).trans (fin2 _))
      ((polyCheck_sound (valu a.c2.im a.c3.im) c_j7).trans (fin2 _))

/-- The inverse map on the even part. -/
def invH (x : C4 QStar) : HW := invS (evenPart x)

theorem fwdS_even (a : HW) : IsEven (fwdS a) := by
  rw [fwdS_coords]
  exact isEven_evenOf _

theorem invH_fwdS (a : HW) : invH (fwdS a) = a := by
  unfold invH
  rw [fwdS_coords, evenPart_evenOf, invS_evS]

theorem fwdS_invH {x : C4 QStar} (hx : IsEven x) : fwdS (invH x) = x := by
  unfold invH
  rw [fwdS_coords, evS_invS]
  exact (even_eq_evenOf hx).symm

theorem fwdS_injective {a b : HW} (h : fwdS a = fwdS b) : a = b := by
  rw [← invH_fwdS a, ← invH_fwdS b, h]

/-! ## Linearity, unit, `Kω`-scaling and the quaternion relations -/

section GenOps2
variable {S : Type} [Add S] [Mul S] [Neg S]

def haddG (a b : HQ S) : HQ S := ⟨kaddG a.c0 b.c0, kaddG a.c1 b.c1, kaddG a.c2 b.c2, kaddG a.c3 b.c3⟩
/-- Scaling by an element of the quadratic extension (componentwise product). -/
def hsmulG (g : S) (k : KP S) (a : HQ S) : HQ S :=
  ⟨kmulG g k a.c0, kmulG g k a.c1, kmulG g k a.c2, kmulG g k a.c3⟩
def honeG (z o : S) : HQ S := ⟨⟨o, z⟩, ⟨z, z⟩, ⟨z, z⟩, ⟨z, z⟩⟩
def hIG (z o : S) : HQ S := ⟨⟨z, z⟩, ⟨o, z⟩, ⟨z, z⟩, ⟨z, z⟩⟩
def hJG (z o : S) : HQ S := ⟨⟨z, z⟩, ⟨z, z⟩, ⟨o, z⟩, ⟨z, z⟩⟩
def hKG (z o : S) : HQ S := ⟨⟨z, z⟩, ⟨z, z⟩, ⟨z, z⟩, ⟨o, z⟩⟩

end GenOps2

def sk : KP PE := ⟨vv ix23, vv ix24⟩

theorem c_fwd_add : checkC (LH.add (fwdG LH sI sJ sW sHa) (fwdG LH sI sJ sW sHb))
    (fwdG LH sI sJ sW (haddG sHa sHb)) = true := by decide +kernel
theorem c_fwd_one : checkC (fwdG LH sI sJ sW (honeG PE.zero PE.one)) LH.one = true := by decide +kernel
theorem c_fwd_I : checkC (fwdG LH sI sJ sW (hIG PE.zero PE.one)) sI = true := by decide +kernel
theorem c_fwd_J : checkC (fwdG LH sI sJ sW (hJG PE.zero PE.one)) sJ = true := by decide +kernel
theorem c_fwd_K : checkC (fwdG LH sI sJ sW (hKG PE.zero PE.one)) (LH.mul sI sJ) = true := by decide +kernel
theorem c_fwd_smul : checkC (LH.mul (zKG LH sW sk) (fwdG LH sI sJ sW sHa))
    (fwdG LH sI sJ sW (hsmulG sGa sk sHa)) = true := by decide +kernel
theorem c_II : checkC (LH.mul sI sI) (LH.scal sAl) = true := by decide +kernel
theorem c_JJ : checkC (LH.mul sJ sJ) (LH.scal sBe) = true := by decide +kernel
theorem c_IJ : checkC (LH.add (LH.mul sI sJ) (LH.mul sJ sI)) LH.zero = true := by decide +kernel
theorem c_WW : checkC (LH.mul sW sW) (LH.scal sGa) = true := by decide +kernel

/-- The shell valuation (data `a`, `b`, `k`; parameters `p = q = 2`, `r = −8`, `d = (1/2, 1/2, 1/4, 5/4)`). -/
def valK (a b : HW) (k : KW) : TreeN → QStar :=
  lookup [a.c0.re, a.c0.im, a.c1.re, a.c1.im, a.c2.re, a.c2.im, a.c3.re, a.c3.im,
    b.c0.re, b.c0.im, b.c1.re, b.c1.im, b.c2.re, b.c2.im, b.c3.re, b.c3.im, 𝟙 + 𝟙, 𝟙 + 𝟙, -eight,
    dS1, dS1, dS3, dS4, k.re, k.im]

theorem isHom_shell (a b : HW) (k : KW) : IsHom (valK a b k) LH LS (evC (valK a b k)) :=
  isHom_cl4 (valK a b k) hd1 hd2 hd3 hd4

theorem evK_I (a b : HW) (k : KW) : evC (valK a b k) sI = IS := rfl
theorem evK_J (a b : HW) (k : KW) : evC (valK a b k) sJ = JS := rfl
theorem evK_W (a b : HW) (k : KW) : evC (valK a b k) sW = omegaS := rfl
theorem evK_a (a b : HW) (k : KW) : evH (valK a b k) sHa = a := rfl
theorem evK_b (a b : HW) (k : KW) : evH (valK a b k) sHb = b := rfl
theorem evK_al (a b : HW) (k : KW) : sAl.eval (valK a b k) = -𝟙 := shell_alpha
theorem evK_be (a b : HW) (k : KW) : sBe.eval (valK a b k) = -𝟙 := shell_beta
theorem evK_ga (a b : HW) (k : KW) : sGa.eval (valK a b k) = fiveQ := shell_gamma

theorem evK_fwd (a b : HW) (k : KW) (x : HQ PE) :
    evC (valK a b k) (fwdG LH sI sJ sW x) = fwdS (evH (valK a b k) x) := by
  rw [fwdG_hom (isHom_shell a b k), evK_I, evK_J, evK_W]
  rfl

/-- The zero of `HW` and the Hamilton unit and units `I`, `J`, `K = IJ`. -/
def hzeroW : HW := ⟨⟨𝟘, 𝟘⟩, ⟨𝟘, 𝟘⟩, ⟨𝟘, 𝟘⟩, ⟨𝟘, 𝟘⟩⟩
def honeW : HW := honeG 𝟘 𝟙
def hIW : HW := hIG 𝟘 𝟙
def hJW : HW := hJG 𝟘 𝟙
def hKW : HW := hKG 𝟘 𝟙
def haddW (a b : HW) : HW := haddG a b
/-- `Kω`-scalar multiplication on `HW`. -/
def hsmulW (k : KW) (a : HW) : HW := hsmulG fiveQ k a

/-- **The embedding of `Kω`** into the Clifford model: `k ↦ k.re + k.im ω` (the Task-34 `zom`). -/
def kemb (k : KW) : C4 QStar := zom k.re k.im

theorem kemb_eq (k : KW) : kemb k = zKG LS omegaS k := rfl

/-- **Additivity** of the forward map. -/
theorem fwdS_add (a b : HW) : fwdS (haddW a b) = LS.add (fwdS a) (fwdS b) := by
  have h := eqC_of_check (valK a b hzeroW.c0) c_fwd_add
  rw [(isHom_shell a b hzeroW.c0).add, evK_fwd, evK_fwd, evK_fwd, evK_a, evK_b] at h
  have e : evH (valK a b hzeroW.c0) (haddG sHa sHb) = haddW a b := rfl
  rw [e] at h
  exact h.symm

/-- **Unitality.** -/
theorem fwdS_one : fwdS honeW = LS.one := by
  have h := eqC_of_check (valK hzeroW hzeroW hzeroW.c0) c_fwd_one
  rw [evK_fwd, (isHom_shell hzeroW hzeroW hzeroW.c0).one] at h
  exact h

theorem fwdS_I : fwdS hIW = IS := by
  have h := eqC_of_check (valK hzeroW hzeroW hzeroW.c0) c_fwd_I
  rw [evK_fwd] at h
  exact h

theorem fwdS_J : fwdS hJW = JS := by
  have h := eqC_of_check (valK hzeroW hzeroW hzeroW.c0) c_fwd_J
  rw [evK_fwd] at h
  exact h

theorem fwdS_K : fwdS hKW = LS.mul IS JS := by
  have h := eqC_of_check (valK hzeroW hzeroW hzeroW.c0) c_fwd_K
  rw [evK_fwd, (isHom_shell hzeroW hzeroW hzeroW.c0).mul] at h
  exact h

/-- **`Kω`-linearity**: `fwdS (k · a) = (k.re + k.im ω) · fwdS a`. -/
theorem fwdS_smul (k : KW) (a : HW) : fwdS (hsmulW k a) = LS.mul (kemb k) (fwdS a) := by
  have h := eqC_of_check (valK a a k) c_fwd_smul
  rw [(isHom_shell a a k).mul, evK_fwd, evK_fwd] at h
  have e : evC (valK a a k) (zKG LH sW sk) = kemb k := by
    unfold zKG
    rw [(isHom_shell a a k).add, (isHom_shell a a k).mul, (isHom_shell a a k).scal,
      (isHom_shell a a k).scal, evK_W]
    rfl
  have e2 : evH (valK a a k) (hsmulG sGa sk sHa) = hsmulW k a := by
    show hsmulG (sGa.eval (valK a a k)) k a = hsmulG fiveQ k a
    rw [evK_ga]
  rw [e, e2, evK_a] at h
  exact h.symm

/-- **Hamilton relations in the even Clifford algebra**: `I² = −1`. -/
theorem IS_sq : LS.mul IS IS = LS.scal (-𝟙) := by
  have h := eqC_of_check (valK hzeroW hzeroW hzeroW.c0) c_II
  rw [(isHom_shell hzeroW hzeroW hzeroW.c0).mul, (isHom_shell hzeroW hzeroW hzeroW.c0).scal, evK_I,
    evK_al] at h
  exact h

/-- `J² = −1`. -/
theorem JS_sq : LS.mul JS JS = LS.scal (-𝟙) := by
  have h := eqC_of_check (valK hzeroW hzeroW hzeroW.c0) c_JJ
  rw [(isHom_shell hzeroW hzeroW hzeroW.c0).mul, (isHom_shell hzeroW hzeroW hzeroW.c0).scal, evK_J,
    evK_be] at h
  exact h

/-- `IJ + JI = 0`. -/
theorem IS_JS_anti : LS.add (LS.mul IS JS) (LS.mul JS IS) = LS.zero := by
  have h := eqC_of_check (valK hzeroW hzeroW hzeroW.c0) c_IJ
  rw [(isHom_shell hzeroW hzeroW hzeroW.c0).add, (isHom_shell hzeroW hzeroW hzeroW.c0).mul,
    (isHom_shell hzeroW hzeroW hzeroW.c0).mul, (isHom_shell hzeroW hzeroW hzeroW.c0).zero, evK_I, evK_J] at h
  exact h

theorem IS_even : IsEven IS := by
  rw [← fwdS_I]
  exact fwdS_even _

theorem JS_even : IsEven JS := by
  rw [← fwdS_J]
  exact fwdS_even _

/-! ## The quadratic field `Kω`, its embedding, and the even center -/

def kaddW (x y : KW) : KW := kaddG x y
def knegW (x : KW) : KW := knegG x
def kmulW (x y : KW) : KW := kmulG fiveQ x y
def kzeroW : KW := ⟨𝟘, 𝟘⟩
def koneW : KW := ⟨𝟙, 𝟘⟩
/-- The explicit inverse `(a − b ω) / (a² − 5 b²)`. -/
def kinvW (x : KW) : KW := ⟨x.re * inv (norm5 x.re x.im), -x.im * inv (norm5 x.re x.im)⟩

def checkK (x y : KP PE) : Bool := polyCheck x.re y.re && polyCheck x.im y.im

theorem eqK_of_check (ρ : TreeN → QStar) {x y : KP PE} (h : checkK x y = true) : evK ρ x = evK ρ y := by
  unfold checkK at h
  cases h1 : polyCheck x.re y.re <;> cases h2 : polyCheck x.im y.im <;> rw [h1, h2] at h
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact kp_ext (polyCheck_sound ρ h1) (polyCheck_sound ρ h2)

def kx : KP PE := ⟨vv i0, vv i1⟩
def ky : KP PE := ⟨vv i2, vv i3⟩
def kz : KP PE := ⟨vv i4, vv i5⟩
def kf : PE := vv i6

def valKW (x y z : KW) : TreeN → QStar := lookup [x.re, x.im, y.re, y.im, z.re, z.im, fiveQ]

theorem c_kmul_comm : checkK (kmulG kf kx ky) (kmulG kf ky kx) = true := by decide +kernel
theorem c_kmul_assoc : checkK (kmulG kf (kmulG kf kx ky) kz) (kmulG kf kx (kmulG kf ky kz)) = true := by decide +kernel
theorem c_kmul_add : checkK (kmulG kf kx (kaddG ky kz)) (kaddG (kmulG kf kx ky) (kmulG kf kx kz)) = true := by
  decide +kernel
theorem c_kone_mul : checkK (kmulG kf ⟨PE.one, PE.zero⟩ kx) kx = true := by decide +kernel
theorem c_kadd_comm : checkK (kaddG kx ky) (kaddG ky kx) = true := by decide +kernel
theorem c_kadd_assoc : checkK (kaddG (kaddG kx ky) kz) (kaddG kx (kaddG ky kz)) = true := by decide +kernel
theorem c_kzero_add : checkK (kaddG ⟨PE.zero, PE.zero⟩ kx) kx = true := by decide +kernel
theorem c_kadd_neg : checkK (kaddG kx (knegG kx)) ⟨PE.zero, PE.zero⟩ = true := by decide +kernel

/-- **`Kω` is a field**: commutative ring laws … -/
theorem kmulW_comm (x y : KW) : kmulW x y = kmulW y x := eqK_of_check (valKW x y x) c_kmul_comm
theorem kmulW_assoc (x y z : KW) : kmulW (kmulW x y) z = kmulW x (kmulW y z) :=
  eqK_of_check (valKW x y z) c_kmul_assoc
theorem kmulW_add (x y z : KW) : kmulW x (kaddW y z) = kaddW (kmulW x y) (kmulW x z) :=
  eqK_of_check (valKW x y z) c_kmul_add
theorem koneW_mul (x : KW) : kmulW koneW x = x := eqK_of_check (valKW x x x) c_kone_mul
theorem kaddW_comm (x y : KW) : kaddW x y = kaddW y x := eqK_of_check (valKW x y x) c_kadd_comm
theorem kaddW_assoc (x y z : KW) : kaddW (kaddW x y) z = kaddW x (kaddW y z) :=
  eqK_of_check (valKW x y z) c_kadd_assoc
theorem kzeroW_add (x : KW) : kaddW kzeroW x = x := eqK_of_check (valKW x x x) c_kzero_add
theorem kaddW_neg (x : KW) : kaddW x (knegW x) = kzeroW := eqK_of_check (valKW x x x) c_kadd_neg

/-- … `1 ≠ 0` … -/
theorem koneW_ne_zero : koneW ≠ kzeroW := fun h => zero_ne_one (congrArg KP.re h).symm

/-- … and every nonzero element has the explicit inverse `kinvW` (uses `5` not a square in `QStar`). -/
theorem kmulW_inv {x : KW} (hx : x ≠ kzeroW) : kmulW x (kinvW x) = koneW := by
  have hn : ¬ (x.re = 𝟘 ∧ x.im = 𝟘) := fun ⟨h1, h2⟩ => hx (kp_ext h1 h2)
  have hN := norm5_ne_zero hn
  apply kp_ext
  · show x.re * (x.re * inv (norm5 x.re x.im)) + fiveQ * (x.im * (-x.im * inv (norm5 x.re x.im))) = 𝟙
    rw [id_inv1, mul_inv_cancel' hN]
  · exact id_inv2 x.re x.im _

theorem c_zk_add : checkC (zKG LH sW (kaddG sHa.c0 sk)) (LH.add (zKG LH sW sHa.c0) (zKG LH sW sk)) = true := by
  decide +kernel
theorem c_zk_one : checkC (zKG LH sW ⟨PE.one, PE.zero⟩) LH.one = true := by decide +kernel

theorem evK_zk (a b : HW) (k : KW) (x : KP PE) : evC (valK a b k) (zKG LH sW x) = kemb (evK (valK a b k) x) := by
  unfold zKG
  rw [(isHom_shell a b k).add, (isHom_shell a b k).mul, (isHom_shell a b k).scal,
    (isHom_shell a b k).scal, evK_W]
  rfl

/-- **The embedding `Kω → EvenCliff` is a unital ring homomorphism** … -/
theorem kemb_mul (x y : KW) : kemb (kmulW x y) = LS.mul (kemb x) (kemb y) := (zom_mul _ _ _ _).symm

theorem kemb_add (x y : KW) : kemb (kaddW x y) = LS.add (kemb x) (kemb y) := by
  have h := eqC_of_check (valK ⟨x, x, x, x⟩ hzeroW y) c_zk_add
  rw [evK_zk, (isHom_shell ⟨x, x, x, x⟩ hzeroW y).add, evK_zk, evK_zk] at h
  exact h

theorem kemb_one : kemb koneW = LS.one := by
  have h := eqC_of_check (valK hzeroW hzeroW kzeroW) c_zk_one
  rw [evK_zk, (isHom_shell hzeroW hzeroW kzeroW).one] at h
  exact h

/-- … injective … -/
theorem kemb_injective {x y : KW} (h : kemb x = kemb y) : x = y :=
  kp_ext (zom_injective h).1 (zom_injective h).2

/-- … with values in the even part. -/
theorem kemb_even (k : KW) : IsEven (kemb k) := by
  unfold kemb
  rw [zom_eq]
  exact isEven_evenOf ⟨k.re, zeroB 𝟘, k.im * -eight⟩

/-- Symbolic even element (variables `0..7`). -/
def sEv : Ev PE := ⟨vv i0, ⟨vv i1, vv i2, vv i3, vv i4, vv i5, vv i6⟩, vv i7⟩
/-- Packing even coordinates as data for the valuation. -/
def packE (e : Ev QStar) : HW := ⟨⟨e.sc, e.bv.b12⟩, ⟨e.bv.b13, e.bv.b23⟩, ⟨e.bv.b14, e.bv.b24⟩, ⟨e.bv.b34, e.tp⟩⟩

theorem evK_sEv (e : Ev QStar) (b : HW) (k : KW) : evC (valK (packE e) b k) (evenOf PE.zero sEv) = evenOf 𝟘 e := rfl

theorem c_zk_central : checkC (LH.mul (zKG LH sW sk) (evenOf PE.zero sEv))
    (LH.mul (evenOf PE.zero sEv) (zKG LH sW sk)) = true := by decide +kernel

/-- **Centrality of the embedded field inside the even part.** -/
theorem kemb_central (k : KW) {x : C4 QStar} (hx : IsEven x) : LS.mul (kemb k) x = LS.mul x (kemb k) := by
  have h := eqC_of_check (valK (packE (evenPart x)) hzeroW k) c_zk_central
  rw [(isHom_shell _ _ _).mul, (isHom_shell _ _ _).mul, evK_zk, evK_sEv] at h
  have e : evK (valK (packE (evenPart x)) hzeroW k) sk = k := rfl
  rw [e, ← even_eq_evenOf hx] at h
  exact h

/-- Commutators with `I` and `J` on symbolic even elements. -/
def comIG {S : Type} [Add S] [Mul S] [Neg S] (z p d1 d2 : S) (e : Ev S) : Ev S :=
  ⟨z, ⟨z,
    -((p * d2) * e.bv.b23) + -((p * d2) * e.bv.b23),
    (p * d1) * e.bv.b13 + (p * d1) * e.bv.b13,
    -((p * d2) * e.bv.b24) + -((p * d2) * e.bv.b24),
    (p * d1) * e.bv.b14 + (p * d1) * e.bv.b14,
    z⟩, z⟩

def comJG {S : Type} [Add S] [Mul S] [Neg S] (z q d1 d2 d3 : S) (e : Ev S) : Ev S :=
  ⟨z, ⟨(q * d3) * (e.bv.b23 + -e.bv.b13) + (q * d3) * (e.bv.b23 + -e.bv.b13),
    (q * d2) * e.bv.b12 + (q * d2) * e.bv.b12,
    -((q * d1) * e.bv.b12) + -((q * d1) * e.bv.b12),
    -((q * d3) * e.bv.b34) + -((q * d3) * e.bv.b34),
    -((q * d3) * e.bv.b34) + -((q * d3) * e.bv.b34),
    ((q * d1) * e.bv.b14 + (q * d2) * e.bv.b24) + ((q * d1) * e.bv.b14 + (q * d2) * e.bv.b24)⟩, z⟩

theorem c_comI : checkC (LH.add (LH.mul (evenOf PE.zero sEv) sI) (LH.neg (LH.mul sI (evenOf PE.zero sEv))))
    (evenOf PE.zero (comIG PE.zero hp hd1 hd2 sEv)) = true := by decide +kernel
theorem c_comJ : checkC (LH.add (LH.mul (evenOf PE.zero sEv) sJ) (LH.neg (LH.mul sJ (evenOf PE.zero sEv))))
    (evenOf PE.zero (comJG PE.zero hq hd1 hd2 hd3 sEv)) = true := by decide +kernel
theorem c_add_negself : checkC (LPs.add sX (LPs.neg sX)) LPs.zero = true := by decide +kernel

theorem ls_add_neg (x : C4 QStar) : LS.add x (LS.neg x) = LS.zero := by
  have h := eqC_of_check (valS x x x dS1 dS1 dS3 dS4 𝟘) c_add_negself
  rw [evC_addD, evC_negD, (isHom_cl4 _ _ _ _ _).zero, evS_x, evS_d1, evS_d2, evS_d3, evS_d4] at h
  exact h

theorem posdbl_zero {c n : QStar} (hc : c ≠ 𝟘) (h : c * n + c * n = 𝟘) : n = 𝟘 := by
  have e := solve_lin hc (dbl_zero h)
  rw [zero_mul] at e
  exact e

theorem negdbl_zero {c n : QStar} (hc : c ≠ 𝟘) (h : -(c * n) + -(c * n) = 𝟘) : n = 𝟘 := by
  have e1 := dbl_zero h
  have e2 : c * n = 𝟘 := by rw [← neg_neg (c * n), e1, neg_zero]
  have e := solve_lin hc e2
  rw [zero_mul] at e
  exact e

theorem pd1_ne : (𝟙 + 𝟙) * dS1 ≠ 𝟘 := ne_of_pos' (mul_pos two_pos' (mul_pos (mul_pos h2_pos h2_pos) two_pos'))
theorem pd3_ne : (𝟙 + 𝟙) * dS3 ≠ 𝟘 := ne_of_pos' (mul_pos two_pos' (mul_pos h2_pos h2_pos))

theorem comm_zero_I {e : Ev QStar} (h : LS.mul (evenOf 𝟘 e) IS = LS.mul IS (evenOf 𝟘 e)) :
    e.bv.b13 = 𝟘 ∧ e.bv.b23 = 𝟘 ∧ e.bv.b14 = 𝟘 ∧ e.bv.b24 = 𝟘 := by
  have hc := eqC_of_check (valK (packE e) hzeroW kzeroW) c_comI
  rw [(isHom_shell _ _ _).add, (isHom_shell _ _ _).mul, (isHom_shell _ _ _).neg, (isHom_shell _ _ _).mul,
    evK_sEv, evK_I, h, ls_add_neg] at hc
  have r : evC (valK (packE e) hzeroW kzeroW) (evenOf PE.zero (comIG PE.zero hp hd1 hd2 sEv)) =
      evenOf 𝟘 (comIG 𝟘 (𝟙 + 𝟙) dS1 dS1 e) := rfl
  rw [r] at hc
  have z0 : evenOf 𝟘 ⟨𝟘, zeroB 𝟘, 𝟘⟩ = LS.zero := rfl
  have z := (evenOf_injective (z0.trans hc)).symm
  have z13 := congrArg (fun f : Ev QStar => f.bv.b13) z
  have z23 := congrArg (fun f : Ev QStar => f.bv.b23) z
  have z14 := congrArg (fun f : Ev QStar => f.bv.b14) z
  have z24 := congrArg (fun f : Ev QStar => f.bv.b24) z
  exact ⟨posdbl_zero pd1_ne z23, negdbl_zero pd1_ne z13, posdbl_zero pd1_ne z24, negdbl_zero pd1_ne z14⟩

theorem comm_zero_J {e : Ev QStar} (h : LS.mul (evenOf 𝟘 e) JS = LS.mul JS (evenOf 𝟘 e)) :
    e.bv.b12 = 𝟘 ∧ e.bv.b34 = 𝟘 := by
  have hc := eqC_of_check (valK (packE e) hzeroW kzeroW) c_comJ
  rw [(isHom_shell _ _ _).add, (isHom_shell _ _ _).mul, (isHom_shell _ _ _).neg, (isHom_shell _ _ _).mul,
    evK_sEv, evK_J, h, ls_add_neg] at hc
  have r : evC (valK (packE e) hzeroW kzeroW) (evenOf PE.zero (comJG PE.zero hq hd1 hd2 hd3 sEv)) =
      evenOf 𝟘 (comJG 𝟘 (𝟙 + 𝟙) dS1 dS1 dS3 e) := rfl
  rw [r] at hc
  have z0 : evenOf 𝟘 ⟨𝟘, zeroB 𝟘, 𝟘⟩ = LS.zero := rfl
  have z := (evenOf_injective (z0.trans hc)).symm
  have z13 := congrArg (fun f : Ev QStar => f.bv.b13) z
  have z14 := congrArg (fun f : Ev QStar => f.bv.b14) z
  exact ⟨posdbl_zero pd1_ne z13, negdbl_zero pd3_ne z14⟩

theorem c_top_back : polyCheck (-(u1 * (tq * tq * tq)) * -(tt2 * (tt2 * tt2))) (u1 * (h8c * h8c * h8c)) = true := by
  decide +kernel

/-- **Classification of the even center**: an even element commuting with `I` and `J` lies in the
embedded field `Kω` (explicitly, `x = kemb (x₀, −x₁₂₃₄ / 8)`). -/
theorem even_center_of_comm {x : C4 QStar} (hx : IsEven x) (hI : LS.mul x IS = LS.mul IS x)
    (hJ : LS.mul x JS = LS.mul JS x) : x = kemb ⟨(evenPart x).sc, -((evenPart x).tp * h8)⟩ := by
  have ex := even_eq_evenOf hx
  rw [ex] at hI hJ
  obtain ⟨z13, z23, z14, z24⟩ := comm_zero_I hI
  obtain ⟨z12, z34⟩ := comm_zero_J hJ
  rw [kemb_eq, ← kemb_eq, kemb, zom_eq]
  refine ex.trans ?_
  have et : -((evenPart x).tp * h8) * -eight = (evenPart x).tp :=
    (polyCheck_sound (valu (evenPart x).tp 𝟘) c_top_back).trans (fin3 _)
  rw [et]
  show evenOf 𝟘 (evenPart x) = evenOf 𝟘 ⟨(evenPart x).sc, zeroB 𝟘, (evenPart x).tp⟩
  exact congrArg (evenOf 𝟘) (ev_ext (e := evenPart x) rfl (biv_ext z12 z13 z23 z14 z24 z34) rfl)

/-- **The center of the even Clifford algebra is exactly the embedded field `Kω`.** -/
theorem even_center (x : C4 QStar) (hx : IsEven x) :
    (∀ y, IsEven y → LS.mul x y = LS.mul y x) ↔ ∃ k : KW, x = kemb k := by
  constructor
  · intro h
    exact ⟨_, even_center_of_comm hx (h IS IS_even) (h JS JS_even)⟩
  · intro ⟨k, hk⟩ y hy
    rw [hk]
    exact kemb_central k hy

/-! ## The Hamilton-over-`Kω` isomorphism -/

def hnegG {S : Type} [Neg S] (a : HQ S) : HQ S := ⟨knegG a.c0, knegG a.c1, knegG a.c2, knegG a.c3⟩
def hnegW (a : HW) : HW := hnegG a

theorem c_fwd_neg : checkC (LH.neg (fwdG LH sI sJ sW sHa)) (fwdG LH sI sJ sW (hnegG sHa)) = true := by
  decide +kernel

theorem fwdS_neg (a : HW) : fwdS (hnegW a) = LS.neg (fwdS a) := by
  have h := eqC_of_check (valK a a kzeroW) c_fwd_neg
  rw [(isHom_shell a a kzeroW).neg, evK_fwd, evK_fwd, evK_a] at h
  have e : evH (valK a a kzeroW) (hnegG sHa) = hnegW a := rfl
  rw [e] at h
  exact h.symm

theorem invH_mul {x y : C4 QStar} (hx : IsEven x) (hy : IsEven y) :
    invH (LS.mul x y) = hamW (invH x) (invH y) := by
  rw [← fwdS_invH hx, ← fwdS_invH hy, fwdS_mul, invH_fwdS, invH_fwdS, invH_fwdS]

theorem invH_add {x y : C4 QStar} (hx : IsEven x) (hy : IsEven y) :
    invH (LS.add x y) = haddW (invH x) (invH y) := by
  rw [← fwdS_invH hx, ← fwdS_invH hy, ← fwdS_add, invH_fwdS, invH_fwdS, invH_fwdS]

theorem invH_smul (k : KW) {x : C4 QStar} (hx : IsEven x) :
    invH (LS.mul (kemb k) x) = hsmulW k (invH x) := by
  rw [← fwdS_invH hx, ← fwdS_smul, invH_fwdS, invH_fwdS]

theorem invH_one : invH LS.one = honeW := by
  rw [← fwdS_one, invH_fwdS]

/-- **Main classification (Phase B).**  The even part of the shell Clifford model is isomorphic, as a
unital associative `Kω`-algebra, to Hamilton's quaternion algebra over `Kω = QStar[ω]` (`ω² = 5`):
`fwdS : HW → C4 QStar` lands in the even part, is additive, unital, `Kω`-linear (through the central
embedding `kemb`) and multiplicative, and `invH` is a two-sided inverse on the even part. -/
theorem even_clifford_hamilton :
    (∀ a, IsEven (fwdS a)) ∧
    fwdS honeW = LS.one ∧
    (∀ a b, fwdS (haddW a b) = LS.add (fwdS a) (fwdS b)) ∧
    (∀ k a, fwdS (hsmulW k a) = LS.mul (kemb k) (fwdS a)) ∧
    (∀ a b, fwdS (hamW a b) = LS.mul (fwdS a) (fwdS b)) ∧
    (∀ a, invH (fwdS a) = a) ∧
    (∀ x, IsEven x → fwdS (invH x) = x) :=
  ⟨fwdS_even, fwdS_one, fwdS_add, fwdS_smul, fun a b => (fwdS_mul a b).symm, invH_fwdS,
   fun _ hx => fwdS_invH hx⟩

theorem fwdS_expand (a : HW) : fwdS a = LS.add (LS.add (LS.add (kemb a.c0) (LS.mul (kemb a.c1) IS))
    (LS.mul (kemb a.c2) JS)) (LS.mul (kemb a.c3) (LS.mul IS JS)) := by
  unfold fwdS fwdG zKG kemb zom
  rfl

/-- **Kω-basis `{1, I, J, IJ}`**: every even element is uniquely `c₀ + c₁ I + c₂ J + c₃ IJ` with
`c_k ∈ Kω` (the generators satisfy `I² = J² = −1`, `IJ = −JI`). -/
theorem even_kw_basis (x : C4 QStar) (hx : IsEven x) :
    x = LS.add (LS.add (LS.add (kemb (invH x).c0) (LS.mul (kemb (invH x).c1) IS))
      (LS.mul (kemb (invH x).c2) JS)) (LS.mul (kemb (invH x).c3) (LS.mul IS JS)) ∧
    ∀ a : HW, LS.add (LS.add (LS.add (kemb a.c0) (LS.mul (kemb a.c1) IS)) (LS.mul (kemb a.c2) JS))
      (LS.mul (kemb a.c3) (LS.mul IS JS)) = x → a = invH x :=
  ⟨by rw [← fwdS_expand]; exact (fwdS_invH hx).symm, fun a ha => by
    rw [← fwdS_expand] at ha
    rw [← ha, invH_fwdS]⟩

/-! ### Hamilton's formulas -/

section HamStd
variable {S : Type} [Add S] [Mul S] [Neg S]

/-- The textbook Hamilton product over `K_γ`. -/
def hamStdG (g : S) (a b : HQ S) : HQ S :=
  ⟨kaddG (kaddG (kaddG (kmulG g a.c0 b.c0) (knegG (kmulG g a.c1 b.c1))) (knegG (kmulG g a.c2 b.c2)))
      (knegG (kmulG g a.c3 b.c3)),
   kaddG (kaddG (kaddG (kmulG g a.c0 b.c1) (kmulG g a.c1 b.c0)) (kmulG g a.c2 b.c3)) (knegG (kmulG g a.c3 b.c2)),
   kaddG (kaddG (kaddG (kmulG g a.c0 b.c2) (knegG (kmulG g a.c1 b.c3))) (kmulG g a.c2 b.c0)) (kmulG g a.c3 b.c1),
   kaddG (kaddG (kaddG (kmulG g a.c0 b.c3) (kmulG g a.c1 b.c2)) (knegG (kmulG g a.c2 b.c1))) (kmulG g a.c3 b.c0)⟩

end HamStd

def checkH (a b : HQ PE) : Bool := checkK a.c0 b.c0 && checkK a.c1 b.c1 && checkK a.c2 b.c2 && checkK a.c3 b.c3

theorem eqH_of_check (ρ : TreeN → QStar) {a b : HQ PE} (h : checkH a b = true) : evH ρ a = evH ρ b := by
  unfold checkH at h
  cases h0 : checkK a.c0 b.c0 <;> cases h1 : checkK a.c1 b.c1 <;> cases h2 : checkK a.c2 b.c2 <;>
    cases h3 : checkK a.c3 b.c3 <;> rw [h0, h1, h2, h3] at h <;> first
    | exact absurd h (by decide)
    | exact hq_ext (eqK_of_check ρ h0) (eqK_of_check ρ h1) (eqK_of_check ρ h2) (eqK_of_check ρ h3)

def kf16 : PE := vv i16

theorem c_ham_std : checkH (hmulG (-PE.one) (-PE.one) kf16 sHa sHb) (hamStdG kf16 sHa sHb) = true := by
  decide +kernel

/-- **`hamW` is Hamilton's product** (`i² = j² = k² = ijk = −1`) over `Kω`. -/
theorem hamW_eq (a b : HW) : hamW a b = hamStdG fiveQ a b :=
  eqH_of_check (valH a b fiveQ 𝟘 𝟘 𝟘 𝟘 𝟘 𝟘) c_ham_std

/-! ### Comparison with the Phase-A rational quaternions (`σ = −1`) -/

def quatHG {S : Type} (z s x1 x2 x3 : S) : HQ S := ⟨⟨s, z⟩, ⟨x1, z⟩, ⟨x2, z⟩, ⟨x3, z⟩⟩

/-- `QStar × TT → HW`: frame coordinates, `QStar ⊂ Kω`. -/
def quatH (q : QStar × TT) : HW := quatHG 𝟘 q.1 (pc1 q.2) (pc2 q.2) (pc3 q.2)

theorem c_quatH : checkH
    (quatHG PE.zero (vv i0 * vv i4 + -dot3 (vv i1) (vv i2) (vv i3) (vv i5) (vv i6) (vv i7))
      (vv i0 * vv i5 + vv i4 * vv i1 + -(-PE.one) * crs (vv i2) (vv i3) (vv i6) (vv i7))
      (vv i0 * vv i6 + vv i4 * vv i2 + -(-PE.one) * crs (vv i3) (vv i1) (vv i7) (vv i5))
      (vv i0 * vv i7 + vv i4 * vv i3 + -(-PE.one) * crs (vv i1) (vv i2) (vv i5) (vv i6)))
    (hmulG (-PE.one) (-PE.one) (vv i8) (quatHG PE.zero (vv i0) (vv i1) (vv i2) (vv i3))
      (quatHG PE.zero (vv i4) (vv i5) (vv i6) (vv i7))) = true := by decide +kernel

/-- **The Phase-A product with `σ = −1` is Hamilton's product** on the `QStar`-rational part of `HW`. -/
theorem quatH_mul (q r : QStar × TT) : quatH (Quat.qmul (-𝟙) q r) = hamW (quatH q) (quatH r) := by
  unfold quatH Quat.qmul
  rw [pc1_add, pc1_add, pc2_add, pc2_add, pc3_add, pc3_add, pc1_smul, pc1_smul, pc2_smul, pc2_smul,
    pc3_smul, pc3_smul, Quat.pc1_crossO, Quat.pc2_crossO, Quat.pc3_crossO, gT_pc]
  exact eqH_of_check (lookup [q.1, pc1 q.2, pc2 q.2, pc3 q.2, r.1, pc1 r.2, pc2 r.2, pc3 r.2, fiveQ]) c_quatH

theorem quatH_injective {q r : QStar × TT} (h : quatH q = quatH r) : q = r := by
  have e0 := congrArg (fun a : HW => a.c0.re) h
  have e1 := congrArg (fun a : HW => a.c1.re) h
  have e2 := congrArg (fun a : HW => a.c2.re) h
  have e3 := congrArg (fun a : HW => a.c3.re) h
  have ex : q.2 = r.2 := by
    rw [← ofP_pc q.2, ← ofP_pc r.2]
    exact congr (congr (congrArg ofP e1) e2) e3
  cases q
  cases r
  cases e0
  cases ex
  rfl

theorem quatH_add (q r : QStar × TT) : quatH (Quat.qadd q r) = haddW (quatH q) (quatH r) := by
  apply hq_ext
  · exact kp_ext rfl (add_zero 𝟘).symm
  · exact kp_ext (pc1_add _ _) (add_zero 𝟘).symm
  · exact kp_ext (pc2_add _ _) (add_zero 𝟘).symm
  · exact kp_ext (pc3_add _ _) (add_zero 𝟘).symm

theorem quatH_neg (q : QStar × TT) : quatH (Quat.qneg q) = hnegW (quatH q) := by
  apply hq_ext
  · exact kp_ext rfl neg_zero.symm
  · exact kp_ext (pc1_neg _) neg_zero.symm
  · exact kp_ext (pc2_neg _) neg_zero.symm
  · exact kp_ext (pc3_neg _) neg_zero.symm

/-- The associative commutator in the Clifford model. -/
def lsComm (x y : C4 QStar) : C4 QStar := LS.add (LS.mul x y) (LS.neg (LS.mul y x))

/-- **Lie compatibility with Phase A**: `fwdS ∘ quatH` sends the quaternion commutator `[q, r]_H`
(`σ = −1`) to the Clifford commutator. -/
theorem quatH_bracket (q r : QStar × TT) :
    fwdS (quatH (Quat.qbr (-𝟙) q r)) = lsComm (fwdS (quatH q)) (fwdS (quatH r)) := by
  unfold Quat.qbr lsComm
  rw [quatH_add, quatH_neg, quatH_mul, quatH_mul, fwdS_add, fwdS_neg, fwdS_mul, fwdS_mul]

/-! ### Trace-zero quaternions over `Kω` and the bivector carrier -/

/-- Pure (trace-zero) elements of `HW`. -/
def PureW (a : HW) : Prop := a.c0 = kzeroW

/-- **Pure quaternions over `Kω` are exactly the bivectors** (6 `QStar` coordinates = 3 `Kω` coordinates). -/
theorem fwdS_pure {a : HW} (ha : PureW a) : fwdS a = bivC 𝟘 (evS a).bv := by
  rw [fwdS_coords]
  have e0 : a.c0.re = 𝟘 := congrArg KP.re ha
  have e1 : a.c0.im = 𝟘 := congrArg KP.im ha
  show evenOf 𝟘 ⟨a.c0.re, (evS a).bv, -eight * a.c0.im⟩ = evenOf 𝟘 ⟨𝟘, (evS a).bv, 𝟘⟩
  rw [e0, e1, mul_zero]

theorem biv_pure (B : Biv QStar) : PureW (invS ⟨𝟘, B, 𝟘⟩) ∧ fwdS (invS ⟨𝟘, B, 𝟘⟩) = bivC 𝟘 B := by
  refine ⟨kp_ext rfl ?_, ?_⟩
  · show -(𝟘 * h8) = 𝟘
    rw [zero_mul, neg_zero]
  · rw [fwdS_coords, evS_invS]
    rfl

/-- **Bracket transport**: for pure `a, b` with bivector images `B, C`, the Clifford commutator is
`2 · bivC (bbrS B C)`; equivalently `½ [a, b]_H ↔ bbrS` (the half-bracket of Phase C). -/
theorem pure_bracket {a b : HW} (ha : PureW a) (hb : PureW b) :
    lsComm (fwdS a) (fwdS b) =
      LS.add (bivC 𝟘 (bbrS (evS a).bv (evS b).bv)) (bivC 𝟘 (bbrS (evS a).bv (evS b).bv)) := by
  rw [fwdS_pure ha, fwdS_pure hb]
  unfold lsComm
  have t : LS = clK dS1 dS1 dS3 dS4 := rfl
  rw [t]
  exact biv_comm dS1 dS1 dS3 dS4 (evS a).bv (evS b).bv

/-! ## Phase E: the order-ten spin element acts by conjugation (a group action, not a Lie algebra) -/

/-- The inverse `u⁹` of the Task-34 order-ten element `u = uS`. -/
abbrev uInv : C4 QStar := uPow9 𝟘 𝟙 Quat.h2

theorem uS_evenOf : uS = evenOf 𝟘 ⟨Quat.h2 * Quat.h2, ⟨𝟙, -Quat.h2, Quat.h2, -Quat.h2, -Quat.h2, 𝟘⟩, -(𝟙 + 𝟙)⟩ := rfl
theorem uInv_evenOf : uInv = evenOf 𝟘 ⟨Quat.h2 * Quat.h2, ⟨-𝟙, Quat.h2, -Quat.h2, Quat.h2, Quat.h2, 𝟘⟩, -(𝟙 + 𝟙)⟩ :=
  rfl

theorem uS_even : IsEven uS := by
  rw [uS_evenOf]
  exact isEven_evenOf _

theorem uInv_even : IsEven uInv := by
  rw [uInv_evenOf]
  exact isEven_evenOf _

theorem uInv_mul_uS : LS.mul uInv uS = LS.one := by
  have h := upow_succ n9
  rw [upow_9, show vs n9 = n10 from rfl, upow_ten] at h
  exact h.symm

theorem ls_one_mul (x : C4 QStar) : LS.mul LS.one x = x := one_cmul _ _ _ _ x
theorem ls_mul_one (x : C4 QStar) : LS.mul x LS.one = x := cmul_one _ _ _ _ x

/-- Conjugation by `u`: `x ↦ u x u⁻¹`. -/
def conjU (x : C4 QStar) : C4 QStar := LS.mul (LS.mul uS x) uInv

/-- **Conjugation is multiplicative.** -/
theorem conjU_mul (x y : C4 QStar) : conjU (LS.mul x y) = LS.mul (conjU x) (conjU y) := by
  unfold conjU
  rw [zom_assoc (LS.mul uS x) uInv, ← zom_assoc uInv (LS.mul uS y) uInv, ← zom_assoc uInv uS y, uInv_mul_uS,
    ls_one_mul, ← zom_assoc (LS.mul uS x) y uInv, zom_assoc uS x y]

theorem conjU_one : conjU LS.one = LS.one := by
  unfold conjU
  rw [ls_mul_one, u_inv]

theorem conjU_add (x y : C4 QStar) : conjU (LS.add x y) = LS.add (conjU x) (conjU y) := by
  unfold conjU
  rw [cmul_add, add_cmul]

theorem conjU_neg (x : C4 QStar) : conjU (LS.neg x) = LS.neg (conjU x) := by
  unfold conjU
  rw [cmul_neg, neg_cmul]

/-- **Induced Lie automorphism** of the commutator bracket. -/
theorem conjU_lsComm (x y : C4 QStar) : conjU (lsComm x y) = lsComm (conjU x) (conjU y) := by
  unfold lsComm
  rw [conjU_add, conjU_neg, conjU_mul, conjU_mul]

theorem conjU_even {x : C4 QStar} (hx : IsEven x) : IsEven (conjU x) :=
  isEven_mul (isEven_mul uS_even hx) uInv_even

/-- The embedded field is fixed pointwise. -/
theorem conjU_kemb (k : KW) : conjU (kemb k) = kemb k := by
  unfold conjU
  rw [← kemb_central k uS_even, zom_assoc, u_inv, ls_mul_one]

theorem c_sc_sym : polyCheck (LPs.mul sX sY).fst.fst.fst.fst (LPs.mul sY sX).fst.fst.fst.fst = true := by
  decide +kernel

/-- The scalar coordinate of a product is symmetric. -/
theorem sc_mul_comm (x y : C4 QStar) : (LS.mul x y).fst.fst.fst.fst = (LS.mul y x).fst.fst.fst.fst := by
  have h1 := evC_mulD (valS x y y dS1 dS1 dS3 dS4 𝟘) sD1 sD2 sD3 sD4 sX sY
  have h2 := evC_mulD (valS x y y dS1 dS1 dS3 dS4 𝟘) sD1 sD2 sD3 sD4 sY sX
  rw [evS_x, evS_y, evS_d1, evS_d2, evS_d3, evS_d4] at h1 h2
  have t : LS = clK dS1 dS1 dS3 dS4 := rfl
  rw [t, ← h1, ← h2]
  exact polyCheck_sound (valS x y y dS1 dS1 dS3 dS4 𝟘) c_sc_sym

/-- **Conjugation preserves the scalar coordinate.** -/
theorem conjU_sc (x : C4 QStar) : (conjU x).fst.fst.fst.fst = x.fst.fst.fst.fst := by
  unfold conjU
  rw [sc_mul_comm, ← zom_assoc, uInv_mul_uS, ls_one_mul]

theorem c_sc_top : polyCheck (LH.mul sW (evenOf PE.zero sEv)).fst.fst.fst.fst
    (hr * (hd1 * hd2 * hd3 * hd4) * vv i7) = true := by decide +kernel

theorem sc_omega_even (e : Ev QStar) :
    (LS.mul omegaS (evenOf 𝟘 e)).fst.fst.fst.fst = -eight * (dS1 * dS1 * dS3 * dS4) * e.tp := by
  have h := (isHom_shell (packE e) hzeroW kzeroW).mul sW (evenOf PE.zero sEv)
  rw [evK_W, evK_sEv] at h
  rw [← h]
  exact polyCheck_sound (valK (packE e) hzeroW kzeroW) c_sc_top

theorem omega_coef_ne : -eight * (dS1 * dS1 * dS3 * dS4) ≠ 𝟘 := fun h => by
  have e := shell_gamma
  rw [mul_assoc, h, mul_zero] at e
  exact fiveQ_ne_zero e.symm

theorem mul_cancel_left' {d n m : QStar} (hd : d ≠ 𝟘) (h : d * n = d * m) : n = m := by
  have e := solve_lin hd h
  rw [mul_comm d m, mul_assoc m d (inv d), mul_inv_cancel' hd, mul_one] at e
  exact e

theorem omega_conj (x : C4 QStar) : LS.mul omegaS (conjU x) = conjU (LS.mul omegaS x) := by
  unfold conjU
  rw [← zom_assoc, ← zom_assoc, omega_comm_even uS uS_even, zom_assoc uS omegaS x]

/-- **Conjugation preserves the top coordinate of even elements.** -/
theorem conjU_tp {x : C4 QStar} (hx : IsEven x) : (evenPart (conjU x)).tp = (evenPart x).tp := by
  have h1 := sc_omega_even (evenPart (conjU x))
  have h2 := sc_omega_even (evenPart x)
  rw [← even_eq_evenOf (conjU_even hx), omega_conj, conjU_sc] at h1
  rw [← even_eq_evenOf hx] at h2
  exact mul_cancel_left' omega_coef_ne (h1.symm.trans h2)

/-- The bivector coordinates of `u B u⁻¹`. -/
def conjB (B : Biv QStar) : Biv QStar := (evenPart (conjU (bivC 𝟘 B))).bv

theorem bivC_even (B : Biv QStar) : IsEven (bivC 𝟘 B) := isEven_evenOf ⟨𝟘, B, 𝟘⟩

/-- **Conjugation by `u` maps bivectors to bivectors.** -/
theorem conjU_biv (B : Biv QStar) : conjU (bivC 𝟘 B) = bivC 𝟘 (conjB B) := by
  have hx := conjU_even (bivC_even B)
  have hsc : (evenPart (conjU (bivC 𝟘 B))).sc = 𝟘 := conjU_sc (bivC 𝟘 B)
  have htp : (evenPart (conjU (bivC 𝟘 B))).tp = 𝟘 := conjU_tp (bivC_even B)
  refine (even_eq_evenOf hx).trans ?_
  show evenOf 𝟘 (evenPart (conjU (bivC 𝟘 B))) = evenOf 𝟘 ⟨𝟘, conjB B, 𝟘⟩
  exact congrArg (evenOf 𝟘) (ev_ext (e := evenPart (conjU (bivC 𝟘 B))) hsc rfl htp)

theorem c_biv_add : checkC (LB.add (bivC PE.zero sB) (bivC PE.zero sC6)) (bivC PE.zero (addB sB sC6)) = true := by
  decide +kernel

theorem biv_add (B C : Biv QStar) : LS.add (bivC 𝟘 B) (bivC 𝟘 C) = bivC 𝟘 (addB B C) := by
  have h := eqC_of_check (valBv B C ⟨𝟘, 𝟘, 𝟘, 𝟘⟩ dS1 dS1 dS3 dS4 𝟘 (zeroB 𝟘)) c_biv_add
  have t : LS = clK dS1 dS1 dS3 dS4 := rfl
  rw [t]
  rw [evC_addD, ev_pd1, ev_pd2, ev_pd3, ev_pd4] at h
  exact h

theorem dbl_cancel {a b : QStar} (h : a + a = b + b) : a = b := by
  have e : (a + -b) + (a + -b) = 𝟘 := by
    rw [add_add_add_comm, h, ← neg_add, add_neg_cancel]
  have e2 := dbl_zero e
  exact eq_of_add_neg_eq_zero e2

theorem addB_self_inj {X Y : Biv QStar} (h : addB X X = addB Y Y) : X = Y :=
  biv_ext (dbl_cancel (congrArg Biv.b12 h)) (dbl_cancel (congrArg Biv.b13 h)) (dbl_cancel (congrArg Biv.b23 h))
    (dbl_cancel (congrArg Biv.b14 h)) (dbl_cancel (congrArg Biv.b24 h)) (dbl_cancel (congrArg Biv.b34 h))

theorem lsComm_biv (B C : Biv QStar) : lsComm (bivC 𝟘 B) (bivC 𝟘 C) = bivC 𝟘 (addB (bbrS B C) (bbrS B C)) := by
  rw [← biv_add]
  unfold lsComm
  have t : LS = clK dS1 dS1 dS3 dS4 := rfl
  rw [t]
  exact biv_comm dS1 dS1 dS3 dS4 B C

/-- **The induced map on `Biv` is a Lie automorphism of the shell half-bracket.** -/
theorem conjB_bbr (B C : Biv QStar) : conjB (bbrS B C) = bbrS (conjB B) (conjB C) := by
  have h := conjU_lsComm (bivC 𝟘 B) (bivC 𝟘 C)
  rw [conjU_biv, conjU_biv, lsComm_biv, lsComm_biv, ← biv_add, conjU_add, conjU_biv, biv_add] at h
  exact addB_self_inj (bivC_injective 𝟘 h)

/-! ## Task 35 controls (Phases B, C, E) -/

namespace Task35Tests

/-- `I ≠ J`. -/
theorem test_I_ne_J : IS ≠ JS := fun h => by
  have e := congrArg Biv.b12 (bivC_injective 𝟘 h)
  exact two_ne' e

theorem self_dbl_zero {x : QStar} (h : x + x = x) : x = 𝟘 := by
  have h4 : (x + x) + -x = x + -x := congrArg (fun z => z + -x) h
  rw [add_assoc, add_neg_cancel, add_zero] at h4
  exact h4

theorem c_t23 : polyCheck ((PE.zero * PE.zero + -(PE.one * PE.one)) * vv i0 + (PE.zero * PE.zero + -(PE.zero * PE.zero)) * vv i1)
    (-vv i0) = true := by decide +kernel

/-- **Normalization control (factor 2)**: `[g₁g₂, g₁g₃]` has half-bracket coordinate `b₂₃ = −d₁ ≠ 0`, and
the *unscaled* commutator is `2·bivC (bbrS …)`, hence different from `bivC (bbrS …)`. -/
theorem test_unscaled_bracket :
    (bbrS ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩).b23 = -dS1 ∧
    lsComm (bivC 𝟘 ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩) (bivC 𝟘 ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩) ≠
      bivC 𝟘 (bbrS ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩) := by
  have e : (bbrS ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩).b23 = -dS1 := polyCheck_sound (lookup [dS1, dS4]) c_t23
  refine ⟨e, fun h => ?_⟩
  rw [lsComm_biv] at h
  have h2 := congrArg Biv.b23 (bivC_injective 𝟘 h)
  have h3 : (bbrS ⟨𝟙, 𝟘, 𝟘, 𝟘, 𝟘, 𝟘⟩ ⟨𝟘, 𝟙, 𝟘, 𝟘, 𝟘, 𝟘⟩).b23 = 𝟘 := self_dbl_zero h2
  rw [e] at h3
  exact dS1_ne (by rw [← neg_neg dS1, h3, neg_zero])

/-- `ω` is invertible in `Kω` with inverse `ω / 5`, via the explicit `kinvW`. -/
theorem test_kinv_omega : kmulW ⟨𝟘, 𝟙⟩ (kinvW ⟨𝟘, 𝟙⟩) = koneW :=
  kmulW_inv (fun h => zero_ne_one (congrArg KP.im h).symm)

/-- The Hamilton units `I`, `J`, `IJ` are the images of `i`, `j`, `k`. -/
theorem test_units : fwdS hIW = IS ∧ fwdS hJW = JS ∧ fwdS hKW = LS.mul IS JS ∧ fwdS honeW = LS.one :=
  ⟨fwdS_I, fwdS_J, fwdS_K, fwdS_one⟩

/-- `u` is a group element of order ten (`u⁵ = −1`); conjugation by it fixes `Kω` and is a Lie
automorphism of the bivector half-bracket. -/
theorem test_spin_group : upow n5 = LS.scal (-𝟙) ∧ upow n10 = LS.one ∧ (∀ k, conjU (kemb k) = kemb k) ∧
    ∀ B C, conjB (bbrS B C) = bbrS (conjB B) (conjB C) :=
  ⟨upow_five, upow_ten, conjU_kemb, conjB_bbr⟩

end Task35Tests
end Cliff
end LocalStar
end
