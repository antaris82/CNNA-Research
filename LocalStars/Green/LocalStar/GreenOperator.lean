module

public import LocalStar.GreenKernel

@[expose] public section

/-!
# Task 05 — B6–B8. The Green operator on finitely supported sources and its Kirchhoff identity

Carrier and domain (exact):

* `Charge b` — a finitely supported rational source on `Word (Child b)`: a function `fn` together
  with a finite list `supp` outside of which `fn` vanishes (the list need not be duplicate-free;
  it is a *witness*, not part of the source);
* `Green φ x := Σ_{y ∈ nubL φ.supp} G_b(x,y) * φ(y)` — **the globally defined potential**, a
  function on all of `Word (Child b)`;
* `Green_witness` — the value is the same for every valid finite support witness, and
  `Green_congr` — it depends only on the function `φ.fn`;
* `Green_add`, `Green_smul` — `QStar`-linearity; `pairG φ ψ := Σ_x φ(x) * (Green ψ)(x)` —
  the Green pairing on charges, `pairG_symm`, `pairG_pos` (strict positivity), `pairG_eq_QB`
  (it is the finite inverse-response form on the support enumeration).
  This is a positive pairing *on charges*; it is not claimed to be a completed Dirichlet energy.

**Pointwise Kirchhoff identity** (`Green_kirchhoff`): for every finitely supported `φ` and every
address `x`, `Wired.infLap (Green φ) x = φ(x)`.  Proof: the terminal set
`C = nub(x, parent of x, children of x, supp φ)`; the inverse equations on `C`; row locality
`Klim_row_local` — the row at a vertex all of whose neighbours are retained is that vertex's
original unit-edge Kirchhoff row (derived from the finite shunted core, its harmonic extension and
`actT_Tfull_interior`, not assumed).

**Right inverse only** (`infLap_const`, `poisson_not_unique`): nonzero constants are in the kernel
of `infLap`, so `Green` is a right inverse of `infLap` on finitely supported sources, and global
Poisson solutions without a boundary/decay/energy class are **not** unique.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Green

open FTree Ground Shunt

variable {b : TreeN}

/-! ## Finitely supported rational sources -/

/-- A finitely supported rational source (charge) on the word tree. -/
structure Charge (b : TreeN) where
  fn : Word (Child b) → QStar
  supp : List (Word (Child b))
  vanish : ∀ x, ¬ InL x supp → fn x = 𝟘

/-- The sum of two charges (support witness: the concatenation). -/
def Charge.add (φ ψ : Charge b) : Charge b where
  fn := fun x => φ.fn x + ψ.fn x
  supp := appL φ.supp ψ.supp
  vanish := fun x hx => by
    rw [φ.vanish x (fun h => hx (inL_appL_left _ h)), ψ.vanish x (fun h => hx (inL_appL_right _ h)),
      add_zero]

/-- A rational multiple of a charge. -/
def Charge.smul (a : QStar) (φ : Charge b) : Charge b where
  fn := fun x => a * φ.fn x
  supp := φ.supp
  vanish := fun x hx => by rw [φ.vanish x hx, mul_zero]

/-- The unit point source at `y`. -/
def Charge.unit (y : Word (Child b)) : Charge b where
  fn := pt y
  supp := [y]
  vanish := fun _ hx => pt_ne (fun e => hx (Or.inl e))

theorem Charge.vanish_nub (φ : Charge b) (x : Word (Child b)) (hx : ¬ InL x (nubL φ.supp)) :
    φ.fn x = 𝟘 := φ.vanish x (fun h => hx ((mem_nubL x _).mpr h))

/-! ## The Green operator -/

/-- **The globally defined Green potential** of a finitely supported source. -/
def Green (φ : Charge b) (x : Word (Child b)) : QStar :=
  sumL (nubL φ.supp) (fun y => Gb x y * φ.fn y)

/-- **Support-witness independence**: any duplicate-free list outside of which the source
vanishes computes the same potential. -/
theorem Green_witness (φ : Charge b) {S : List (Word (Child b))} (hS : NodupL S)
    (hφ : ∀ y, ¬ InL y S → φ.fn y = 𝟘) (x : Word (Child b)) :
    Green φ x = sumL S (fun y => Gb x y * φ.fn y) :=
  sumL_witness (nodup_nubL _) hS (fun y hy => by rw [φ.vanish_nub y hy, mul_zero])
    (fun y hy => by rw [hφ y hy, mul_zero])

/-- The potential depends only on the source function (not on the support witness). -/
theorem Green_congr {φ ψ : Charge b} (h : ∀ y, φ.fn y = ψ.fn y) (x : Word (Child b)) :
    Green φ x = Green ψ x := by
  rw [Green_witness φ (nodup_nubL ψ.supp) (fun y hy => by rw [h y]; exact ψ.vanish_nub y hy)]
  exact sumL_congr fun y _ => by rw [h y]

theorem Green_add (φ ψ : Charge b) (x : Word (Child b)) :
    Green (φ.add ψ) x = Green φ x + Green ψ x := by
  have hl : ∀ y, ¬ InL y (nubL (φ.add ψ).supp) → ¬ InL y φ.supp := fun y hy h =>
    hy ((mem_nubL y _).mpr (inL_appL_left _ h))
  have hr : ∀ y, ¬ InL y (nubL (φ.add ψ).supp) → ¬ InL y ψ.supp := fun y hy h =>
    hy ((mem_nubL y _).mpr (inL_appL_right _ h))
  rw [Green_witness φ (nodup_nubL (φ.add ψ).supp) (fun y hy => φ.vanish y (hl y hy)),
    Green_witness ψ (nodup_nubL (φ.add ψ).supp) (fun y hy => ψ.vanish y (hr y hy)), ← sumL_add]
  exact sumL_congr fun y _ => left_distrib _ _ _

theorem Green_smul (a : QStar) (φ : Charge b) (x : Word (Child b)) :
    Green (φ.smul a) x = a * Green φ x := by
  unfold Green
  rw [← sumL_mul_left]
  exact sumL_congr fun y _ => mul_left_comm _ _ _

/-- **Linearity** for charges given by an arbitrary linear combination of source functions. -/
theorem Green_linear {φ ψ χ : Charge b} (a : QStar) (h : ∀ y, χ.fn y = a * φ.fn y + ψ.fn y)
    (x : Word (Child b)) : Green χ x = a * Green φ x + Green ψ x := by
  rw [Green_congr (ψ := (φ.smul a).add ψ) h, Green_add, Green_smul]

/-- The Green potential of a unit point source is the kernel column. -/
theorem Green_unit (y x : Word (Child b)) : Green (Charge.unit y) x = Gb x y := by
  show Gb x y * pt y y + 𝟘 = Gb x y
  rw [pt_self, mul_one, add_zero]

/-! ## The Green pairing on charges -/

/-- **The Green pairing** `⟨φ, ψ⟩_G = Σ_x φ(x) (Green ψ)(x)`. -/
def pairG (φ ψ : Charge b) : QStar := sumL (nubL φ.supp) (fun x => φ.fn x * Green ψ x)

theorem pairG_witness (φ ψ : Charge b) {S : List (Word (Child b))} (hS : NodupL S)
    (hφ : ∀ y, ¬ InL y S → φ.fn y = 𝟘) : pairG φ ψ = sumL S (fun x => φ.fn x * Green ψ x) :=
  sumL_witness (nodup_nubL _) hS (fun y hy => by rw [φ.vanish_nub y hy, zero_mul])
    (fun y hy => by rw [hφ y hy, zero_mul])

/-- **Symmetry** of the Green pairing. -/
theorem pairG_symm (hb : PathLT TreeN.one b) (φ ψ : Charge b) : pairG φ ψ = pairG ψ φ := by
  unfold pairG Green
  rw [sumL_congr (g := fun x => sumL (nubL ψ.supp) (fun y => φ.fn x * (Gb x y * ψ.fn y)))
    (fun x _ => (sumL_mul_left _ _ _).symm), sumL_swap]
  refine sumL_congr fun y _ => ?_
  rw [← sumL_mul_left]
  refine sumL_congr fun x _ => ?_
  rw [Gb_symm hb x y, mul_comm (φ.fn x), mul_assoc, mul_left_comm (Gb y x) (ψ.fn y)]

/-- The Green pairing of a charge with itself is the finite inverse-response form on the support
enumeration. -/
theorem pairG_eq_QB (φ : Charge b) {x : Word (Child b)} (hx : InL x φ.supp) :
    pairG φ φ = QB (termOf φ.supp x hx) Gb φ.fn := rfl

/-- **Strict positivity** of the Green pairing on nonzero charges. -/
theorem pairG_pos (hb : PathLT TreeN.one b) (φ : Charge b) {x : Word (Child b)} (hne : φ.fn x ≠ 𝟘) :
    𝟘 < pairG φ φ := by
  have hx : InL x φ.supp := by
    cases hm : LocalStar.memB x φ.supp with
    | true => exact (memB_iff _ _).mp hm
    | false => exact absurd (φ.vanish x ((memB_false_iff _ _).mp hm)) hne
  rw [pairG_eq_QB φ hx, QB_Gb hb]
  exact Ginv_pos_def hb _ φ.fn x ((mem_termOf x).mpr hx) hne

/-! ## Row locality and the pointwise Kirchhoff identity -/

/-- The parent of a nonroot word (as a list). -/
def parentL : Word (Child b) → List (Word (Child b))
  | [] => []
  | _ :: p => [p]

/-- A vertex and all its immediate neighbours. -/
def nbhd (x : Word (Child b)) : List (Word (Child b)) := x :: appL (parentL x) (kids x)

theorem self_mem_nbhd (x : Word (Child b)) : InL x (nbhd x) := Or.inl rfl

theorem kid_mem_nbhd (x : Word (Child b)) (c : Child b) : InL (c :: x) (nbhd x) :=
  Or.inr (inL_appL_right _ (mem_kids.mpr ⟨c, rfl⟩))

theorem parent_mem_nbhd (e : Child b) (p : Word (Child b)) : InL p (nbhd (e :: p)) :=
  Or.inr (inL_appL_left _ (Or.inl rfl))

/-- **Row locality**: if a terminal set retains a vertex `x` together with all its immediate
neighbours, the `x`-row of the derived response acts as the original unit-edge Kirchhoff row. -/
theorem Klim_row_local (hb : PathLT TreeN.one b) (C : Terminals b) {x : Word (Child b)}
    (hnb : ∀ z, InL z (nbhd x) → InL z C.list) (U : Word (Child b) → QStar) :
    mv C (Klim C) U x = Wired.infLap U x := by
  have hN := cutoff_admissible C
  have hg := Ginf_nonneg hb
  have hs := levelShunt_nonneg (Tfull b (cutoff C)) (cutoff C) hg
  have hB := terminals_nonempty C (cutoff C) hN
  have hxC : InL x C.list := hnb x (self_mem_nbhd x)
  have hH := (harmS_spec hs hB U).1
  have hagree : ∀ z, InL z (nbhd x) →
      harmS (Tfull b (cutoff C)) (levelShunt (cutoff C) (Wired.Ginf b)) C.memB U z = U z :=
    fun z hz => hH z (terminal_mem_Tfull hN (hnb z hz)) (Terminals.memB_true (hnb z hz))
  refine (mv_Kcore_eq_dtnS hN hg U x).trans ?_
  show actT (Tfull b (cutoff C)) _ x + shD (Tfull b (cutoff C)) _ x * _ = _
  rw [shD_mem _ _ (terminal_mem_Tfull hN hxC), levelShunt_off _ (TreeN.ne_of_lt (hN x hxC)),
    zero_mul, add_zero, actT_Tfull_interior _ (hN x hxC)]
  refine Wired.netOut_congr (hagree x (self_mem_nbhd x)) (fun c => hagree _ (kid_mem_nbhd x c)) ?_
  cases x with
  | nil => rfl
  | cons e p =>
    show _ + -_ = U (e :: p) + -U p
    rw [hagree _ (self_mem_nbhd _), hagree p (parent_mem_nbhd e p)]

/-- On a terminal set containing the support, the Green potential is the finite inverse
response applied to the source. -/
theorem Green_eq_mv (hb : PathLT TreeN.one b) (φ : Charge b) {C : Terminals b}
    (hsupp : ∀ z, InL z φ.supp → InL z C.list) {z : Word (Child b)} (hz : InL z C.list) :
    Green φ z = mv C (Ginv C) φ.fn z := by
  rw [Green_witness φ C.nodup (fun y hy => φ.vanish y (fun h => hy (hsupp y h)))]
  exact sumL_congr fun y hy => by rw [Gb_indep hb hz hy]

/-- **Pointwise Kirchhoff identity on the infinite tree** (B7): for every finitely supported
rational source `φ` and every addressed vertex `x`, `infLap (Green φ) x = φ(x)`. -/
theorem Green_kirchhoff (hb : PathLT TreeN.one b) (φ : Charge b) (x : Word (Child b)) :
    Wired.infLap (Green φ) x = φ.fn x := by
  let C := termOf (appL (nbhd x) φ.supp) x (Or.inl rfl)
  have hnb : ∀ z, InL z (nbhd x) → InL z C.list := fun z hz =>
    (mem_termOf z).mpr (inL_appL_left _ hz)
  have hsupp : ∀ z, InL z φ.supp → InL z C.list := fun z hz =>
    (mem_termOf z).mpr (inL_appL_right _ hz)
  rw [← Klim_row_local hb C hnb, mv_congr C _ (fun z hz => Green_eq_mv hb φ hsupp hz) x]
  exact mv_rinv (Ginv_right hb C) φ.fn x (hnb x (self_mem_nbhd x))

/-- The Kirchhoff identity for a unit source: `infLap (G_b(·, y)) x = δ_{xy}`. -/
theorem Gb_kirchhoff (hb : PathLT TreeN.one b) (y x : Word (Child b)) :
    Wired.infLap (fun z => Gb z y) x = pt y x := by
  refine Eq.trans ?_ (Green_kirchhoff hb (Charge.unit y) x)
  exact Wired.infLap_local (Green_unit y x).symm (fun c => (Green_unit y _).symm)
    (fun _ p _ => (Green_unit y p).symm)

/-! ## Right inverse versus two-sided inverse -/

/-- Constant potentials carry no Kirchhoff current. -/
theorem infLap_const (a : QStar) (x : Word (Child b)) : Wired.infLap (fun _ => a) x = 𝟘 := by
  unfold Wired.infLap Wired.netOut Wired.down
  rw [sumC_congr (g := fun _ => (𝟘 : QStar)) (fun _ => add_neg_cancel a), sumC_zero, zero_add]
  cases x with
  | nil => rfl
  | cons e p => exact add_neg_cancel a

/-- Adding a constant does not change the Kirchhoff current. -/
theorem infLap_add_const (U : Word (Child b) → QStar) (a : QStar) (x : Word (Child b)) :
    Wired.infLap (fun z => U z + a) x = Wired.infLap U x := by
  have e : ∀ u v : QStar, u + a + -(v + a) = u + -v := fun u v => by
    rw [neg_add, add_add_add_comm, add_neg_cancel, add_zero]
  unfold Wired.infLap Wired.netOut Wired.down
  rw [sumC_congr (g := fun c => U x + -U (c :: x)) (fun c => e _ _)]
  cases x with
  | nil => rfl
  | cons e' p => exact congrArg _ (e _ _)

/-- **Global Poisson solutions are not unique** without a boundary/decay/energy class: for every
finitely supported source and every nonzero constant `a`, `Green φ + a` is a second solution of
`infLap U = φ` that differs from `Green φ` at every vertex. -/
theorem poisson_not_unique (hb : PathLT TreeN.one b) (φ : Charge b) {a : QStar} (ha : a ≠ 𝟘) :
    (∀ x, Wired.infLap (fun z => Green φ z + a) x = φ.fn x) ∧ (∀ x, Green φ x + a ≠ Green φ x) ∧
      (∀ x : Word (Child b), Wired.infLap (fun _ => a) x = 𝟘) :=
  ⟨fun x => (infLap_add_const _ a x).trans (Green_kirchhoff hb φ x),
   fun x e => ha (by
     have h := congrArg (fun t => -Green φ x + t) e
     show a = 𝟘
     have h2 : -Green φ x + (Green φ x + a) = -Green φ x + Green φ x := h
     rw [← add_assoc, neg_add_cancel, zero_add] at h2
     exact h2),
   fun x => infLap_const a x⟩

end Green

end LocalStar
end
