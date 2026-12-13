module

public import LocalStar.GreenEnergy

@[expose] public section

/-!
# Task 05 — C9 (part 2). Convergence of the grounded energies to the Green pairing

Fix `b ≥ 2`, a finitely supported source `φ`, a terminal enumeration `B ⊇ supp φ` and an
admissible cutoff `N`.  With `E_k := Egr N k B φ` the Dirichlet energy of the actual grounded
solution on `T_{N+k+1}` (`Egr_energy`, `Ugr_solution`) and `E_∞ := ⟨φ, φ⟩_G`:

* `energy_le_limit` — `E_k ≤ E_∞` for every `k` (monotonicity of the grounded responses in the
  measured tail shunt + the variational characterisation of `φ · K⁻¹ φ`);
* `energy_tail` — **explicit rate**: if `modulus N m ≤ N + k + 1` then
  `0 ≤ E_∞ − E_k ≤ 2^{−m} · S²`, with the explicit rational constant `S = Σ_{x∈B} |w_∞(x)|`
  (`w_∞ = G_B φ`, the terminal potential of the Green potential);
* `energy_converges` — convergence in the Foundation's real completion `TreeRStar` with explicit
  modulus `k ↦ modulus N (archBound (S²) + k)`.

Kept distinct: this is a limit of **energies of finite grounded networks**; it is not the energy of
a globally defined potential on the infinite tree, and no completed energy domain is involved.
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Green

open FTree Ground Shunt

variable {b : TreeN}

/-! ## Finite quadratic-form lemmas -/

theorem expand4 (a c d e : QStar) :
    (a + -c) * (d + -e) = a * d + -(a * e) + -(c * d) + c * e := by
  rw [right_distrib, left_distrib, left_distrib, neg_mul, neg_mul, mul_neg a e, mul_neg c e, neg_neg,
    ← add_assoc]

/-- A strictly positive definite matrix is positive semidefinite. -/
theorem psd_of_posDef {B : Terminals b} {M : WOp b} (hP : PosDefOn B M) (f : Word (Child b) → QStar) :
    𝟘 ≤ QB B M f :=
  match exists_ne_or_zero f B.list with
  | Or.inl ⟨x, hx, hne⟩ => le_of_lt (hP f x hx hne)
  | Or.inr h0 => by
    rw [QB_eq_mv, sumL_eq_zero (fun x hx => by rw [h0 x hx, zero_mul])]
    exact TOField.le_refl _

/-- **Variational inequality**: for a symmetric positive semidefinite `M` with `M w = φ` on the
carrier, `2 φ·v ≤ φ·w + vᵀ M v` for every `v`. -/
theorem variational {B : Terminals b} {M : WOp b} (hM : SymmOn B M)
    (hP : ∀ f, 𝟘 ≤ QB B M f) {w φ : Word (Child b) → QStar}
    (hw : ∀ x, InL x B.list → mv B M w x = φ x) (v : Word (Child b) → QStar) :
    dotB B φ v + dotB B φ v ≤ dotB B φ w + QB B M v := by
  have h0 := hP (fun z => v z + -w z)
  have hcross : sumL B.list (fun x => w x * mv B M v x) = dotB B φ v := by
    rw [sumL_congr (g := fun x => mv B M v x * w x) (fun x _ => mul_comm _ _), sumL_mv_swap hM]
    exact sumL_congr fun x hx => by rw [hw x hx, mul_comm]
  have hexp : QB B M (fun z => v z + -w z) =
      QB B M v + -dotB B φ v + -dotB B φ v + dotB B φ w := by
    rw [QB_eq_mv]
    rw [sumL_congr (g := fun x => v x * mv B M v x + -(v x * φ x) + -(w x * mv B M v x) +
      w x * φ x) (fun x hx => by
        show (v x + -w x) * mv B M (fun z => v z + -w z) x = _
        rw [mv_sub, hw x hx, expand4])]
    rw [sumL_add, sumL_add, sumL_add, sumL_neg, sumL_neg, hcross]
    unfold dotB
    rw [sumL_congr (g := fun x => φ x * v x) (fun x _ => mul_comm _ _),
      sumL_congr (f := fun x => w x * φ x) (g := fun x => φ x * w x) (fun x _ => mul_comm _ _)]
    rfl
  rw [hexp] at h0
  refine le_of_sub_nonneg ?_
  have e : dotB B φ w + QB B M v + -(dotB B φ v + dotB B φ v) =
      QB B M v + -dotB B φ v + -dotB B φ v + dotB B φ w := by
    rw [neg_add, add_comm (dotB B φ w), add_assoc, add_assoc, add_assoc, add_comm (dotB B φ w)]
    rw [add_assoc (-dotB B φ v)]
  rw [e]
  exact h0

/-- The shunted energy is monotone in the shunt. -/
theorem energyS_mono {T : FTree b} {s₁ s₂ : Word (Child b) → QStar}
    (h : ∀ x, InL x T.verts → s₁ x ≤ s₂ x) (U : Word (Child b) → QStar) :
    energyS T s₁ U ≤ energyS T s₂ U :=
  add_le_add_left _ (sumL_le fun x hx => mul_le_mul_of_nonneg_right (mul_self_nonneg _) (h x hx))

/-- **Form monotonicity of the core response in the level shunt** (`0 ≤ g₁ ≤ g₂`). -/
theorem Kcore_QB_mono {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g₁ g₂ : QStar}
    (hg₁ : 𝟘 ≤ g₁) (h12 : g₁ ≤ g₂) (f : Word (Child b) → QStar) :
    QB B (Kcore N g₁ B) f ≤ QB B (Kcore N g₂ B) f := by
  have hg₂ : 𝟘 ≤ g₂ := le_trans hg₁ h12
  have hs₁ := levelShunt_nonneg (Tfull b N) N hg₁
  have hs₂ := levelShunt_nonneg (Tfull b N) N hg₂
  have hB := terminals_nonempty B N hN
  rw [QB_Kcore hN hg₁ f, QB_Kcore hN hg₂ f, dtnS_energy hs₁ hB, dtnS_energy hs₂ hB]
  refine le_trans (harmS_energy_min hs₁ hB f _ (harmS_spec hs₂ hB f).1) (energyS_mono (fun x _ => ?_) _)
  exact mul_le_mul_of_nonneg_left (ind_nonneg _) h12

/-- Difference of two quadratic forms bounded by the maximal entry error. -/
theorem QB_diff_le {B : Terminals b} {K₁ K₂ : WOp b} {ε : QStar}
    (hε : ∀ x y, InL x B.list → InL y B.list → abs (K₂ x y + -K₁ x y) ≤ ε)
    (w : Word (Child b) → QStar) :
    QB B K₂ w + -QB B K₁ w ≤
      ε * (sumL B.list (fun x => abs (w x)) * sumL B.list (fun x => abs (w x))) := by
  have e : QB B K₂ w + -QB B K₁ w =
      sumL B.list (fun x => sumL B.list (fun y => w x * ((K₂ x y + -K₁ x y) * w y))) := by
    unfold QB
    rw [← sumL_neg, ← sumL_add]
    refine sumL_congr fun x _ => ?_
    rw [← mul_neg, ← left_distrib, ← sumL_neg, ← sumL_add, ← sumL_mul_left]
    exact sumL_congr fun y _ => by rw [right_distrib, neg_mul]
  rw [e]
  refine le_trans (sumL_le fun x hx => sumL_le (g := fun y => abs (w x) * (ε * abs (w y)))
    fun y hy => ?_) ?_
  · refine le_trans (le_abs_self _) ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_nonneg _)
      (mul_le_mul_of_nonneg_right (abs_nonneg _) (hε x y hx hy))
  · rw [sumL_congr (g := fun x => abs (w x) * (ε * sumL B.list (fun y => abs (w y)))) (fun x _ => by
      rw [sumL_mul_left, sumL_mul_left]), sumL_mul_right, mul_comm, mul_assoc]
    exact TOField.le_refl _

/-! ## The energies of the grounded trees and the Green pairing -/

/-- Terminal potential of the Green potential. -/
def wInf (B : Terminals b) (φ : Word (Child b) → QStar) : Word (Child b) → QStar := mv B (Ginv B) φ

/-- The explicit rational constant of the rate. -/
def Sconst (B : Terminals b) (φ : Word (Child b) → QStar) : QStar :=
  sumL B.list (fun x => abs (wInf B φ x))

theorem wInf_solves (hb : PathLT TreeN.one b) (B : Terminals b) (φ : Word (Child b) → QStar) :
    ∀ x, InL x B.list → mv B (Klim B) (wInf B φ) x = φ x :=
  mv_rinv (Ginv_right hb B) φ

/-- The Green pairing is the derived-limit source–voltage pairing on `B`. -/
theorem pairG_eq_dot (hb : PathLT TreeN.one b) (φ : Charge b) {B : Terminals b}
    (hsupp : ∀ z, InL z φ.supp → InL z B.list) : pairG φ φ = dotB B φ.fn (wInf B φ.fn) := by
  rw [pairG_dotB φ hsupp]
  exact sumL_congr fun x hx => by rw [Green_eq_mv hb φ hsupp hx]; rfl

theorem QB_sol {B : Terminals b} {M : WOp b} {w φ : Word (Child b) → QStar}
    (hw : ∀ x, InL x B.list → mv B M w x = φ x) : QB B M w = dotB B φ w := by
  rw [QB_eq_mv]
  exact sumL_congr fun x hx => by rw [hw x hx, mul_comm]

theorem Kgr_symmOn {B : Terminals b} {n : TreeN} (hN : Admissible B n) : SymmOn B (Kgr n B) :=
  fun x y _ _ => Kgr_symm n B hN x y

/-- The grounded response dominates the derived limit as a quadratic form. -/
theorem Klim_QB_le_Kgr (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (k : TreeN) (f : Word (Child b) → QStar) :
    QB B (Klim B) f ≤ QB B (Kgr (N + succ k) B) f := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  have e1 : QB B (Klim B) f = QB B (Kcore N (Wired.Ginf b) B) f :=
    sumL_congr fun x _ => congrArg _ (sumL_congr fun y _ => by rw [Klim_eq hb hN x y]; rfl)
  have e2 : QB B (Kgr (N + succ k) B) f = QB B (Kcore N (Wired.wiredG b k) B) f :=
    sumL_congr fun x hx => congrArg _ (sumL_congr fun y hy => by rw [Kgr_eq_Kcore hb0 hN k hx hy]; rfl)
  rw [e1, e2]
  exact Kcore_QB_mono hN (Ginf_nonneg hb) (tail_conductance_ge hb k) f

/-- **Lower bound**: every grounded energy is at most the Green pairing. -/
theorem energy_le_limit (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (k : TreeN) (φ : Charge b) (hsupp : ∀ z, InL z φ.supp → InL z B.list) :
    Egr N k B φ.fn ≤ pairG φ φ := by
  have hv := variational (Klim_symmOn hb B) (psd_of_posDef (Klim_posDef hb B)) (wInf_solves hb B φ.fn)
    (wgr N k B φ.fn)
  have hQ := (Egr_energy hb hN k φ.fn).2
  have h2 := add_le_add_left (dotB B φ.fn (wInf B φ.fn)) (Klim_QB_le_Kgr hb hN k (wgr N k B φ.fn))
  rw [hQ] at h2
  have h3 := le_trans hv h2
  rw [pairG_eq_dot hb φ hsupp]
  have h4 := add_le_add_right (-Egr N k B φ.fn) h3
  unfold Egr at h4 ⊢
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h4
  exact h4

/-- **Explicit rate**: for `modulus N m ≤ N + k + 1`, `0 ≤ ⟨φ,φ⟩_G − E_k ≤ 2^{−m} · S²`. -/
theorem energy_tail (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (φ : Charge b) (hsupp : ∀ z, InL z φ.supp → InL z B.list) (m k : TreeN)
    (hk : PathLE (modulus N m) (N + succ k)) :
    𝟘 ≤ pairG φ φ + -Egr N k B φ.fn ∧
      pairG φ φ + -Egr N k B φ.fn ≤ eps m * (Sconst B φ.fn * Sconst B φ.fn) := by
  refine ⟨sub_nonneg_of_le (energy_le_limit hb hN k φ hsupp), ?_⟩
  have hN' := admissible_succ hN k
  have hb0 := Wired.zero_lt_of_one_lt hb
  have hv := variational (Kgr_symmOn hN') (psd_of_posDef (fun f x hx hne =>
    Kgr_pos_def hb0 _ B hN' hx hne)) (wgr_solves hb hN k φ.fn) (wInf B φ.fn)
  have hD := QB_diff_le (K₁ := Klim B) (K₂ := Kgr (N + succ k) B) (fun x y hx hy =>
    Klim_tail hb hN hx hy m _ hk) (wInf B φ.fn)
  rw [QB_sol (wInf_solves hb B φ.fn)] at hD
  change _ ≤ eps m * (Sconst B φ.fn * Sconst B φ.fn) at hD
  rw [pairG_eq_dot hb φ hsupp]
  generalize dotB B φ.fn (wInf B φ.fn) = E at hv hD ⊢
  generalize QB B (Kgr (N + succ k) B) (wInf B φ.fn) = Q at hv hD
  generalize eps m * (Sconst B φ.fn * Sconst B φ.fn) = D at hD ⊢
  have hE : Egr N k B φ.fn = dotB B φ.fn (wgr N k B φ.fn) := rfl
  rw [← hE] at hv
  generalize Egr N k B φ.fn = F at hv ⊢
  have hQ : Q ≤ D + E := by
    have h := add_le_add_right E hD
    rw [add_assoc, neg_add_cancel, add_zero] at h
    exact h
  have h2 := le_trans hv (add_le_add_left F hQ)
  have h3 := add_le_add_right (-E + -F) h2
  have l : E + E + (-E + -F) = E + -F := by
    rw [add_assoc, ← add_assoc E (-E), add_neg_cancel, zero_add]
  have r : F + (D + E) + (-E + -F) = D := by
    rw [add_comm F, add_assoc, add_assoc, ← add_assoc F, add_comm F (-E), add_assoc (-E),
      add_neg_cancel, add_zero, add_neg_cancel, add_zero]
  rw [l, r] at h3
  exact h3

/-- **Convergence in the real completion** of the grounded energies to the Green pairing, with the
explicit modulus `j ↦ modulus N (archBound (S²) + j)`. -/
theorem energy_converges (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN}
    (hN : Admissible B N) (φ : Charge b) (hsupp : ∀ z, InL z φ.supp → InL z B.list) :
    ConvergesTo (fun k => ofQ (Egr N k B φ.fn)) (ofQ (pairG φ φ)) := by
  refine conv_of_tail fun j => ⟨modulus N (archBound (Sconst B φ.fn * Sconst B φ.fn) + j),
    fun k hk => ?_⟩
  let a := archBound (Sconst B φ.fn * Sconst B φ.fn)
  have hk' : PathLE (modulus N (a + j)) (N + succ k) :=
    TreeN.le_trans hk (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self k))
      (by rw [TreeN.add_comm N]; exact TreeN.le_add _ _))
  obtain ⟨h0, h1⟩ := energy_tail hb hN φ hsupp (a + j) k hk'
  have hS : Sconst B φ.fn * Sconst B φ.fn ≤ natCast (twoPow a) :=
    le_trans (le_archBound _) (natCast_le (TreeN.le_of_lt (lt_twoPow a)))
  have hb2 : eps (a + j) * (Sconst B φ.fn * Sconst B φ.fn) ≤ eps j := by
    rw [eps_add, mul_comm (eps a), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (eps_nonneg j)
      (mul_le_mul_of_nonneg_left (eps_nonneg a) hS)) ?_
    rw [mul_comm (eps a), natCast_twoPow_mul_eps, mul_one]
    exact TOField.le_refl _
  rw [abs_sub_comm, abs_of_nonneg (nonneg_of_zero_le h0)]
  exact le_trans h1 hb2

end Green

end LocalStar
end
