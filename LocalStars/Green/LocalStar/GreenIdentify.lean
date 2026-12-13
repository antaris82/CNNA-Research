module

public import LocalStar.EnergySpace
public import LocalStar.GreenCross

@[expose] public section

/-!
# Task 06 — D10–D12. The Task 05 Green potential in the energy completion

Fix `b ≥ 2` and a finitely supported source `φ : Charge b`.

* `uMC hb hN φ hsupp` — the zero-extended grounded solutions `k ↦ u_k = ugr N k B φ` as modulated
  Cauchy data for the energy, with the explicit modulus `gmod` of `ugr_cauchy` (B6).
* **D10, canonical class.** `uphi hb φ : HE b` is the class for the canonical carrier
  `canonB φ = nub (root :: supp φ)` and cutoff `cutoff (canonB φ)`.  It does not depend on the
  carrier, the cutoff or the support witness: `uMC_rel`, `uphi_eq` (any admissible `N`, any
  `B ⊇ supp φ`), `uphi_congr` (sources with the same values).  The proof of `uMC_rel` is again the
  derived cross identity: `E₀(u_k − u'_k) = |Egr' − Egr|`, bounded by the Task 05 tails.
* **D11, point values.** On a carrier `B`, the terminal values of the grounded solutions converge to
  the Green potential with an **explicit rational rate** (`ugr_terminal_rate`):
  `|u_k(x) − Green φ x| ≤ 2^{−m} · Krate B φ` for `x ∈ B` and `modulus N m ≤ N + k + 1`.
  It is derived from `Kgr u_k = φ` (Task 05 `wgr_solves`), the Task 04 entry bound `Klim_tail`, the
  left inverse `Ginv_left`, and the uniform bound `|u_k(y)| ≤ 1 + 2(b+1)⟨φ,φ⟩_G` obtained from the
  A3 coercivity (`eval_sq_le`).  Consequently the continuous evaluation of `uphi` at **every**
  address is `ofQ (Green φ x)` (`evalC_uphi`), and the zero-extended grounded solutions converge
  pointwise at every address (`ugr_pointwise`).
* **D10, pairing.** `cpair (uphi φ) (uphi ψ) = ofQ (pairG φ ψ)` (`cpair_uphi`), via the exact finite
  identity `𝓔₀(u^φ_k, u^ψ_k) = Σ_x φ(x) u^ψ_k(x)` and the rate above.
* **D12.** Weak identity `cpair (uphi φ) (embed v) = ofQ (Σ_x φ(x) v(x))` for every `v ∈ F₀(b)`
  (`weak_identity`), and **uniqueness** of the energy-class solution (`weak_unique`), from the
  definiteness of the completed energy (`cnorm2_eq_zero_of_orth`, `cpair_self_eq_zero`).  This is
  uniqueness *in the energy class*; it is distinct from (and consistent with) the nonuniqueness of
  unrestricted pointwise Poisson solutions `Green.poisson_not_unique` (constants have zero energy
  but are not in `H₀^E`: the grounded convention).
-/

open CSR CRing TField TOField FinSum ListOps TreeR
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Green

open FTree Ground Shunt Energy

variable {b : TreeN}

/-! ## The grounded solutions as modulated Cauchy data -/

/-- **Modulated Cauchy data** of the zero-extended grounded solutions. -/
def uMC (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N) (φ : Charge b)
    (hsupp : ∀ z, InL z φ.supp → InL z B.list) : MC (energyForm b) :=
  ⟨fun k => ugr N k B φ, gmod N B φ, fun p i j hi hj => ugr_cauchy hb hN φ hsupp p i j hi hj⟩

/-- The canonical carrier `nub (root :: supp φ)`. -/
def canonB (φ : Charge b) : Terminals b := termOf ([] :: φ.supp) [] (Or.inl rfl)

theorem canonB_supp (φ : Charge b) : ∀ z, InL z φ.supp → InL z (canonB φ).list :=
  fun z h => (mem_nubL z _).mpr (Or.inr h)

/-- **The canonical energy class** `u_φ ∈ H₀^E` of the Green potential of `φ`. -/
def uphi (hb : PathLT TreeN.one b) (φ : Charge b) : HE b :=
  cls (uMC hb (cutoff_admissible (canonB φ)) φ (canonB_supp φ))

/-- If `𝓔₀(w, u) = E₀(u)` then `E₀(u − w) = E₀(w) − E₀(u)`. -/
theorem energy_diff_of_cross {u w : FinPot b} (h : ebil0 w u = energy0 u) :
    energy0 (u.sub w) = energy0 w + -energy0 u := by
  rw [energy0_sub, ebil0_comm, h]
  rw [add_neg_cancel, zero_add, add_comm]

/-- **Carrier and cutoff independence** of the energy class. -/
theorem uMC_rel (hb : PathLT TreeN.one b) {B B' : Terminals b} {N N' : TreeN} (hN : Admissible B N)
    (hN' : Admissible B' N') (φ : Charge b) (hs : ∀ z, InL z φ.supp → InL z B.list)
    (hs' : ∀ z, InL z φ.supp → InL z B'.list) :
    MRel (energyForm b) (uMC hb hN φ hs) (uMC hb hN' φ hs') := fun p => by
  refine ⟨TreeN.maxN (gmod N B φ p) (gmod N' B' φ p), fun n hn => ?_⟩
  have hn1 := TreeN.le_of_maxN_le_left hn
  have hn2 := TreeN.le_of_maxN_le_right hn
  show energy0 ((ugr N n B φ).sub (ugr N' n B' φ)) ≤ eps p * eps p
  cases TreeN.le_or_lt N N' with
  | inl h =>
    have hv : VanishFrom (ugr N n B φ).fn (N' + succ n) :=
      vanishFrom_mono (ugr_vanish hb hN φ hs n) (TreeN.add_le_add_right (succ n) h)
    have hc : ebil0 (ugr N' n B' φ) (ugr N n B φ) = energy0 (ugr N n B φ) := by
      rw [ugr_cross hb hN' φ hs' n _ hv]
      exact (ugr_cross hb hN φ hs n _ (ugr_vanish hb hN φ hs n)).symm
    rw [energy_diff_of_cross hc, ugr_energy hb hN' φ hs' n, ugr_energy hb hN φ hs n]
    exact le_trans (add_le_add_right _ (energy_le_limit hb hN' n φ hs')) (ugr_tail hb hN φ hs hn1)
  | inr h =>
    have hv : VanishFrom (ugr N' n B' φ).fn (N + succ n) :=
      vanishFrom_mono (ugr_vanish hb hN' φ hs' n) (TreeN.add_le_add_right (succ n) (TreeN.le_of_lt h))
    have hc : ebil0 (ugr N n B φ) (ugr N' n B' φ) = energy0 (ugr N' n B' φ) := by
      rw [ugr_cross hb hN φ hs n _ hv]
      exact (ugr_cross hb hN' φ hs' n _ (ugr_vanish hb hN' φ hs' n)).symm
    rw [energy0_sub_comm, energy_diff_of_cross hc, ugr_energy hb hN φ hs n,
      ugr_energy hb hN' φ hs' n]
    exact le_trans (add_le_add_right _ (energy_le_limit hb hN n φ hs)) (ugr_tail hb hN' φ hs' hn2)

/-- **Independence of the carrier, the enumeration and the cutoff.** -/
theorem uphi_eq (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (φ : Charge b) (hs : ∀ z, InL z φ.supp → InL z B.list) : cls (uMC hb hN φ hs) = uphi hb φ :=
  Quotient.sound (uMC_rel hb hN _ φ hs _)

/-- **Independence of the support witness**: sources with the same values have the same class. -/
theorem uphi_congr (hb : PathLT TreeN.one b) {φ ψ : Charge b} (h : ∀ x, φ.fn x = ψ.fn x) :
    uphi hb φ = uphi hb ψ := by
  let C : Terminals b := termOf ([] :: appL φ.supp ψ.supp) [] (Or.inl rfl)
  have hφ : ∀ z, InL z φ.supp → InL z C.list :=
    fun z hz => (mem_nubL z _).mpr (Or.inr (inL_appL_left _ hz))
  have hψ : ∀ z, InL z ψ.supp → InL z C.list :=
    fun z hz => (mem_nubL z _).mpr (Or.inr (inL_appL_right _ hz))
  rw [← uphi_eq hb (cutoff_admissible C) φ hφ, ← uphi_eq hb (cutoff_admissible C) ψ hψ]
  refine Quotient.sound fun k => ⟨TreeN.zero, fun n _ => ?_⟩
  have hf : φ.fn = ψ.fn := funext h
  show energy0 ((zext (cutoff C + succ n) (Ugr (cutoff C) n C φ.fn)).sub
    (zext (cutoff C + succ n) (Ugr (cutoff C) n C ψ.fn))) ≤ eps k * eps k
  rw [hf, energy0_sub_self]
  exact epsq_nonneg k

/-! ## Terminal values: an explicit rate (D11 core) -/

/-- On the terminal carrier the grounded solution takes its terminal values `wgr`. -/
theorem ugr_on_terminal {B : Terminals b} {N : TreeN} (hN : Admissible B N) (k : TreeN)
    (φ : Charge b) {y : Word (Child b)} (hy : InL y B.list) :
    (ugr N k B φ).fn y = wgr N k B φ.fn y := by
  have hN' := admissible_succ hN k
  have hyT := terminal_mem_Tfull hN' hy
  rw [show (ugr N k B φ).fn y = Ugr N k B φ.fn y from zext_on hyT]
  have hspec := harm_spec (Tfull b (N + succ k)) (gP_nonempty B (N + succ k) hN')
    (gData B (wgr N k B φ.fn))
  show harm (Tfull b (N + succ k)) (gP B.memB (N + succ k)) (gData B (wgr N k B φ.fn)) y = _
  rw [hspec.1 y hyT (gP_of_P (Terminals.memB_true hy))]
  unfold gData
  rw [Terminals.memB_true hy, ind_true, one_mul]

theorem abs_sumL_le {α : Type} (l : List α) (f : α → QStar) :
    abs (sumL l f) ≤ sumL l (fun x => abs (f x)) := by
  induction l with
  | nil => rw [sumL_nil, sumL_nil, abs_zero]; exact TOField.le_refl _
  | cons a l ih => exact le_trans (abs_add _ _) (add_le_add_left _ ih)

/-- The number of terminals. -/
def cardB (B : Terminals b) : QStar := sumL B.list (fun _ => 𝟙)

/-- The uniform bound `1 + 2(b+1)⟨φ,φ⟩_G` on the values of the grounded solutions. -/
def Wbound (b : TreeN) (φ : Charge b) : QStar := 𝟙 + cUp b * pairG φ φ

/-- `Σ_{x,z ∈ B} |G_B(x,z)|`. -/
def Gabs (B : Terminals b) : QStar := sumL B.list (fun x => sumL B.list (fun z => abs (Ginv B x z)))

/-- **The explicit rate constant.** -/
def Krate (B : Terminals b) (φ : Charge b) : QStar := Gabs B * (cardB B * Wbound b φ)

theorem Wbound_nonneg (hb : PathLT TreeN.one b) (φ : Charge b) : 𝟘 ≤ Wbound b φ := by
  have hp : 𝟘 ≤ pairG φ φ := by
    have h := energy_le_limit hb (cutoff_admissible (canonB φ)) TreeN.zero φ (canonB_supp φ)
    rw [← ugr_energy hb (cutoff_admissible (canonB φ)) φ (canonB_supp φ)] at h
    exact TOField.le_trans (energy0_nonneg _) h
  have h := add_le_add_left (𝟙 : QStar) (mul_nonneg (TOField.le_of_lt (cUp_pos b)) hp)
  rw [add_zero] at h
  exact TOField.le_trans zero_le_one h

theorem cardB_nonneg (B : Terminals b) : 𝟘 ≤ cardB B := sumL_nonneg fun _ _ => zero_le_one

theorem Gabs_nonneg (B : Terminals b) : 𝟘 ≤ Gabs B :=
  sumL_nonneg fun _ _ => sumL_nonneg fun _ _ => abs_nonneg _

section Rate

variable (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
  (φ : Charge b) (hsupp : ∀ z, InL z φ.supp → InL z B.list)

include hb hN hsupp

/-- Uniform bound on the terminal values of the grounded solutions. -/
theorem wgr_bound (k : TreeN) {y : Word (Child b)} (hy : InL y B.list) :
    abs (wgr N k B φ.fn y) ≤ Wbound b φ := by
  refine abs_le_one_add_of_sq_le ?_
  rw [← ugr_on_terminal hN k φ hy]
  refine le_trans (eval_sq_le hb _ y) (mul_le_mul_of_nonneg_left (le_of_lt (cUp_pos b)) ?_)
  rw [ugr_energy hb hN φ hsupp k]
  exact energy_le_limit hb hN k φ hsupp

omit hN hsupp in
/-- `G_B` is a left inverse of `Klim B` on the carrier. -/
theorem mv_Ginv_Klim (w : Word (Child b) → QStar) {x : Word (Child b)} (hx : InL x B.list) :
    mv B (Ginv B) (mv B (Klim B) w) x = w x := by
  unfold mv
  rw [sumL_congr (g := fun z => sumL B.list (fun y => Ginv B x z * Klim B z y * w y)) (fun z _ => by
    rw [← sumL_mul_left]
    exact sumL_congr fun y _ => (mul_assoc _ _ _).symm), sumL_swap]
  rw [sumL_congr (g := fun y => pt x y * w y) (fun y hy => by
    rw [sumL_mul_right, Ginv_left hb B hx hy, pt_comm])]
  exact sumL_pt_mem B.nodup hx w

/-- **Explicit rate at the terminals**: `|u_k(x) − Green φ x| ≤ 2^{−m} · Krate B φ`. -/
theorem ugr_terminal_rate {x : Word (Child b)} (hx : InL x B.list) {m k : TreeN}
    (hk : PathLE (modulus N m) (N + succ k)) :
    abs ((ugr N k B φ).fn x + -Green φ x) ≤ eps m * Krate B φ := by
  let w := wgr N k B φ.fn
  let r : Word (Child b) → QStar := fun y => mv B (Klim B) w y + -φ.fn y
  have hr : ∀ y, InL y B.list →
      r y = sumL B.list (fun z => (Klim B y z + -Kgr (N + succ k) B y z) * w z) := by
    intro y hy
    show mv B (Klim B) w y + -φ.fn y = _
    rw [← wgr_solves hb hN k φ.fn y hy]
    unfold mv
    rw [← sumL_neg, ← sumL_add]
    exact sumL_congr fun z _ => by rw [right_distrib, neg_mul]
  have hdiff : (ugr N k B φ).fn x + -Green φ x = mv B (Ginv B) r x := by
    rw [ugr_on_terminal hN k φ hx, Green_eq_mv hb φ hsupp hx]
    show w x + -mv B (Ginv B) φ.fn x = mv B (Ginv B) (fun y => mv B (Klim B) w y + -φ.fn y) x
    rw [mv_sub, mv_Ginv_Klim hb w hx]
  have hrb : ∀ y, InL y B.list → abs (r y) ≤ eps m * (cardB B * Wbound b φ) := by
    intro y hy
    rw [hr y hy]
    refine le_trans (abs_sumL_le _ _) ?_
    unfold cardB
    rw [← sumL_mul_right, ← sumL_mul_left]
    refine sumL_le fun z hz => ?_
    rw [abs_mul, one_mul]
    refine mul_le_mul (abs_nonneg _) ?_ (abs_nonneg _) (wgr_bound hb hN φ hsupp k hz)
    rw [abs_sub_comm]
    exact Klim_tail hb hN hy hz m (N + succ k) hk
  rw [hdiff]
  unfold mv
  refine le_trans (abs_sumL_le _ _) ?_
  have hx1 : sumL B.list (fun z => abs (Ginv B x z)) ≤ Gabs B :=
    single_le_sumL (f := fun x => sumL B.list (fun z => abs (Ginv B x z)))
      (fun _ _ => sumL_nonneg fun _ _ => abs_nonneg _) hx
  refine le_trans (sumL_le (g := fun z => abs (Ginv B x z) * (eps m * (cardB B * Wbound b φ)))
    fun z hz => ?_) ?_
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_nonneg _) (hrb z hz)
  · rw [sumL_mul_right]
    unfold Krate
    have hE : 𝟘 ≤ eps m * (cardB B * Wbound b φ) :=
      mul_nonneg (eps_nonneg m) (mul_nonneg (cardB_nonneg B) (Wbound_nonneg hb φ))
    refine TOField.le_trans (mul_le_mul_of_nonneg_right hE hx1) (TOField.le_of_eq ?_)
    generalize eps (K := QStar) m = e
    generalize Gabs B = G
    generalize cardB B * Wbound b φ = W
    exact mul_left_comm _ _ _

/-- Dyadic index for the rate. -/
def rateIdx (B : Terminals b) (φ : Charge b) (j : TreeN) : TreeN := archBound (Krate B φ) + j

omit hb hN hsupp in
theorem eps_rate_le {K : QStar} (j : TreeN) : eps (archBound K + j) * K ≤ eps j := by
  match lt_or_le K 𝟘 with
  | Or.inl h =>
    exact le_trans (le_of_lt (by
      have h2 := mul_le_mul_of_nonneg_left (eps_nonneg (archBound K + j)) (le_of_lt h)
      rw [mul_zero] at h2
      exact lt_of_le_of_lt h2 (eps_pos j))) (TOField.le_refl _)
  | Or.inr h =>
    have hS : K ≤ natCast (twoPow (archBound K)) :=
      le_trans (le_archBound _) (natCast_le (TreeN.le_of_lt (lt_twoPow _)))
    rw [eps_add, mul_comm (eps (archBound K)), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left (eps_nonneg j)
      (mul_le_mul_of_nonneg_left (eps_nonneg _) hS)) ?_
    rw [mul_comm (eps (archBound K)), natCast_twoPow_mul_eps, mul_one]
    exact TOField.le_refl _

/-- **Pointwise convergence at the terminals**, as Cauchy equivalence with explicit tails. -/
theorem ugr_terminal_conv {x : Word (Child b)} (hx : InL x B.list) :
    SeqEquiv (fun k => (ugr N k B φ).fn x) (fun _ => Green φ x) := fun j =>
  ⟨modulus N (rateIdx B φ j), fun k hk => le_trans (ugr_terminal_rate hb hN φ hsupp hx
    (TreeN.le_trans hk (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self k))
      (TreeN.le_add_left _ _)))) (eps_rate_le j)⟩

end Rate

/-! ## D11: point values of the energy class -/

/-- **D11**: the continuous evaluation of `u_φ` at every address is the Task 05 Green potential. -/
theorem evalC_uphi (hb : PathLT TreeN.one b) (φ : Charge b) (x : Word (Child b)) :
    evalC (energy_evalBound hb) (uphi hb φ) x = ofQ (Green φ x) := by
  let C : Terminals b := termOf ([] :: x :: φ.supp) [] (Or.inl rfl)
  have hs : ∀ z, InL z φ.supp → InL z C.list :=
    fun z hz => (mem_nubL z _).mpr (Or.inr (Or.inr hz))
  have hx : InL x C.list := (mem_nubL x _).mpr (Or.inr (Or.inl rfl))
  rw [← uphi_eq hb (cutoff_admissible C) φ hs, evalC_cls]
  exact mkR_sound (ugr_terminal_conv hb (cutoff_admissible C) φ hs hx)

/-- **Pointwise convergence at every address** of the zero-extended grounded solutions to the
Green potential (any admissible carrier `B ⊇ supp φ`, any cutoff). -/
theorem ugr_pointwise (hb : PathLT TreeN.one b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    (φ : Charge b) (hs : ∀ z, InL z φ.supp → InL z B.list) (x : Word (Child b)) :
    SeqEquiv (fun k => (ugr N k B φ).fn x) (fun _ => Green φ x) := by
  have h := evalC_uphi hb φ x
  rw [← uphi_eq hb hN φ hs, evalC_cls] at h
  exact mkR_exact (a := evalCSeq (energy_evalBound hb) (uMC hb hN φ hs) x) (b := constSeq _) h

/-! ## D10: the completed energy pairing of two Green classes -/

/-- **D10**: `𝓔(u_φ, u_ψ) = ⟨φ, ψ⟩_G` in `TreeRStar`. -/
theorem cpair_uphi (hb : PathLT TreeN.one b) (φ ψ : Charge b) :
    cpair (uphi hb φ) (uphi hb ψ) = ofQ (pairG φ ψ) := by
  let C : Terminals b := termOf ([] :: appL φ.supp ψ.supp) [] (Or.inl rfl)
  have hφ : ∀ z, InL z φ.supp → InL z C.list :=
    fun z hz => (mem_nubL z _).mpr (Or.inr (inL_appL_left _ hz))
  have hψ : ∀ z, InL z ψ.supp → InL z C.list :=
    fun z hz => (mem_nubL z _).mpr (Or.inr (inL_appL_right _ hz))
  let N := cutoff C
  have hN : Admissible C N := cutoff_admissible C
  rw [← uphi_eq hb hN φ hφ, ← uphi_eq hb hN ψ hψ, cpair_cls]
  refine mkR_sound fun j => ?_
  let Φ := sumL (nubL φ.supp) (fun x => abs (φ.fn x))
  let K := Krate C ψ * Φ
  refine ⟨modulus N (archBound K + j), fun k hk => ?_⟩
  have hk' : PathLE (modulus N (archBound K + j)) (N + succ k) :=
    TreeN.le_trans hk (TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self k)) (TreeN.le_add_left _ _))
  show abs (ebil0 (ugr N k C φ) (ugr N k C ψ) + -pairG φ ψ) ≤ eps j
  rw [ugr_cross hb hN φ hφ k _ (ugr_vanish hb hN ψ hψ k)]
  unfold srcPair pairG
  rw [← sumL_neg, ← sumL_add]
  refine TOField.le_trans (abs_sumL_le _ _) (TOField.le_trans ?_ (eps_rate_le (K := K) j))
  have hsum : sumL (nubL φ.supp) (fun x => abs (φ.fn x * (ugr N k C ψ).fn x + -(φ.fn x * Green ψ x)))
      ≤ sumL (nubL φ.supp) (fun x => abs (φ.fn x) * (eps (archBound K + j) * Krate C ψ)) := by
    refine sumL_le fun x hx => ?_
    have hxC : InL x C.list := hφ x ((mem_nubL x _).mp hx)
    rw [← mul_neg, ← left_distrib, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_nonneg _) (ugr_terminal_rate hb hN ψ hψ hxC hk')
  refine TOField.le_trans hsum (TOField.le_of_eq ?_)
  rw [sumL_mul_right]
  show Φ * (eps (archBound K + j) * Krate C ψ) = eps (archBound K + j) * (Krate C ψ * Φ)
  generalize eps (K := QStar) (archBound K + j) = e
  generalize Krate C ψ = R
  generalize Φ = F
  rw [mul_comm R F]
  exact mul_left_comm F e R

/-- The completed energy of `u_φ` is the Green pairing `⟨φ, φ⟩_G` (= the limit of the finite
grounded energies of Task 05). -/
theorem cnorm2_uphi (hb : PathLT TreeN.one b) (φ : Charge b) :
    cnorm2 (uphi hb φ) = ofQ (pairG φ φ) := cpair_uphi hb φ φ

/-! ## D12: weak identity and uniqueness in the energy class -/

/-- **Weak energy identity**: `𝓔(u_φ, v) = Σ_x φ(x) v(x)` for every finitely supported `v`. -/
theorem weak_identity (hb : PathLT TreeN.one b) (φ : Charge b) (v : FinPot b) :
    cpair (uphi hb φ) (Energy.embed (energyForm b) v) = ofQ (srcPair φ v.fn) := by
  let B := canonB φ
  let N := cutoff B
  have hN : Admissible B N := cutoff_admissible B
  show mkR (MC.pairCSeq (uMC hb hN φ (canonB_supp φ)) (MC.const _ v)) = mkR (constSeq _)
  refine mkR_sound (seqEquiv_of_eventually_eq v.dep fun n hn => ?_)
  show ebil0 (ugr N n B φ) v = srcPair φ v.fn
  refine ugr_cross hb hN φ (canonB_supp φ) n v (vanishFrom_mono v.vanishFrom ?_)
  exact TreeN.le_trans (succ_le_succ' hn) (TreeN.le_add_left _ _)

/-- **Uniqueness of the energy-class solution**: an element of `H₀^E` satisfying the weak identity
against all of `F₀(b)` is `u_φ`. -/
theorem weak_unique (hb : PathLT TreeN.one b) (φ : Charge b) (z : HE b)
    (hz : ∀ v : FinPot b, cpair z (Energy.embed (energyForm b) v) = ofQ (srcPair φ v.fn)) :
    z = uphi hb φ := by
  refine Quotient.ind (motive := fun z => (∀ v : FinPot b, cpair z (Energy.embed (energyForm b) v) =
    ofQ (srcPair φ v.fn)) → z = uphi hb φ) (fun Z hZ => ?_) z hz
  let U := uMC hb (cutoff_admissible (canonB φ)) φ (canonB_supp φ)
  let W := MC.sub Z U
  have horth : ∀ v : FinPot b, cpair (cls W) (Energy.embed (energyForm b) v) = 𝟘 := by
    intro v
    show cpair (Comp.add (cls Z) (Comp.neg (cls U))) (Energy.embed (energyForm b) v) = 𝟘
    have hZ' : cpair (cls Z) (Energy.embed (energyForm b) v) = ofQ (srcPair φ v.fn) := hZ v
    rw [cpair_add_left, cpair_neg_left, hZ']
    have hU := weak_identity hb φ v
    change cpair (cls U) (Energy.embed (energyForm b) v) = _ at hU
    rw [hU, add_neg_cancel]
  have h0 := (cpair_self_eq_zero W).mp (cnorm2_eq_zero_of_orth W horth)
  have hr := (cls_eq_iff _ _).mp h0
  refine Quotient.sound fun k => ?_
  obtain ⟨N, hN⟩ := hr k
  refine ⟨N, fun n hn => ?_⟩
  have h2 := hN n hn
  have e : FinPot.Eqv ((W.seq n).sub FinPot.zero) ((Z.seq n).sub (U.seq n)) := fun x => by
    show (Z.seq n).fn x + -(U.seq n).fn x + -𝟘 = (Z.seq n).fn x + -(U.seq n).fn x
    rw [neg_zero, add_zero]
  change (energyForm b).sq ((W.seq n).sub FinPot.zero) ≤ _ at h2
  rw [(energyForm b).sq_congr e] at h2
  exact h2

end Green

end LocalStar
end
