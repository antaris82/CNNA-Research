import Phase3_0268.CellGlobalOrbit
import Phase3_0250.CL160NativeSamplingMoment

/-!
Arrival of a single pulse on the full autonomous CL-291 operator.
A cell is a pair of existing orthogonal Haar coordinates. All times are step counts.
A nonvanishing front is a signal at a cell, with no detector or threshold postulate.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.CellLayerLimit CNNA.CellNamedLayer CNNA.CellLayerInverse CNNA.CellAutonomousStep
open CNNA.CellGlobalOrbit
open CNNA.PaperFNativeSampling
namespace CNNA.PaperEFront

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "G" => r173RotationUnit
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "D" => r73HaarSqDist
local notation "conv" => OmegaHaarCompletionConverges
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "rad" => TreeZ.absN
local notation "Zₙ" => TreeZ.ofN
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable (p : N) (c : Site)

/-- The whole CL-291 conclusion, including the unique infinite-volume limit. -/
def Native (z v : C) (T R : H p → H p) : Prop :=
    (∀ x, R (T x) = x ∧ T (R x) = x) ∧
    (∀ x y, D p (T x) (T y) = D p x y) ∧
    (∀ x, conv p (fun w => word p c w z v x) (T x)) ∧
    (∀ x j, cell p c (T x) j = evolve z v (cell p c x) j) ∧
    (∀ S : H p → H p, (∀ x, conv p (fun w => word p c w z v x) (S x)) → S = T)

def travel {X : Type} (T : X → X) (x : X) : TreeN → X
  | [] => x
  | _::n => T (travel T x n)

/-- At the same cell for all times. No condition on later returns. -/
def First (X : TreeN → H p) (site : TreeZ) (d : TreeN) : Prop :=
    (∀ n, n <ₚ d → cell p c (X n) site = czero) ∧ cell p c (X d) site ≠ czero

def pulse (T : H p → H p) (j : TreeZ) (q : C) (n : TreeN) : Profile :=
    fun i => cell p c (travel T (atom p c j q) n) (j+i)

theorem shift (z v : C) (f : Profile) (j i : TreeZ) :
    evolve z v (fun k => f (j+k)) i = evolve z v f (j+i) := by
    unfold evolve channels
    rw [next_prev,next_prev,add_assoc,add_assoc]

variable {p c} {z v : C} {T R : H p → H p} (h : Native p c z v T R)
include h

theorem pulse_step (j : TreeZ) (q : C) (n : TreeN) :
    pulse p c T j q (s n) = evolve z v (pulse p c T j q n) := by
    funext i
    unfold pulse
    rw [shift]
    exact h.2.2.2.1 _ _

theorem outside (j : TreeZ) (q : C) (n : TreeN) :
    supported n (pulse p c T j q n) := by
    induction n with
    | nil =>
      intro i hi
      apply atom_off
      intro he
      have ei : i = 𝟘 := CRing.add_left_cancel (he.trans (CSR.add_zero _).symm)
      rw [ei,← TreeZ.ofN_zero,TreeZ.absN_ofN] at hi
      exact TreeN.lt_irrefl o hi
    | cons hd n ih =>
      cases hd
      change supported (s n) (pulse p c T j q (s n))
      rw [pulse_step h]
      exact finite_speed _ _ _ _ ih

omit h

private theorem inc (n : TreeN) : Zₙ (s n) = Zₙ n+𝟙 := by
    rw [← TreeN.add_one,TreeZ.ofN_add,TreeZ.ofN_one]

private theorem dec (n : TreeN) : -Zₙ (s n) = -Zₙ n+ -𝟙 := by
    rw [inc,neg_add]

private theorem plus_blank {n d : TreeN} {f : Profile} (hf : supported n f) (hn : n <ₚ d) :
    f (Zₙ d) = czero :=
    hf _ (by rw [TreeZ.absN_ofN]; exact hn)

private theorem minus_blank {n d : TreeN} {f : Profile} (hf : supported n f) (hn : n <ₚ d) :
    f (-Zₙ d) = czero :=
    hf _ (by rw [TreeZ.absN_neg,TreeZ.absN_ofN]; exact hn)

/-- No path through the interior can cancel either leading component. -/
theorem front_step (z v : C) {n : TreeN} {f : Profile} (hf : supported n f) :
    evolve z v f (Zₙ (s n)) = (v.1 * (M z (f (Zₙ n))).1,𝟘) ∧
    evolve z v f (-Zₙ (s n)) = (𝟘,v.1 * (M z (f (-Zₙ n))).2) := by
    have h₁ := TreeN.lt_succ_self n
    have h₂ := TreeN.lt_trans h₁ (TreeN.lt_succ_self _)
    have er : Zₙ (s n)+ -𝟙 = Zₙ n := by rw [inc,next_prev]
    have el : -Zₙ (s n)+𝟙 = -Zₙ n := by rw [dec,prev_next]
    constructor
    · unfold evolve channels
      rw [next_prev,er,← inc,plus_blank hf h₁,plus_blank hf h₂,cmul_zero]
      change (v.1 * (M z (f (Zₙ n))).1 + -(v.2*𝟘),(M v czero).2) = _
      rw [mul_zero,neg_zero,add_zero,cmul_zero]
      rfl
    · unfold evolve channels
      rw [next_prev,el,← dec,minus_blank hf h₁,minus_blank hf h₂,cmul_zero]
      change ((M v czero).1,v.2*𝟘 + v.1 * (M z (f (-Zₙ n))).2) = _
      rw [mul_zero,zero_add,cmul_zero]
      rfl

def gain (r x : F) : TreeN → F
  | [] => x
  | _::n => r * gain r x n

theorem gain_ne {r x : F} (hr : r ≠ 𝟘) (hx : x ≠ 𝟘) (n : TreeN) : gain r x n ≠ 𝟘 := by
    induction n with
    | nil => exact hx
    | cons hd n ih => exact TreeR.mul_ne_zero' hr ih

include h

theorem fronts (j : TreeZ) (q : C) (n : TreeN) :
    pulse p c T j q (s n) (Zₙ (s n)) =
      (gain (v.1*z.1) (v.1*(M z q).1) n,𝟘) ∧
    pulse p c T j q (s n) (-Zₙ (s n)) =
      (𝟘,gain (v.1*z.1) (v.1*(M z q).2) n) := by
    induction n with
    | nil =>
      have he : pulse p c T j q o (Zₙ o) = q := by
        unfold pulse
        rw [TreeZ.ofN_zero,add_zero]
        exact atom_same _ _ _ _
      have hl : -Zₙ o = Zₙ o := by rw [TreeZ.ofN_zero,neg_zero]
      have hh := front_step z v (outside h j q o)
      rw [hl,he] at hh
      rw [pulse_step h]
      exact hh
    | cons hd n ih =>
      cases hd
      have hh := front_step z v (outside h j q (s n))
      rw [ih.1,ih.2] at hh
      rw [pulse_step h]
      simp only [r173RotationMul,mul_zero,neg_zero,add_zero,zero_add,← mul_assoc] at hh
      exact hh

theorem right_first (j : TreeZ) (q : C) (a : TreeN) (ha : o <ₚ a)
    (hz : z.1 ≠ 𝟘) (hv : v.1 ≠ 𝟘) (hq : (M z q).1 ≠ 𝟘) :
    First p c (travel T (atom p c j q)) (j+Zₙ a) a := by
    refine ⟨fun n hn => plus_blank (outside h j q n) hn,?_⟩
    cases a with
    | nil => exact False.elim (TreeN.lt_irrefl o ha)
    | cons hd n =>
      cases hd
      change pulse p c T j q (s n) (Zₙ (s n)) ≠ czero
      rw [(fronts h j q n).1]
      intro he
      exact gain_ne (TreeR.mul_ne_zero' hv hz) (TreeR.mul_ne_zero' hv hq) n
        (congrArg Prod.fst he)

theorem left_first (j : TreeZ) (q : C) (d : TreeN) (hd : o <ₚ d)
    (hz : z.1 ≠ 𝟘) (hv : v.1 ≠ 𝟘) (hq : (M z q).2 ≠ 𝟘) :
    First p c (travel T (atom p c j q)) (j+ -Zₙ d) d := by
    refine ⟨fun n hn => minus_blank (outside h j q n) hn,?_⟩
    cases d with
    | nil => exact False.elim (TreeN.lt_irrefl o hd)
    | cons hd n =>
      cases hd
      change pulse p c T j q (s n) (-Zₙ (s n)) ≠ czero
      rw [(fronts h j q n).2]
      intro he
      exact gain_ne (TreeR.mul_ne_zero' hv hz) (TreeR.mul_ne_zero' hv hq) n
        (congrArg Prod.snd he)

omit h
variable (p c)

theorem coin_real (b : TreeN) : (coin b).1 ≠ 𝟘 := by
    change cl104A b ≠ 𝟘
    intro he
    have hp := native_outlet_amplitude_pos b
    rw [he] at hp
    exact TreeR.lt_irrefl _ hp

theorem coin_imag (b : TreeN) : (coin b).2 ≠ 𝟘 := by
    change -cl104Beta b ≠ 𝟘
    intro he
    apply cl104_beta_ne_zero b
    rw [← neg_neg (cl104Beta b),he,neg_zero]

/-- One operator for all sources and all pairs of strictly positive distances.
The two readouts are taken on the same orbit. The coin is the inverse actual
CL-104 two-tick rotor, in both CL-291 layers. -/
theorem native_exists (b : TreeN) :
    ∃ T R : H p → H p, Native p c (coin b) (coin b) T R ∧
      ∀ (j : TreeZ) (a d : TreeN), o <ₚ a → o <ₚ d →
        First p c (travel T (atom p c j U)) (j+Zₙ a) a ∧
        First p c (travel T (atom p c j U)) (j+ -Zₙ d) d := by
    obtain ⟨T,R,h⟩ := autonomous_exists p c _ _ (coin_unit b) (coin_unit b)
    have hn : Native p c (coin b) (coin b) T R := h
    refine ⟨T,R,hn,?_⟩
    intro j a d ha hd
    refine ⟨right_first hn j U a ha (coin_real b) (coin_real b) ?_,
            left_first hn j U d hd (coin_real b) (coin_real b) ?_⟩
    · rw [r173Rotation_mul_one]
      exact coin_real b
    · rw [r173Rotation_mul_one]
      exact coin_imag b

variable {p c}

/-- Two unit parameters in the CL-291 word still give a transport step. -/
theorem transport (hh : Native p c U U T R) (x : H p) (j : TreeZ) (n : TreeN) :
    cell p c (travel T x n) j =
      ((cell p c x (j+ -Zₙ n)).1,(cell p c x (j+Zₙ n)).2) := by
    induction n generalizing j with
    | nil =>
      change cell p c x j = ((cell p c x (j+ -Zₙ o)).1,(cell p c x (j+Zₙ o)).2)
      rw [TreeZ.ofN_zero,neg_zero,add_zero]
    | cons hd n ih =>
      cases hd
      have hh' (q : C) : M U q = q := by rw [r173Rotation_mul_comm,r173Rotation_mul_one]
      rw [travel,hh.2.2.2.1,no_clock,hh',hh',ih,ih]
      have hr : Zₙ (s n) = 𝟙 + Zₙ n := (inc n).trans (add_comm _ _)
      change ((cell p c x (j+ -𝟙+ -Zₙ n)).1,(cell p c x (j+𝟙+Zₙ n)).2) =
        ((cell p c x (j+ -Zₙ (s n))).1,(cell p c x (j+Zₙ (s n))).2)
      rw [hr,neg_add,add_assoc,add_assoc]

variable (p c)

/-- The undispersed alternative, equally on the full autonomous carrier. -/
theorem ballistic_exists :
    ∃ T R : H p → H p, Native p c U U T R ∧
      ∀ (x : H p) (j : TreeZ) (n : TreeN),
         cell p c (travel T x n) j =
          ((cell p c x (j+ -Zₙ n)).1,(cell p c x (j+Zₙ n)).2) := by
    obtain ⟨T,R,h⟩ := autonomous_exists p c U U r173Rotation_one_unit r173Rotation_one_unit
    have hn : Native p c U U T R := h
    exact ⟨T,R,hn,transport hn⟩

end CNNA.PaperEFront
