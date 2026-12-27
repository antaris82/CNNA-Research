import Phase3_0271.FrontArrival

/-!
Derive the integer separation from a first-arrival experiment and test scope.
The timed response depends on the word. Even an isometric finite-speed
autonomous CL-291 operator can leave every cell beyond one step silent forever.
-/

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId Energy
open CNNA.PaperFO6Concurrent CNNA.SixArm CNNA.TreeCellCoordinates CNNA.OmegaCellTreeN
open CNNA.PaperFNativeSampling
namespace CNNA.PaperEFront

local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "U" => r173RotationOne
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "rad" => TreeZ.absN
local notation "Zₙ" => TreeZ.ofN
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

variable {p : N} {c : Site} {T R : H p → H p}

theorem first_unique {X : TreeN → H p} {i : TreeZ} {m n : TreeN}
    (hm : First p c X i m) (hn : First p c X i n) : m = n := by
    rcases TreeN.le_or_lt m n with he | he
    · rcases TreeN.eq_or_lt_of_le he with he | he
      · exact he
      · exact False.elim (hm.2 (hn.1 m he))
    · exact False.elim (hn.2 (hm.1 n he))

theorem first_origin (p : N) (c : Site) (T : H p → H p) (j : TreeZ) :
    First p c (travel T (atom p c j U)) j o := by
    constructor
    · intro n hn
      exact False.elim (TreeN.not_lt_of_le (.zero_le n) hn)
    · change cell p c (atom p c j U) j ≠ czero
      rw [atom_same]
      intro he
      have h₁ : (𝟙 : TreeR QStar) = 𝟘 := congrArg Prod.fst he
      have h₂ : (𝟘 : TreeR QStar) < 𝟙 := TreeR.zero_lt_one
      rw [h₁] at h₂
      exact TreeR.lt_irrefl _ h₂

/-- Recognition from cell observations including the origin. No timing offset. -/
theorem first_iff {b : TreeN} (hh : Native p c (coin b) (coin b) T R)
    (j i : TreeZ) (n : TreeN) :
    First p c (travel T (atom p c j U)) i n ↔ n = rad (i+ -j) := by
    have he : j+(i+ -j) = i := by rw [← add_assoc,add_comm j i,add_assoc,add_neg_cancel,add_zero]
    have h : First p c (travel T (atom p c j U)) i (rad (i+ -j)) := by
      cases TreeZ.sign (i+ -j) with
      | zero he' =>
        rw [he',add_zero] at he
        rw [he',← TreeZ.ofN_zero,TreeZ.absN_ofN,← he]
        exact first_origin _ _ _ _
      | pos a he' =>
        rw [he'] at he
        rw [he',TreeZ.absN_ofN,← he]
        apply right_first hh _ _ _ (TreeN.zero_lt_succ _) (coin_real b) (coin_real b)
        rw [r173Rotation_mul_one]
        exact coin_real b
      | neg a he' =>
        rw [he'] at he
        rw [he',TreeZ.absN_neg,TreeZ.absN_ofN,← he]
        apply left_first hh _ _ _ (TreeN.zero_lt_succ _) (coin_real b) (coin_real b)
        rw [r173Rotation_mul_one]
        exact coin_imag b
    exact ⟨fun hn => first_unique hn h,fun hn => hn.symm ▸ h⟩

/-- All source positions share the same calibrated arrival metric. -/
theorem distance_exists (p : N) (c : Site) (b : TreeN) :
    ∃ T R : H p → H p, Native p c (coin b) (coin b) T R ∧
      ∀ (j i : TreeZ) (n : TreeN),
        First p c (travel T (atom p c j U)) i n ↔ n = rad (i+ -j) := by
    obtain ⟨T,R,h,_⟩ := native_exists p c b
    exact ⟨T,R,h,first_iff h⟩

theorem reflect_twice (f : Profile) (i : TreeZ) :
    evolve quarter U (evolve quarter U f) i = (-(f i).1,-(f i).2) := by
    rw [no_clock,no_clock,no_clock,prev_next,next_prev]
    simp only [quarter,r173RotationMul,zero_mul,one_mul,zero_add,add_zero]

theorem trapped (hh : Native p c quarter U T R) (j : TreeZ) (q : C) (n : TreeN) :
    supported (s o) (pulse p c T j q n) := by
    suffices he : supported (s o) (pulse p c T j q n) ∧
      supported (s o) (pulse p c T j q (s n)) from he.1
    induction n with
    | nil =>
      exact ⟨fun i hi => outside hh j q o i (TreeN.lt_trans (TreeN.zero_lt_succ _) hi),
          outside hh j q (s o)⟩
    | cons hd n ih =>
      cases hd
      refine ⟨ih.2,?_⟩
      change supported (s o) (pulse p c T j q (s (s n)))
      intro i hi
      rw [pulse_step hh,pulse_step hh,reflect_twice,ih.1 i hi]
      change (-(𝟘 : TreeR QStar),-(𝟘 : TreeR QStar)) = czero
      rw [neg_zero]
      rfl

/-- Same address chart and autonomous existence theorem, no remote arrival. -/
theorem trapped_exists (p : N) (c : Site) :
    ∃ T R : H p → H p, Native p c quarter U T R ∧
      ∀ (j : TreeZ) (q : C) (n : TreeN) (i : TreeZ), s o <ₚ rad (i+ -j) →
        cell p c (travel T (atom p c j q) n) i = czero := by
    obtain ⟨T,R,h⟩ := CNNA.CellGlobalOrbit.autonomous_exists p c _ _ quarter_unit r173Rotation_one_unit
    have hh : Native p c quarter U T R := h
    refine ⟨T,R,hh,?_⟩
    intro j q n i hi
    have he := trapped hh j q n (i+ -j) hi
    unfold pulse at he
    rw [← add_assoc,add_comm j i,add_assoc,add_neg_cancel,add_zero] at he
    exact he

/-- If the entire initial profile is translated, every cell history shifts
by the same amount. Uses the actual autonomous operator at each step. -/
theorem translated {z v : C} (hh : Native p c z v T R) (x y : H p) (a : TreeZ)
    (hxy : ∀ i, cell p c y i = cell p c x (a+i)) (n : TreeN) :
    ∀ i, cell p c (travel T y n) i = cell p c (travel T x n) (a+i) := by
    induction n with
    | nil => exact hxy
    | cons hd n ih =>
      intro i
      rw [travel,travel,hh.2.2.2.1,hh.2.2.2.1,funext ih,shift]

/-- Every single-source experiment admits such translates. -/
theorem relocated {z v : C} (hh : Native p c z v T R)
    (j a : TreeZ) (q : C) (n : TreeN) (i : TreeZ) :
    cell p c (travel T (atom p c j q) n) i =
      cell p c (travel T (atom p c (a+j) q) n) (a+i) := by
    apply translated hh
    intro k
    by_cases hk : k = j
    · rw [hk,atom_same,atom_same]
    · rw [atom_off p c j q k hk,atom_off p c (a+j) q (a+k)
        (fun e => hk (CRing.add_left_cancel e))]

/-- A time series on a single homogeneous probe can identify a path length.
Translations of the whole launch/receiver pair give identical time series. -/
theorem undetermined_position {z v : C} (hh : Native p c z v T R)
    (j i : TreeZ) (q : C) :
    ∃ k l : TreeZ, k ≠ j ∧ l ≠ i ∧
      ∀ n : TreeN, cell p c (travel T (atom p c j q) n) i =
        cell p c (travel T (atom p c k q) n) l := by
    have ne (u : TreeZ) : 𝟙+u ≠ u := by
      intro he
      have h₀ : (𝟙 : TreeZ) = 𝟘 := CRing.add_right_cancel (he.trans (CSR.zero_add _).symm)
      have h₁ := congrArg TreeZ.absN h₀
      change s o = o at h₁
      cases h₁
    exact ⟨𝟙+j,𝟙+i,ne j,ne i,fun n => relocated hh j 𝟙 q n i⟩

end CNNA.PaperEFront
