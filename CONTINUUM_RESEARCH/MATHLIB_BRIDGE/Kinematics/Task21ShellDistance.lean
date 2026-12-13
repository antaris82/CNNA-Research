import Kinematics.CompatibilityImports
import Kinematics.Task21ShellSeparation

/-!
# Task 21, §§4–5 : the candidate separation `δ(x,y) = arcosh B(x,y)` and its metric axioms

Given §3 (`Task21.BS_ge_one`, `Task21.BS_eq_one_iff`) the real number `arcosh B(x,y)` is
defined for all pairs of shell points, and

* `δ ≥ 0`,
* `δ(x,y) = 0 ↔ x = y`,
* `δ(x,y) = δ(y,x)`

are immediate.  The substantial statement of this module is the **intrinsic triangle
inequality**.  It is obtained from the Lorentz structure alone:  decomposing `x` and `z`
along the tangent space at `y`,

`x = B(y,x) y + u`,  `z = B(y,z) y + v`,  `u,v ∈ T_y𝓗`,

gives the exact identity `B(x,z) = B(y,x)B(y,z) + B(u,v)` and the tangential
Cauchy–Schwarz bound `|B(u,v)| ≤ √(B(y,x)²-1) √(B(y,z)²-1)`, whose right-hand side is
recognised as the hyperbolic addition formula for `cosh(δ(x,y)+δ(y,z))`.  No pre-existing
hyperbolic-distance inequality is imported.

The metric axioms are packaged both as a plain theorem conjunction
(`Task21.shellSep_is_metric`) and as an actual `MetricSpace` instance on the type synonym
`Task21.ShellSpace` (a synonym is used so that the ambient subtype metric of
`↥Task10.Shell` is not overwritten).
-/

noncomputable section

namespace Task21

open Task9 Task10 Task11 Task20

/-! ## §4 : the candidate separation -/

/-- **§4 (definition).**  The candidate separation of two shell points. -/
def shellSep (x y : Spin) : ℝ := Real.arcosh (BS x y)

theorem shellSep_nonneg {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    0 ≤ shellSep x y := Real.arcosh_nonneg (BS_ge_one hx hy)

theorem shellSep_eq_zero_iff {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    shellSep x y = 0 ↔ x = y := by
  rw [shellSep, Real.arcosh_eq_zero_iff (BS_ge_one hx hy), BS_eq_one_iff hx hy]

@[simp] theorem shellSep_self {x : Spin} (hx : x ∈ Shell) : shellSep x x = 0 :=
  (shellSep_eq_zero_iff hx hx).2 rfl

theorem shellSep_comm (x y : Spin) : shellSep x y = shellSep y x := by
  rw [shellSep, shellSep, BS_symm]

theorem shellSep_pos {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hxy : x ≠ y) :
    0 < shellSep x y :=
  lt_of_le_of_ne (shellSep_nonneg hx hy) (fun h => hxy ((shellSep_eq_zero_iff hx hy).1 h.symm))

/-- **F1.**  `B` itself is *not* the separation: on the diagonal `B(x,x) = 1` while
`δ(x,x) = 0`. -/
theorem BS_self_ne_shellSep {x : Spin} (hx : x ∈ Shell) :
    BS x x = 1 ∧ shellSep x x = 0 ∧ BS x x ≠ shellSep x x := by
  refine ⟨BS_self_shell hx, shellSep_self hx, ?_⟩
  rw [BS_self_shell hx, shellSep_self hx]
  norm_num

/-- `cosh δ(x,y) = B(x,y)`: the separation is a genuine `arcosh`-inverse. -/
theorem cosh_shellSep {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    Real.cosh (shellSep x y) = BS x y := Real.cosh_arcosh (BS_ge_one hx hy)

/-- `sinh δ(x,y) = √(B(x,y)² - 1)`. -/
theorem sinh_shellSep {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    Real.sinh (shellSep x y) = Real.sqrt (BS x y ^ 2 - 1) :=
  Real.sinh_arcosh (BS_ge_one hx hy)

/-! ## §5 : the algebraic triangle inequality -/

/-- The exact tangential decomposition identity at `y`:  writing `x = B(y,x) y + u` and
`z = B(y,z) y + v` with `u,v ∈ T_y𝓗`, the mixed pairing splits off exactly. -/
theorem BS_split_at {x y z : Spin} (hy : y ∈ Shell) :
    BS x z = BS y x * BS y z + BS (Pr y x) (Pr y z) := by
  have hx := Pr_decomposition y x
  have hz := Pr_decomposition y z
  calc BS x z = BS (Pr y x + BS y x • y) (Pr y z + BS y z • y) := by rw [← hx, ← hz]
    _ = BS (Pr y x) (Pr y z) + BS y x * BS y z := by
        rw [BS_add_left, BS_add_right, BS_add_right, BS_smul_left, BS_smul_right,
          BS_smul_right, BS_smul_left, BS_self_shell hy, BS_symm (Pr y x) y,
          BS_Pr hy x, BS_Pr hy z]
        ring
    _ = BS y x * BS y z + BS (Pr y x) (Pr y z) := by ring

/-- The `g`-length of the tangential part: `g(P_y x, P_y x) = B(y,x)² - 1`. -/
theorem gMetric_Pr_self {x y : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) :
    gMetric (Pr y x) (Pr y x) = BS y x ^ 2 - 1 := by
  rw [gMetric, Pr, BS_sub_left, BS_sub_right, BS_sub_right, BS_smul_left, BS_smul_right,
    BS_smul_right, BS_smul_left, BS_self_shell hx, BS_self_shell hy, BS_symm y x]
  ring

/-- **§5 (main inequality).**  The Lorentz pairing obeys the hyperbolic cosine addition
bound. -/
theorem BS_le_cosh_add {x y z : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell) (hz : z ∈ Shell) :
    BS x z ≤ BS y x * BS y z
      + Real.sqrt (BS y x ^ 2 - 1) * Real.sqrt (BS y z ^ 2 - 1) := by
  have hu : Pr y x ∈ TangentAt y := Pr_mem_tangent hy x
  have hv : Pr y z ∈ TangentAt y := Pr_mem_tangent hy z
  have hcs := abs_gMetric_le hy hu hv
  have hnu : gNorm (Pr y x) = Real.sqrt (BS y x ^ 2 - 1) := by
    rw [gNorm, gMetric_Pr_self hx hy]
  have hnv : gNorm (Pr y z) = Real.sqrt (BS y z ^ 2 - 1) := by
    rw [gNorm, gMetric_Pr_self hz hy]
  rw [hnu, hnv] at hcs
  have hb : BS (Pr y x) (Pr y z) ≤ |gMetric (Pr y x) (Pr y z)| := by
    have : gMetric (Pr y x) (Pr y z) = -BS (Pr y x) (Pr y z) := rfl
    rw [this, abs_neg]
    exact le_abs_self _
  rw [BS_split_at hy]
  linarith [le_trans hb hcs]

/-- **§5 (triangle inequality).**  `δ(x,z) ≤ δ(x,y) + δ(y,z)`, proved intrinsically. -/
theorem shellSep_triangle {x y z : Spin} (hx : x ∈ Shell) (hy : y ∈ Shell)
    (hz : z ∈ Shell) : shellSep x z ≤ shellSep x y + shellSep y z := by
  set d1 := shellSep x y with hd1
  set d2 := shellSep y z with hd2
  have hc1 : Real.cosh d1 = BS y x := by rw [hd1, shellSep_comm, cosh_shellSep hy hx]
  have hs1 : Real.sinh d1 = Real.sqrt (BS y x ^ 2 - 1) := by
    rw [hd1, shellSep_comm, sinh_shellSep hy hx]
  have hc2 : Real.cosh d2 = BS y z := cosh_shellSep hy hz
  have hs2 : Real.sinh d2 = Real.sqrt (BS y z ^ 2 - 1) := sinh_shellSep hy hz
  have hsum : Real.cosh (d1 + d2)
      = BS y x * BS y z + Real.sqrt (BS y x ^ 2 - 1) * Real.sqrt (BS y z ^ 2 - 1) := by
    rw [Real.cosh_add, hc1, hc2, hs1, hs2]
  have hle : BS x z ≤ Real.cosh (d1 + d2) := by
    rw [hsum]; exact BS_le_cosh_add hx hy hz
  have hnn : 0 ≤ d1 + d2 :=
    add_nonneg (shellSep_nonneg hx hy) (shellSep_nonneg hy hz)
  have := (Real.arcosh_le_arcosh (BS_pos hx hz) (lt_of_lt_of_le zero_lt_one
    (Real.one_le_cosh _))).2 hle
  rwa [Real.arcosh_cosh hnn] at this

/-- **§5 (packaged).**  The four metric axioms for `δ` on the unit future shell. -/
theorem shellSep_is_metric :
    (∀ {x y : Spin}, x ∈ Shell → y ∈ Shell → 0 ≤ shellSep x y) ∧
    (∀ {x y : Spin}, x ∈ Shell → y ∈ Shell → (shellSep x y = 0 ↔ x = y)) ∧
    (∀ x y : Spin, shellSep x y = shellSep y x) ∧
    (∀ {x y z : Spin}, x ∈ Shell → y ∈ Shell → z ∈ Shell →
      shellSep x z ≤ shellSep x y + shellSep y z) :=
  ⟨fun hx hy => shellSep_nonneg hx hy, fun hx hy => shellSep_eq_zero_iff hx hy,
    shellSep_comm, fun hx hy hz => shellSep_triangle hx hy hz⟩

/-! ## The metric space structure

A type synonym is used so that the inherited subtype (Euclidean) metric on
`↥Task10.Shell` is not shadowed. -/

/-- The unit future shell, viewed as a bare type carrying the intrinsic separation. -/
structure ShellSpace where
  /-- the underlying carrier point -/
  pt : Spin
  /-- it lies on the unit future shell -/
  pt_mem : pt ∈ Shell

theorem ShellSpace.eq_of_pt {p q : ShellSpace} (h : p.pt = q.pt) : p = q := by
  cases p; cases q; cases h; rfl

instance : MetricSpace ShellSpace where
  dist p q := shellSep p.pt q.pt
  dist_self p := shellSep_self p.pt_mem
  dist_comm p q := shellSep_comm _ _
  dist_triangle p q r := shellSep_triangle p.pt_mem q.pt_mem r.pt_mem
  eq_of_dist_eq_zero {p q} h :=
    ShellSpace.eq_of_pt ((shellSep_eq_zero_iff p.pt_mem q.pt_mem).1 h)

@[simp] theorem ShellSpace.dist_eq (p q : ShellSpace) :
    dist p q = Real.arcosh (BS p.pt q.pt) := rfl

end Task21
