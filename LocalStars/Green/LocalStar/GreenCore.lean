module

public import LocalStar.GreenSolve
public import LocalStar.GroundedLimit

@[expose] public section

/-!
# Task 05 — A1–A2. Constructive inversion of the finite-core and derived grounded responses

Fix an admissible cutoff `N` for a terminal enumeration `B`, and a strictly positive level shunt
`g`.  On the finite core `T_N = Tfull b N` with shunt `g` on level `N` (the network whose
terminal response is `Kcore N g B`; for `g = b − 1` and `N = cutoff B` it is the Task 04 derived
limit `Klim B`), the **unit-source potential** at a listed vertex `y` is constructed explicitly:

* `hsing N g y` — the shunted harmonic extension of the point datum `pt y` from the single
  terminal `{y}` (Task 04 `harmS`);
* `csing N g y = dtnMatS … {y} y y > 0` — its current at `y` (strictly positive because the level
  shunt is strictly positive, `dtnS_pos_of_shunt`);
* `gcol N g y = csing⁻¹ · hsing` — the potential with unit net current at `y` and zero net current
  at every other core vertex (`gcol_act`).

`Kcore_gcol`: restricted to any terminal set `B ∋ y`, `gcol N g y` solves the terminal system
`Σ_{z∈B} Kcore N g B x z * u z = δ_{xy}` (`x ∈ B`).  This yields the **constructed** inverse
response; the generic module `GreenSolve` then gives uniqueness (from strict positive definiteness),
both inverse identities, symmetry and strict positive definiteness.

Specialised to `Klim` (`b ≥ 2`):

* `solveK B j` — the constructed solution of `Klim(B) u = j` on `B` (zero off `B`);
* `Ginv B x y := solveK B (pt y) x` — the inverse response, **defined by the solved unit-source
  systems**, zero whenever `x ∉ B` or `y ∉ B`;
* `solveK_spec` (existence), `Ksol_unique` (uniqueness on `B`), `Ginv_right`, `Ginv_left`,
  `Ginv_symm`, `Ginv_pos_def`, `Ginv_diag_pos`, `Ginv_unique`.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Green

open FTree Ground Shunt

variable {b : TreeN}

/-! ## The unit-source potential of the finite shunted core -/

/-- The single-terminal predicate `{y}`. -/
def sing (y : Word (Child b)) (z : Word (Child b)) : Bool := decide (z = y)

theorem sing_nonempty {T : FTree b} {y : Word (Child b)} (hy : InL y T.verts) :
    BNonempty T (sing y) := ⟨y, hy, decide_eq_true rfl⟩

theorem sing_false {y z : Word (Child b)} (h : z ≠ y) : sing y z = false := decide_eq_false h

/-- Harmonic extension of the point datum at `y` from the single terminal `y`. -/
def hsing (N : TreeN) (g : QStar) (y : Word (Child b)) : Word (Child b) → QStar :=
  harmS (Tfull b N) (levelShunt N g) (sing y) (pt y)

/-- Its net current at `y`. -/
def csing (N : TreeN) (g : QStar) (y : Word (Child b)) : QStar :=
  dtnMatS (Tfull b N) (levelShunt N g) (sing y) y y

/-- **The unit-source potential** at `y` on the shunted core. -/
def gcol (N : TreeN) (g : QStar) (y : Word (Child b)) (x : Word (Child b)) : QStar :=
  inv (csing N g y) * hsing N g y x

/-- A level-`N` word exists for `b ≥ 1`. -/
theorem level_word (hb0 : PathLT TreeN.zero b) (N : TreeN) :
    InL (deepWord (Child.first hb0) N) (Tfull b N).verts :=
  level_mem_Tfull _ (depth_deepWord _ _)

/-- The single-terminal current is strictly positive (`b ≥ 1`, shunt `g > 0`). -/
theorem csing_pos (hb0 : PathLT TreeN.zero b) {N : TreeN} {g : QStar} (hg : 𝟘 < g)
    {y : Word (Child b)} (hy : InL y (Tfull b N).verts) : 𝟘 < csing N g y := by
  have hs := levelShunt_nonneg (Tfull b N) N (le_of_lt hg)
  have h := dtnS_pos_of_shunt hs (sing_nonempty hy) (level_word hb0 N)
    (by rw [levelShunt_at _ (depth_deepWord _ _)]; exact hg) hy (decide_eq_true rfl)
    (f := pt y) (by rw [pt_self]; exact one_ne_zero')
  have e : sumL (Tfull b N).verts (fun z => ind (sing y z) *
      (pt y z * dtnS (Tfull b N) (levelShunt N g) (sing y) (pt y) z)) =
      pt y y * dtnS (Tfull b N) (levelShunt N g) (sing y) (pt y) y :=
    sumL_pt_mem (Tfull b N).nodup hy (fun z => pt y z * dtnS (Tfull b N) (levelShunt N g) (sing y) (pt y) z)
  rw [e, pt_self, one_mul] at h
  exact h

/-- **Unit source**: on the core, `gcol N g y` has net current `1` at `y` and `0` elsewhere. -/
theorem gcol_act (hb0 : PathLT TreeN.zero b) {N : TreeN} {g : QStar} (hg : 𝟘 < g)
    {y : Word (Child b)} (hy : InL y (Tfull b N).verts) {x : Word (Child b)}
    (hx : InL x (Tfull b N).verts) :
    actS (Tfull b N) (levelShunt N g) (gcol N g y) x = pt y x := by
  have hs := levelShunt_nonneg (Tfull b N) N (le_of_lt hg)
  unfold gcol
  rw [actS_smul]
  match decEq x y with
  | isTrue e =>
    rw [e, pt_self]
    exact inv_mul_self (ne_zero_of_pos (csing_pos hb0 hg hy))
  | isFalse ne =>
    rw [pt_ne ne]
    have h0 : actS (Tfull b N) (levelShunt N g) (hsing N g y) x = 𝟘 :=
      (harmS_spec hs (sing_nonempty hy) (pt y)).2 x hx (sing_false ne)
    rw [h0, mul_zero]

/-- Restriction of the core sum to the terminal carrier (columns of the response vanish off `B`). -/
theorem Kcore_sum_restrict {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g : QStar}
    (hg : 𝟘 ≤ g) (u : Word (Child b) → QStar) (x : Word (Child b)) :
    mv B (Kcore N g B) u x =
      sumL (Tfull b N).verts (fun z => dtnMatS (Tfull b N) (levelShunt N g) B.memB x z * u z) := by
  have hs := levelShunt_nonneg (Tfull b N) N hg
  refine sumL_sub_carrier B.nodup (Tfull b N).nodup (fun z hz => terminal_mem_Tfull hN hz)
    (fun z _ hz => ?_)
  show dtnMatS (Tfull b N) (levelShunt N g) B.memB x z * u z = 𝟘
  rw [dtnMatS_col_zero hs (terminals_nonempty B N hN) (fun _ => Terminals.memB_false hz), zero_mul]

/-- The terminal response applied to a vector is the net current of its shunted harmonic
extension. -/
theorem mv_Kcore_eq_dtnS {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g : QStar}
    (hg : 𝟘 ≤ g) (u : Word (Child b) → QStar) (x : Word (Child b)) :
    mv B (Kcore N g B) u x = dtnS (Tfull b N) (levelShunt N g) B.memB u x := by
  rw [Kcore_sum_restrict hN hg u x,
    dtnS_repr' (levelShunt_nonneg (Tfull b N) N hg) (terminals_nonempty B N hN)]

/-- **The constructed core inverse column**: `gcol N g y` solves the terminal system with unit
source at `y ∈ B`. -/
theorem Kcore_gcol (hb0 : PathLT TreeN.zero b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    {g : QStar} (hg : 𝟘 < g) {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) :
    mv B (Kcore N g B) (gcol N g y) x = pt y x := by
  have hs := levelShunt_nonneg (Tfull b N) N (le_of_lt hg)
  have hyT := terminal_mem_Tfull hN hy
  have hH : IsHarmS (Tfull b N) (levelShunt N g) B.memB (gcol N g y) (gcol N g y) :=
    ⟨fun _ _ _ => rfl, fun z hz hzB => by
      rw [gcol_act hb0 hg hyT hz]
      refine pt_ne (fun e => ?_)
      rw [e, Terminals.memB_true hy] at hzB
      exact nomatch hzB⟩
  rw [mv_Kcore_eq_dtnS hN (le_of_lt hg), dtnS_eq_of_harm hs (terminals_nonempty B N hN) hH]
  exact gcol_act hb0 hg hyT (terminal_mem_Tfull hN hx)

/-- The constructed core inverse (zero off `B × B`). -/
def coreInv (N : TreeN) (g : QStar) (B : Terminals b) (x y : Word (Child b)) : QStar :=
  ind (B.memB x) * (ind (B.memB y) * gcol N g y x)

theorem coreInv_mem {N : TreeN} {g : QStar} {B : Terminals b} {x y : Word (Child b)}
    (hx : InL x B.list) (hy : InL y B.list) : coreInv N g B x y = gcol N g y x := by
  unfold coreInv
  rw [Terminals.memB_true hx, Terminals.memB_true hy, ind_true, one_mul, one_mul]

theorem coreInv_right (hb0 : PathLT TreeN.zero b) {B : Terminals b} {N : TreeN}
    (hN : Admissible B N) {g : QStar} (hg : 𝟘 < g) : IsRightInv B (Kcore N g B) (coreInv N g B) :=
  by
    intro x y hx hy
    exact (mv_congr B _ (fun _ hz => coreInv_mem hz hy) x).trans (Kcore_gcol hb0 hN hg hx hy)

theorem Kcore_symmOn {B : Terminals b} {N : TreeN} (hN : Admissible B N) {g : QStar} (hg : 𝟘 ≤ g) :
    SymmOn B (Kcore N g B) := fun x y _ _ => Kcore_symm hN hg x y

/-- Strict positive definiteness of the core response for a strictly positive shunt. -/
theorem Kcore_posDef (hb0 : PathLT TreeN.zero b) {B : Terminals b} {N : TreeN} (hN : Admissible B N)
    {g : QStar} (hg : 𝟘 < g) : PosDefOn B (Kcore N g B) := by
  intro f x hx hne
  rw [QB_Kcore hN (le_of_lt hg) f]
  exact dtnS_pos_of_shunt (levelShunt_nonneg _ _ (le_of_lt hg)) (terminals_nonempty B _ hN)
    (level_word hb0 N) (by rw [levelShunt_at _ (depth_deepWord _ _)]; exact hg)
    (terminal_mem_Tfull hN hx) (Terminals.memB_true hx) hne

/-! ## The derived grounded response `Klim` (`b ≥ 2`) -/

theorem Klim_def (B : Terminals b) (x y : Word (Child b)) :
    Klim B x y = Kcore (cutoff B) (Wired.Ginf b) B x y := rfl

theorem Klim_symmOn (hb : PathLT TreeN.one b) (B : Terminals b) : SymmOn B (Klim B) :=
  fun x y _ _ => Klim_symm hb B x y

theorem Klim_posDef (hb : PathLT TreeN.one b) (B : Terminals b) : PosDefOn B (Klim B) :=
  fun _ _ hx hne => Klim_pos_def hb B hx hne

/-- **The constructed solution** of the finite terminal system `Klim(B) u = j` (zero off `B`):
an explicit `QStar` linear combination of the source values. -/
def solveK (B : Terminals b) (j : Word (Child b) → QStar) (x : Word (Child b)) : QStar :=
  ind (B.memB x) * sumL B.list (fun y => gcol (cutoff B) (Wired.Ginf b) y x * j y)

/-- **The inverse response**, defined by the solved unit-source systems:
`Ginv B · y` is the solution of `Klim(B) u = pt y`.  It is `0` whenever `x ∉ B` or `y ∉ B`. -/
def Ginv (B : Terminals b) (x y : Word (Child b)) : QStar := solveK B (pt y) x

theorem solveK_mem {B : Terminals b} (j : Word (Child b) → QStar) {x : Word (Child b)}
    (hx : InL x B.list) :
    solveK B j x = sumL B.list (fun y => gcol (cutoff B) (Wired.Ginf b) y x * j y) := by
  unfold solveK
  rw [Terminals.memB_true hx, ind_true, one_mul]

theorem solveK_out {B : Terminals b} (j : Word (Child b) → QStar) {x : Word (Child b)}
    (hx : ¬ InL x B.list) : solveK B j x = 𝟘 := by
  unfold solveK
  rw [Terminals.memB_false hx, ind_false, zero_mul]

/-- Explicit entries of the inverse response. -/
theorem Ginv_mem {B : Terminals b} {x y : Word (Child b)} (hx : InL x B.list) (hy : InL y B.list) :
    Ginv B x y = gcol (cutoff B) (Wired.Ginf b) y x := by
  unfold Ginv
  rw [solveK_mem _ hx]
  exact sumL_mul_pt B.nodup hy _

theorem Ginv_out_left {B : Terminals b} {x : Word (Child b)} (hx : ¬ InL x B.list)
    (y : Word (Child b)) : Ginv B x y = 𝟘 := solveK_out _ hx

theorem Ginv_out_right {B : Terminals b} {y : Word (Child b)} (hy : ¬ InL y B.list)
    (x : Word (Child b)) : Ginv B x y = 𝟘 := by
  unfold Ginv solveK
  rw [sumL_mul_pt' B.nodup hy, mul_zero]
where
  sumL_mul_pt' {l : List (Word (Child b))} (hl : NodupL l) {a : Word (Child b)} (ha : ¬ InL a l)
      (g : Word (Child b) → QStar) : sumL l (fun z => g z * pt a z) = 𝟘 := by
    rw [sumL_congr (g := fun z => pt a z * g z) (fun z _ => mul_comm _ _)]
    exact sumL_pt_not_mem hl ha g

/-- The solution is the inverse response applied to the source. -/
theorem solveK_eq_mv {B : Terminals b} (j : Word (Child b) → QStar) {x : Word (Child b)}
    (hx : InL x B.list) : solveK B j x = mv B (Ginv B) j x := by
  rw [solveK_mem _ hx]
  exact sumL_congr fun y hy => by rw [Ginv_mem hx hy]

/-- **Finite inverse identity (right)**: `Σ_{z∈B} Klim(B)(x,z) G_B(z,y) = δ_{xy}` on `B`. -/
theorem Ginv_right (hb : PathLT TreeN.one b) (B : Terminals b) : IsRightInv B (Klim B) (Ginv B) :=
  by
    intro x y hx hy
    exact (mv_congr B _ (fun _ hz => Ginv_mem hz hy) x).trans (Kcore_gcol (Wired.zero_lt_of_one_lt hb) (cutoff_admissible B) (Ginf_pos hb) hx hy)

/-- **Existence** (A1): the constructed `solveK B j` solves the terminal system on `B`. -/
theorem solveK_spec (hb : PathLT TreeN.one b) (B : Terminals b) (j : Word (Child b) → QStar) :
    ∀ x, InL x B.list → mv B (Klim B) (solveK B j) x = j x := by
  intro x hx
  rw [mv_congr B _ (fun z hz => solveK_eq_mv j hz) x]
  exact mv_rinv (Ginv_right hb B) j x hx

/-- **Uniqueness** (A1): any two solutions of `Klim(B) u = j` agree on `B`. -/
theorem Ksol_unique (hb : PathLT TreeN.one b) (B : Terminals b) {j u u' : Word (Child b) → QStar}
    (hu : ∀ x, InL x B.list → mv B (Klim B) u x = j x)
    (hu' : ∀ x, InL x B.list → mv B (Klim B) u' x = j x) : ∀ x, InL x B.list → u x = u' x :=
  eq_of_mv_eq (Klim_posDef hb B) (fun x hx => by rw [hu x hx, hu' x hx])

/-- Every solution equals the constructed one on `B`. -/
theorem Ksol_eq_solveK (hb : PathLT TreeN.one b) (B : Terminals b) {j u : Word (Child b) → QStar}
    (hu : ∀ x, InL x B.list → mv B (Klim B) u x = j x) : ∀ x, InL x B.list → u x = solveK B j x :=
  Ksol_unique hb B hu (solveK_spec hb B j)

/-- `G_B` is characterised by the unit-source systems: any solution of `Klim(B) u = pt y`
equals `G_B(·, y)` on `B`. -/
theorem Ginv_unique (hb : PathLT TreeN.one b) (B : Terminals b) {y : Word (Child b)}
    {u : Word (Child b) → QStar} (hu : ∀ x, InL x B.list → mv B (Klim B) u x = pt y x) :
    ∀ x, InL x B.list → u x = Ginv B x y :=
  Ksol_eq_solveK hb B hu

/-- **Symmetry** of the inverse response (on all addresses). -/
theorem Ginv_symm (hb : PathLT TreeN.one b) (B : Terminals b) (x y : Word (Child b)) :
    Ginv B x y = Ginv B y x := by
  cases exists_or_not x B with
  | inr hx => rw [Ginv_out_left hx, Ginv_out_right hx]
  | inl hx =>
    cases exists_or_not y B with
    | inr hy => rw [Ginv_out_right hy, Ginv_out_left hy]
    | inl hy => exact rinv_symm (Klim_symmOn hb B) (Ginv_right hb B) x y hx hy
where
  exists_or_not (z : Word (Child b)) (B : Terminals b) : InL z B.list ∨ ¬ InL z B.list :=
    match h : LocalStar.memB z B.list with
    | true => Or.inl ((memB_iff _ _).mp h)
    | false => Or.inr ((memB_false_iff _ _).mp h)

/-- **Finite inverse identity (left)**: `Σ_{z∈B} G_B(x,z) Klim(B)(z,y) = δ_{xy}` on `B`. -/
theorem Ginv_left (hb : PathLT TreeN.one b) (B : Terminals b) {x y : Word (Child b)}
    (hx : InL x B.list) (hy : InL y B.list) :
    sumL B.list (fun z => Ginv B x z * Klim B z y) = pt y x :=
  rinv_left (Klim_symmOn hb B) (Ginv_right hb B) x y hx hy

/-- **Strict positive definiteness** of the inverse response on `B`. -/
theorem Ginv_pos_def (hb : PathLT TreeN.one b) (B : Terminals b) : PosDefOn B (Ginv B) :=
  rinv_pos_def (Klim_symmOn hb B) (Klim_posDef hb B) (Ginv_right hb B)

theorem Ginv_diag_pos (hb : PathLT TreeN.one b) (B : Terminals b) {v : Word (Child b)}
    (hv : InL v B.list) : 𝟘 < Ginv B v v := diag_pos_of_pos_def (Ginv_pos_def hb B) hv

end Green

end LocalStar
end
