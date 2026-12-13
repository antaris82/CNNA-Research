module

public import LocalStar.GroundLevels
public import LocalStar.TreeSchur

@[expose] public section

/-!
# Task 04 — A3–A4. The actual grounded finite network and its terminal response `K(n,B)`

On the full finite tree `T_n` (unit conductances), terminal values are prescribed on the fixed
terminal words `B`, **every depth-`n` word is held at potential `0`** (all of them are electrically
identified with one grounded counterelectrode), and Kirchhoff's zero-current law holds at all other
vertices of `T_n`.  This is the Task 03 Dirichlet problem on `T_n` for the terminal predicate
`gP B n = B ∪ level n`, with zero data on the level.

* `gP P n` — the grounded terminal predicate; `gData B f` — data `f` on `B`, `0` elsewhere;
* `IsGrounded n B f U` — the grounded Kirchhoff problem; `grounded_exists`, `grounded_unique`,
  `grounded_energy_min` (Dirichlet principle);
* `Kgr n B x y := dtnMat (Tfull b n) (gP B.memB n) x y` — **the grounded terminal response**
  (the Task 03 DtN matrix of `T_n` with the level grounded); `Kgr_measured` — its entries are the
  actual terminal currents of the grounded extension of `δ_y`; `Kgr_action` — the currents of
  the grounded extension of arbitrary terminal data are `Σ_{y∈B} K(x,y) f(y)`;
* `Kgr_schur` / `Kgr_pivots_pos` — `K(n,B)` is the iterated Schur complement of `L_{T_n}` along
  any valid elimination schedule of `T_n \ (B ∪ level n)`, with all pivots proved positive;
* `Kgr_symm`; `Kgr_energy` (`⟨f, K f⟩_B` = energy of the grounded extension) and
  `Kgr_pos_def` (**strict positive definiteness** on the terminal carrier, `b ≥ 1`, all terminals
  strictly above level `n`).  No zero-row-sum statement is made for the grounded response.
* `Kfree n B` — the **free** finite-tree response (no grounded level); `Kfree_singleton` — it is
  the zero matrix for a singleton terminal set.
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Ground

open FTree

variable {b : TreeN}

/-! ## Restricting list sums to a sub-enumeration -/

theorem sumL_restrict {α : Type} [DecidableEq α] {l m : List α} (hl : NodupL l) (hm : NodupL m)
    (hsub : ∀ x, InL x l → InL x m) (h : α → QStar) :
    sumL m (fun z => ind (LocalStar.memB z l) * h z) = sumL l h := by
  rw [← sumL_sub_carrier hl hm hsub (f := fun z => ind (LocalStar.memB z l) * h z) (fun z _ hz => by
    show ind (LocalStar.memB z l) * h z = 𝟘
    rw [memB_false hz, ind_false, zero_mul])]
  exact sumL_congr fun z hz => by rw [memB_true hz, ind_true, one_mul]

/-- The quadratic form of a matrix on the terminal carrier `B`. -/
def QB (B : Terminals b) (M : Word (Child b) → Word (Child b) → QStar) (f : Word (Child b) → QStar) :
    QStar :=
  sumL B.list (fun x => f x * sumL B.list (fun y => M x y * f y))

/-! ## Words of prescribed depth -/

/-- The word `c c … c` of depth `n`. -/
def deepWord (c : Child b) : TreeN → Word (Child b)
  | [] => []
  | _ :: n => c :: deepWord c n

theorem depth_deepWord (c : Child b) : (n : TreeN) → depth (deepWord c n) = n
  | [] => rfl
  | u :: n => by
    cases u
    show succ (depth (deepWord c n)) = succ n
    rw [depth_deepWord c n]

/-! ## The grounded terminal predicate and data -/

/-- Terminals `P` together with the whole depth-`n` level (the grounded counterelectrode). -/
def gP (P : Word (Child b) → Bool) (n : TreeN) (x : Word (Child b)) : Bool :=
  P x || decide (depth x = n)

/-- Terminal data `f` on `B`, and `0` everywhere else (in particular on the grounded level). -/
def gData (B : Terminals b) (f : Word (Child b) → QStar) (x : Word (Child b)) : QStar :=
  ind (B.memB x) * f x

theorem gP_of_P {P : Word (Child b) → Bool} {n : TreeN} {x : Word (Child b)} (h : P x = true) :
    gP P n x = true := by
  unfold gP
  rw [h]
  rfl

theorem gP_of_level (P : Word (Child b) → Bool) {n : TreeN} {x : Word (Child b)} (h : depth x = n) :
    gP P n x = true := by
  unfold gP
  rw [decide_eq_true h]
  cases P x <;> rfl

theorem gP_false {P : Word (Child b) → Bool} {n : TreeN} {x : Word (Child b)} (h1 : P x = false)
    (h2 : depth x ≠ n) : gP P n x = false := by
  unfold gP
  rw [h1, decide_eq_false h2]
  rfl

theorem Terminals.memB_true {B : Terminals b} {x : Word (Child b)} (h : InL x B.list) :
    B.memB x = true := LocalStar.memB_true h

theorem Terminals.mem_of_memB {B : Terminals b} {x : Word (Child b)} (h : B.memB x = true) :
    InL x B.list := (memB_iff _ _).mp h

theorem Terminals.memB_false {B : Terminals b} {x : Word (Child b)} (h : ¬ InL x B.list) :
    B.memB x = false := LocalStar.memB_false h

theorem gData_terminal (B : Terminals b) (f : Word (Child b) → QStar) {x : Word (Child b)}
    (h : InL x B.list) : gData B f x = f x := by
  unfold gData
  rw [Terminals.memB_true h, ind_true, one_mul]

theorem gData_pt (B : Terminals b) {y : Word (Child b)} (hy : InL y B.list) (x : Word (Child b)) :
    gData B (pt y) x = pt y x := by
  unfold gData
  match decEq x y with
  | isTrue e => rw [e, Terminals.memB_true hy, ind_true, one_mul]
  | isFalse ne => rw [pt_ne ne, mul_zero]

theorem terminal_mem_Tfull {B : Terminals b} {n : TreeN} (hN : Admissible B n) {x : Word (Child b)}
    (hx : InL x B.list) : InL x (Tfull b n).verts :=
  (Tfull_mem n x).mpr (TreeN.le_of_lt (hN x hx))

theorem gP_nonempty (B : Terminals b) (n : TreeN) (hN : Admissible B n) :
    BNonempty (Tfull b n) (gP B.memB n) :=
  match B.nonempty with
  | ⟨x, hx⟩ => ⟨x, terminal_mem_Tfull hN hx, gP_of_P (Terminals.memB_true hx)⟩

theorem terminals_nonempty (B : Terminals b) (n : TreeN) (hN : Admissible B n) :
    BNonempty (Tfull b n) B.memB :=
  match B.nonempty with
  | ⟨x, hx⟩ => ⟨x, terminal_mem_Tfull hN hx, Terminals.memB_true hx⟩

/-! ## The grounded Kirchhoff problem -/

/-- **The grounded problem on `T_n`**: `U = f` on `B`, `U = 0` on the depth-`n` level (grounded
counterelectrode), and zero Kirchhoff current at every other vertex of `T_n`. -/
def IsGrounded (n : TreeN) (B : Terminals b) (f U : Word (Child b) → QStar) : Prop :=
  IsHarm (Tfull b n) (gP B.memB n) (gData B f) U

theorem isGrounded_iff (n : TreeN) (B : Terminals b) (hN : Admissible B n)
    (f U : Word (Child b) → QStar) :
    IsGrounded n B f U ↔ (∀ x, InL x B.list → U x = f x) ∧ (∀ x, depth x = n → U x = 𝟘) ∧
      (∀ x, InL x (Tfull b n).verts → ¬ InL x B.list → depth x ≠ n → actT (Tfull b n) U x = 𝟘) := by
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx hB hd => ?_⟩
    · rw [h1 x (terminal_mem_Tfull hN hx) (gP_of_P (Terminals.memB_true hx)), gData_terminal B f hx]
    · have hxB : ¬ InL x B.list := fun h => by
        have h' := hN x h
        rw [hx] at h'
        exact TreeN.lt_irrefl n h'
      rw [h1 x (level_mem_Tfull n hx) (gP_of_level _ hx)]
      unfold gData
      rw [Terminals.memB_false hxB, ind_false, zero_mul]
    · exact h2 x hx (gP_false (memB_false hB) hd)
  · intro ⟨h1, h2, h3⟩
    refine ⟨fun x _ hb => ?_, fun x hx hb => ?_⟩
    · unfold gP at hb
      cases hm : B.memB x with
      | true => rw [gData_terminal B f (Terminals.mem_of_memB hm)]; exact h1 x (Terminals.mem_of_memB hm)
      | false =>
        rw [hm] at hb
        have hd : depth x = n := of_decide_eq_true hb
        unfold gData
        rw [hm, ind_false, zero_mul]
        exact h2 x hd
    · unfold gP at hb
      cases hm : B.memB x with
      | true => rw [hm] at hb; exact nomatch hb
      | false =>
        rw [hm] at hb
        exact h3 x hx (fun h => by rw [Terminals.memB_true h] at hm; exact nomatch hm)
          (of_decide_eq_false hb)

/-- **Existence** of the grounded extension. -/
theorem grounded_exists (n : TreeN) (B : Terminals b) (hN : Admissible B n)
    (f : Word (Child b) → QStar) :
    IsGrounded n B f (harm (Tfull b n) (gP B.memB n) (gData B f)) :=
  harm_spec _ (gP_nonempty B n hN) _

/-- **Uniqueness** of the grounded extension on `T_n`. -/
theorem grounded_unique (n : TreeN) (B : Terminals b) (hN : Admissible B n)
    {f U U' : Word (Child b) → QStar} (hU : IsGrounded n B f U) (hU' : IsGrounded n B f U') :
    ∀ x, InL x (Tfull b n).verts → U x = U' x :=
  harm_unique _ (gP_nonempty B n hN) hU hU'

/-- **Dirichlet principle** for the grounded problem: among all potentials with the terminal
values `f` on `B` and `0` on the grounded level, the grounded extension has least energy. -/
theorem grounded_energy_min (n : TreeN) (B : Terminals b) (hN : Admissible B n)
    (f W : Word (Child b) → QStar) (hWB : ∀ x, InL x B.list → W x = f x)
    (hWL : ∀ x, depth x = n → W x = 𝟘) :
    energyT (Tfull b n) (harm (Tfull b n) (gP B.memB n) (gData B f)) ≤ energyT (Tfull b n) W := by
  refine harm_energy_min _ (gP_nonempty B n hN) _ W (fun x _ hb => ?_)
  unfold gP at hb
  cases hm : B.memB x with
  | true => rw [gData_terminal B f (Terminals.mem_of_memB hm)]; exact hWB x (Terminals.mem_of_memB hm)
  | false =>
    rw [hm] at hb
    unfold gData
    rw [hm, ind_false, zero_mul]
    exact hWL x (of_decide_eq_true hb)

/-! ## The grounded terminal response `K(n,B)` -/

/-- **The grounded terminal response** `K(n,B)`: the Task 03 DtN matrix of the actual unit-edge
tree `T_n` with terminal set `B ∪ level n` (zero data on the grounded level).  Its entries for
`x, y ∈ B` form the `B × B` response. -/
def Kgr (n : TreeN) (B : Terminals b) (x y : Word (Child b)) : QStar :=
  dtnMat (Tfull b n) (gP B.memB n) x y

/-- **The free finite-tree response**: the DtN matrix of `T_n` with terminal set `B` only (no
grounded level). -/
def Kfree (n : TreeN) (B : Terminals b) (x y : Word (Child b)) : QStar :=
  dtnMat (Tfull b n) B.memB x y

/-- **`K(n,B)` is measured by actual terminal currents**: for every potential `U` solving the
grounded problem with data `δ_y` (`y ∈ B`), `K(n,B)(x,y)` is the Kirchhoff current of `U` at `x`. -/
theorem Kgr_measured (n : TreeN) (B : Terminals b) (hN : Admissible B n) {y : Word (Child b)}
    (hy : InL y B.list) {U : Word (Child b) → QStar} (hU : IsGrounded n B (pt y) U)
    (x : Word (Child b)) : Kgr n B x y = actT (Tfull b n) U x := by
  have hU' : IsHarm (Tfull b n) (gP B.memB n) (pt y) U :=
    ⟨fun z hz hb => (hU.1 z hz hb).trans (gData_pt B hy z), hU.2⟩
  exact dtn_eq_of_harm _ (gP_nonempty B n hN) hU' x

theorem Kgr_col_zero (n : TreeN) (B : Terminals b) (hN : Admissible B n) (x : Word (Child b))
    {y : Word (Child b)} (hy : ¬ InL y B.list) (hyn : depth y ≠ n) : Kgr n B x y = 𝟘 :=
  dtnMat_col_zero _ (gP_nonempty B n hN) (fun _ => gP_false (memB_false hy) hyn) x

/-- **Matrix action**: the current at a terminal `x` of the grounded extension of data `f` is
`Σ_{y ∈ B} K(n,B)(x,y) f(y)`. -/
theorem Kgr_action (n : TreeN) (B : Terminals b) (hN : Admissible B n)
    (f : Word (Child b) → QStar) (x : Word (Child b)) :
    actT (Tfull b n) (harm (Tfull b n) (gP B.memB n) (gData B f)) x =
      sumL B.list (fun y => Kgr n B x y * f y) := by
  have h := dtn_repr' (Tfull b n) (gP_nonempty B n hN) (gData B f) x
  unfold dtn at h
  rw [h, ← sumL_restrict B.nodup (Tfull b n).nodup (fun y hy => terminal_mem_Tfull hN hy)]
  refine sumL_congr fun y _ => ?_
  show dtnMat (Tfull b n) (gP B.memB n) x y * (ind (B.memB y) * f y) =
    ind (LocalStar.memB y B.list) * (Kgr n B x y * f y)
  rw [mul_left_comm]
  rfl

/-- **Symmetry** of the grounded response. -/
theorem Kgr_symm (n : TreeN) (B : Terminals b) (hN : Admissible B n) (x y : Word (Child b)) :
    Kgr n B x y = Kgr n B y x :=
  dtnMat_symm _ (gP_nonempty B n hN) x y

/-- **Schur form**: along any valid schedule of the interior `T_n \ (B ∪ level n)`, the iterated
Schur complement of the unit-edge Kirchhoff operator of `T_n` is `K(n,B)`. -/
theorem Kgr_schur (n : TreeN) (B : Terminals b) (hN : Admissible B n) {l : List (Word (Child b))}
    (hl : ValidSchedule (Tfull b n) (gP B.memB n) l) (x y : Word (Child b)) :
    schurSeq (lapT (Tfull b n)) l x y = Kgr n B x y :=
  schur_eq_dtn _ (gP_nonempty B n hN) hl x y

/-- **Positive pivots** along every valid grounded elimination schedule (derived, not assumed). -/
theorem Kgr_pivots_pos (n : TreeN) (B : Terminals b) (hN : Admissible B n)
    {p q : List (Word (Child b))} {v : Word (Child b)}
    (hl : ValidSchedule (Tfull b n) (gP B.memB n) (appL p (v :: q))) :
    𝟘 < schurSeq (lapT (Tfull b n)) p v v :=
  schur_pivots_pos _ (gP_nonempty B n hN) hl

/-- **Boundary energy**: `⟨f, K(n,B) f⟩_B` is the energy of the grounded extension. -/
theorem Kgr_energy (n : TreeN) (B : Terminals b) (hN : Admissible B n) (f : Word (Child b) → QStar) :
    QB B (Kgr n B) f = energyT (Tfull b n) (harm (Tfull b n) (gP B.memB n) (gData B f)) := by
  have hB := gP_nonempty B n hN
  rw [← dtn_energy _ hB]
  unfold QB
  rw [← sumL_restrict B.nodup (Tfull b n).nodup (fun y hy => terminal_mem_Tfull hN hy)]
  refine sumL_congr fun z _ => ?_
  show ind (LocalStar.memB z B.list) * (f z * sumL B.list (fun y => Kgr n B z y * f y)) =
    ind (gP B.memB n z) * (gData B f z * actT (Tfull b n) (harm (Tfull b n) (gP B.memB n)
      (gData B f)) z)
  rw [Kgr_action n B hN f z]
  cases hm : LocalStar.memB z B.list with
  | true =>
    have hz : InL z B.list := (memB_iff _ _).mp hm
    rw [gP_of_P (Terminals.memB_true hz), gData_terminal B f hz]
  | false =>
    unfold gData Terminals.memB
    rw [hm, ind_false, zero_mul, zero_mul, zero_mul, mul_zero]

/-- **Strict positive definiteness** of `K(n,B)` on the terminal carrier: if all terminals lie
strictly above level `n` and `b ≥ 1`, nonzero terminal data have strictly positive response
energy. -/
theorem Kgr_pos_def (hb : PathLT TreeN.zero b) (n : TreeN) (B : Terminals b) (hN : Admissible B n)
    {f : Word (Child b) → QStar} {x : Word (Child b)} (hx : InL x B.list) (hne : f x ≠ 𝟘) :
    𝟘 < QB B (Kgr n B) f := by
  rw [Kgr_energy n B hN f]
  have hG := grounded_exists n B hN f
  have hiff := (isGrounded_iff n B hN f _).mp hG
  let g := deepWord (Child.first hb) n
  have hgd : depth g = n := depth_deepWord _ n
  refine energyT_grounded_pos _ (level_mem_Tfull n hgd) (hiff.2.1 g hgd) (terminal_mem_Tfull hN hx) ?_
  rw [hiff.1 x hx]
  exact hne

/-- **Free singleton response is zero**: with a single terminal and no grounded level, the free
finite-tree DtN matrix vanishes identically. -/
theorem Kfree_singleton (n : TreeN) (B : Terminals b) {p : Word (Child b)} (hB : B.list = [p])
    (hp : PathLE (depth p) n) (x y : Word (Child b)) : Kfree n B x y = 𝟘 := by
  refine dtnMat_singleton _ ((Tfull_mem n p).mpr hp) (Terminals.memB_true (by rw [hB]; exact Or.inl rfl))
    (fun z _ hz => ?_) x y
  have h := Terminals.mem_of_memB hz
  rw [hB] at h
  cases h with
  | inl e => exact e
  | inr h => exact h.elim

/-! ## Point evaluation of the quadratic form (moved from `GroundedLimit`, Task 13 import repair) -/

theorem QB_pt (B : Terminals b) (M : Word (Child b) → Word (Child b) → QStar) {v : Word (Child b)}
    (hv : InL v B.list) : QB B M (pt v) = M v v := by
  unfold QB
  rw [sumL_congr (g := fun x => pt v x * M x v) (fun x _ => by rw [sumL_mul_pt B.nodup hv]),
    sumL_pt_mem B.nodup hv]


end Ground

end LocalStar
end
