module

public import LocalStar.GroundedLimit

@[expose] public section

/-!
# Task 04 — D14 (generic part). The two-terminal set `{root, c :: root}`, derived from the core

For every `b ≥ 2` and every child `c`, with terminals `B = {root, [c]}` (ordered root, child), the
derived grounded limit is computed **from the finite-core construction** at the admissible
cutoff `N = 2`: explicit potentials on `T_2` are checked to satisfy the shunted Kirchhoff
equations with shunt `b − 1` at level `2`, and the responses are read off as their currents
(`dtnS_eq_of_harm`, uniqueness of the shunted extension):

`Klim B = [[ (b − 1) + 1/b, −1 ], [ −1, b ]]`  (`Klim_two`).

Eliminating the child (`Klim_schur_compat`) gives the singleton-root response `b − 1`
(`Klim_two_schur`), consistent with `Klim_root`; the same value is also checked by direct
arithmetic on the `2 × 2` entries (`Klim_two_schur_direct`).
-/

open CSR CRing TField TOField FinSum ListOps
open TreeN (PathLT PathLE succ)
open Word (depth)

namespace LocalStar

namespace Ground

open FTree Shunt
open Wired (wiredR)

variable {b : TreeN}

/-- The terminal enumeration `[root, c :: root]`. -/
def twoTerm (c : Child b) : Terminals b :=
  ⟨[[], [c]], ⟨fun h => h.elim (fun e => nomatch e) (fun h => h), ⟨fun h => h, trivial⟩⟩,
    ⟨[], Or.inl rfl⟩⟩

theorem twoTerm_admissible (c : Child b) : Admissible (twoTerm c) TreeN.two := fun x hx => by
  cases hx with
  | inl e => rw [e]; exact TreeN.zero_lt_succ _
  | inr h =>
    cases h with
    | inl e => rw [e]; exact TreeN.lt_succ_self _
    | inr h => exact h.elim

/-- Potentials on `T_2` determined by a root value `f0` and level-1 values `f1`; each level-2
vertex gets the value of its parent times `t`. -/
def ext2 (t f0 : QStar) (f1 : Child b → QStar) : Word (Child b) → QStar
  | [] => f0
  | [c'] => f1 c'
  | [_, c'] => f1 c' * t
  | _ :: _ :: _ :: _ => 𝟘

theorem levelShunt_two_off {g : QStar} {z : Word (Child b)} (h : PathLT (depth z) TreeN.two) :
    levelShunt TreeN.two g z = 𝟘 := levelShunt_off g (TreeN.ne_of_lt h)

/-- Kirchhoff current at a level-1 vertex. -/
theorem ext2_level1 {t : QStar} (hbt : natCast b * t = 𝟙) (f0 : QStar) (f1 : Child b → QStar)
    (σ : QStar) (c' : Child b) :
    actS (Tfull b TreeN.two) (levelShunt TreeN.two σ) (ext2 t f0 f1) [c'] = natCast b * f1 c' + -f0 := by
  have hd : PathLT (depth [c']) TreeN.two := TreeN.lt_succ_self _
  unfold actS
  rw [shD_mem _ _ ((Tfull_mem _ _).mpr (TreeN.le_of_lt hd)), levelShunt_two_off hd, zero_mul,
    add_zero, actT_Tfull_interior _ hd]
  show sumC b (fun d => f1 c' + -(f1 c' * t)) + (f1 c' + -f0) = _
  rw [sumC_const, left_distrib, mul_neg, ← mul_assoc, mul_comm (natCast b) (f1 c'), mul_assoc, hbt,
    mul_one, mul_comm (f1 c') (natCast b), add_assoc, ← add_assoc (-f1 c'), neg_add_cancel, zero_add]

/-- Shunted Kirchhoff current at a level-2 vertex vanishes when the shunt is `b − 1`. -/
theorem ext2_level2 {t : QStar} (hbt : natCast b * t = 𝟙) (f0 : QStar) (f1 : Child b → QStar)
    (d c' : Child b) :
    actS (Tfull b TreeN.two) (levelShunt TreeN.two (natCast b + -𝟙)) (ext2 t f0 f1) [d, c'] = 𝟘 := by
  have hd : depth [d, c'] = TreeN.two := rfl
  unfold actS
  rw [actT_Tfull_level _ hd, shD_mem _ _ (level_mem_Tfull _ hd), levelShunt_at _ hd]
  show f1 c' * t + -f1 c' + (natCast b + -𝟙) * (f1 c' * t) = 𝟘
  rw [right_distrib, neg_mul, one_mul, mul_left_comm, hbt, mul_one, add_assoc,
    ← add_assoc (-f1 c'), neg_add_cancel, zero_add, add_neg_cancel]

/-- Current at the root. -/
theorem ext2_root (t f0 : QStar) (f1 : Child b → QStar) (σ : QStar) :
    actS (Tfull b TreeN.two) (levelShunt TreeN.two σ) (ext2 t f0 f1) [] =
      sumC b (fun c' => f0 + -f1 c') := by
  have hd : PathLT (depth ([] : Word (Child b))) TreeN.two := TreeN.zero_lt_succ _
  unfold actS
  rw [shD_mem _ _ ((Tfull_mem _ _).mpr (TreeN.le_of_lt hd)), levelShunt_two_off hd, zero_mul,
    add_zero, actT_Tfull_interior _ hd]
  show sumC b (fun c' => f0 + -f1 c') + 𝟘 = _
  rw [add_zero]

theorem mem_T2_cases {z : Word (Child b)} (hz : InL z (Tfull b TreeN.two).verts) :
    z = [] ∨ (∃ c' : Child b, z = [c']) ∨ (∃ d c' : Child b, z = [d, c']) := by
  have h := (Tfull_mem TreeN.two z).mp hz
  match z, h with
  | [], _ => exact Or.inl rfl
  | [c'], _ => exact Or.inr (Or.inl ⟨c', rfl⟩)
  | [d, c'], _ => exact Or.inr (Or.inr ⟨d, c', rfl⟩)
  | _ :: _ :: _ :: _, h =>
    cases h with
    | succ_le _ _ h1 =>
      cases h1 with
      | succ_le _ _ h2 => exact nomatch h2

theorem twoTerm_memB_cases (c : Child b) {z : Word (Child b)} (h : (twoTerm c).memB z = false) :
    z ≠ [] ∧ z ≠ [c] := by
  have hn : ¬ InL z (twoTerm c).list := fun hm => by
    rw [Terminals.memB_true hm] at h
    exact nomatch h
  exact ⟨fun e => hn (Or.inl e), fun e => hn (Or.inr (Or.inl e))⟩

/-- Generic harmonicity criterion for `ext2` with terminals `{root, [c]}`. -/
theorem ext2_harm (hb : PathLT TreeN.one b) (c : Child b) {f0 : QStar} {f1 : Child b → QStar}
    {y : Word (Child b)} (h0 : f0 = pt y []) (h1 : f1 c = pt y [c])
    (hint : ∀ c', c' ≠ c → natCast b * f1 c' + -f0 = 𝟘) :
    IsHarmS (Tfull b TreeN.two) (levelShunt TreeN.two (Wired.Ginf b)) (twoTerm c).memB (pt y)
      (ext2 (Wired.binv b) f0 f1) := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  have hbt := Wired.natCast_mul_binv hb0
  refine ⟨fun z _ hzB => ?_, fun z hz hzB => ?_⟩
  · have hm := Terminals.mem_of_memB hzB
    cases hm with
    | inl e => rw [e]; exact h0
    | inr h =>
      cases h with
      | inl e => rw [e]; exact h1
      | inr h => exact h.elim
  · obtain ⟨hn0, hnc⟩ := twoTerm_memB_cases c hzB
    rcases mem_T2_cases hz with e | ⟨c', e⟩ | ⟨d, c', e⟩
    · exact absurd e hn0
    · rw [e, ext2_level1 hbt]
      exact hint c' (fun ec => hnc (by rw [e, ec]))
    · rw [e]
      exact ext2_level2 hbt f0 f1 d c'

/-- **The derived grounded limit for `B = {root, c :: root}`** (`b ≥ 2`):
`[[ (b − 1) + 1/b, −1 ], [ −1, b ]]` (ordered root, child). -/
theorem Klim_two (hb : PathLT TreeN.one b) (c : Child b) :
    Klim (twoTerm c) [] [] = Wired.Ginf b + Wired.binv b ∧ Klim (twoTerm c) [c] [] = -𝟙 ∧
      Klim (twoTerm c) [] [c] = -𝟙 ∧ Klim (twoTerm c) [c] [c] = natCast b := by
  have hb0 := Wired.zero_lt_of_one_lt hb
  have hbt := Wired.natCast_mul_binv hb0
  have hN := twoTerm_admissible c
  have hs := levelShunt_nonneg (Tfull b TreeN.two) TreeN.two (Ginf_nonneg hb)
  have hB := terminals_nonempty (twoTerm c) TreeN.two hN
  have hc0 : ([c] : Word (Child b)) ≠ [] := fun e => nomatch e
  -- column `root`
  have hR : IsHarmS (Tfull b TreeN.two) (levelShunt TreeN.two (Wired.Ginf b)) (twoTerm c).memB
      (pt []) (ext2 (Wired.binv b) 𝟙 (fun c' => Wired.binv b * (𝟙 + -pt c' c))) := by
    refine ext2_harm hb c (pt_self _).symm ?_ (fun c' hc' => ?_)
    · show Wired.binv b * (𝟙 + -pt c c) = pt [] [c]
      rw [pt_self, add_neg_cancel, mul_zero, pt_ne hc0]
    · show natCast b * (Wired.binv b * (𝟙 + -pt c' c)) + -𝟙 = 𝟘
      rw [pt_ne (fun e => hc' e.symm), neg_zero, add_zero, mul_one, hbt, add_neg_cancel]
  -- column `[c]`
  have hC : IsHarmS (Tfull b TreeN.two) (levelShunt TreeN.two (Wired.Ginf b)) (twoTerm c).memB
      (pt [c]) (ext2 (Wired.binv b) 𝟘 (fun c' => pt c' c)) := by
    refine ext2_harm hb c (pt_ne (fun e => hc0 e.symm)).symm ?_ (fun c' hc' => ?_)
    · show pt c c = pt [c] [c]
      rw [pt_self, pt_self]
    · show natCast b * pt c' c + -𝟘 = 𝟘
      rw [pt_ne (fun e => hc' e.symm), mul_zero, neg_zero, add_zero]
  have eR : ∀ x, Klim (twoTerm c) x [] = actS (Tfull b TreeN.two) (levelShunt TreeN.two (Wired.Ginf b))
      (ext2 (Wired.binv b) 𝟙 (fun c' => Wired.binv b * (𝟙 + -pt c' c))) x := fun x => by
    rw [Klim_eq hb hN]
    exact dtnS_eq_of_harm hs hB hR x
  have eC : ∀ x, Klim (twoTerm c) x [c] = actS (Tfull b TreeN.two) (levelShunt TreeN.two (Wired.Ginf b))
      (ext2 (Wired.binv b) 𝟘 (fun c' => pt c' c)) x := fun x => by
    rw [Klim_eq hb hN]
    exact dtnS_eq_of_harm hs hB hC x
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eR, ext2_root]
    rw [sumC_congr (g := fun c' => (𝟙 + -Wired.binv b) + pt c' c * Wired.binv b) (fun c' => by
      rw [left_distrib, mul_one, mul_neg, neg_add, neg_neg, ← add_assoc, mul_comm (Wired.binv b)]),
      sumC_add, sumC_const, sumC_pt_child c (fun _ => Wired.binv b), left_distrib, mul_one, mul_neg,
      hbt]
    rfl
  · rw [eR, ext2_level1 hbt]
    show natCast b * (Wired.binv b * (𝟙 + -pt c c)) + -𝟙 = -𝟙
    rw [pt_self, add_neg_cancel, mul_zero, mul_zero, zero_add]
  · rw [eC, ext2_root, sumC_congr (g := fun c' => -(pt c' c * 𝟙)) (fun c' => by
      show 𝟘 + -pt c' c = -(pt c' c * 𝟙)
      rw [zero_add, mul_one]), sumC_neg, sumC_pt_child c (fun _ => 𝟙)]
  · rw [eC, ext2_level1 hbt]
    show natCast b * pt c c + -𝟘 = natCast b
    rw [pt_self, mul_one, neg_zero, add_zero]

theorem rootTerm_split (c : Child b) :
    ∀ z, InL z (twoTerm c).list ↔ InL z (rootTerm b).list ∨ InL z [[c]] := fun z => by
  constructor
  · intro h
    cases h with
    | inl e => exact Or.inl (Or.inl e)
    | inr h => exact Or.inr h
  · intro h
    cases h with
    | inl h => exact Or.inl (h.elim (fun e => e) (fun h => h.elim))
    | inr h => exact Or.inr h

/-- **Eliminating the child** from the derived two-terminal limit gives the derived singleton-root
limit `b − 1` (`Klim_schur_compat` + `Klim_root`). -/
theorem Klim_two_schur (hb : PathLT TreeN.one b) (c : Child b) :
    schurSeq (Klim (twoTerm c)) [[c]] [] [] = Wired.Ginf b := by
  rw [Klim_schur_compat hb (l := [[c]]) ⟨fun h => h, trivial⟩ (rootTerm_split c) (fun z hz hr => by
    cases hz with
    | inl e =>
      rw [e] at hr
      cases hr with
      | inl e' => exact nomatch e'
      | inr h => exact h
    | inr h => exact h) [] [], Klim_root hb]

/-- The same Schur value by direct arithmetic on the derived `2 × 2` entries:
`((b−1) + 1/b) − (−1)(−1)/b = b − 1`. -/
theorem Klim_two_schur_direct (hb : PathLT TreeN.one b) (c : Child b) :
    schurStep (Klim (twoTerm c)) [c] [] [] = Wired.Ginf b := by
  obtain ⟨h1, h2, h3, h4⟩ := Klim_two hb c
  unfold schurStep
  rw [h1, h2, h3, h4, neg_mul_neg', one_mul]
  unfold Wired.binv
  rw [one_mul, add_assoc, add_neg_cancel, add_zero]

end Ground

end LocalStar
end
