import GGeneratorDraft

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG.Dynamics

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "X" => ffLateralOut

variable {p : N} {g : FFLateralSite}

def alternating : TreeN → F
    | [] => 𝟙
    | _ :: j => -(alternating j)

theorem alternating_succ (j : TreeN) : alternating (s j) = -(alternating j) := rfl

theorem alternating_square (j : TreeN) : alternating j * alternating j = 𝟙 := by
    induction j with
    | nil => exact one_mul _
    | cons t j ih =>
        cases t
        change alternating (s j) * alternating (s j) = 𝟙
        rw [alternating_succ, neg_mul, mul_neg, neg_neg, ih]

theorem alternating_add (i j : TreeN) :
    alternating (i + j) = alternating i * alternating j := by
    induction i with
    | nil => exact (one_mul _).symm
    | cons t i ih =>
        cases t
        change alternating (s i + j) = alternating (s i) * alternating j
        rw [TreeN.succ_add, alternating_succ, alternating_succ, neg_mul, ih]

def parity (p : N) (g : FFLateralSite) : Op p g :=
    prod (star (shift p g)) (liftUp p g alternating)

local notation "P" => parity p g
local notation "U" => shift p g
local notation "T" => clock p g
local notation "I" => unit p g

theorem parity_raise_mode (u : TreeN → F) (j : TreeN) :
    (liftUp p g u).run (mode p g j) = stretch (u j) (mode p g (s j)) := by
    apply read_injective
    rw [stretch_read]
    exact raise_mode u j

theorem parity_mode (j : TreeN) :
    (P).run (mode p g j) = stretch (alternating j) (mode p g j) := by
    change (star U).run ((liftUp p g alternating).run (mode p g j)) = _
    rw [parity_raise_mode, run_scale, adj_mode]

theorem parity_star : star P = P := by
    apply op_ext
    intro j
    change read ((star (liftUp p g alternating)).run ((U).run (mode p g j))) =
        read ((P).run (mode p g j))
    rw [shift_mode, parity_mode, stretch_read]
    exact lower_mode alternating j

theorem parity_first : (P).run (mode p g o) = mode p g o := by
    rw [parity_mode]
    apply read_injective
    rw [stretch_read]
    exact omegaHaarCompletion_scale_one _ _

theorem parity_square : prod P P = I := by
    apply op_ext
    intro j
    change read ((P).run ((P).run (mode p g j))) = read (mode p g j)
    rw [parity_mode, run_scale, parity_mode, stretch_read, stretch_read,
        omegaHaarCompletion_scale_mul, alternating_square, omegaHaarCompletion_scale_one]

theorem parity_twice (x : Arm p g) : (P).run ((P).run x) = x :=
    congrArg (fun a : Op p g => a.run x) parity_square

theorem parity_isometry (x y : Arm p g) : form ((P).run x) ((P).run y) = form x y := by
    rw [(P).adj]
    change form x ((star P).run ((P).run y)) = _
    rw [parity_star, parity_twice]

def flipTime (a : Op p g) := prod (prod P a) P

theorem flipTime_run (a : Op p g) (x : Arm p g) :
    (flipTime a).run x = (P).run (a.run ((P).run x)) := rfl

theorem flipTime_twice (a : Op p g) : flipTime (flipTime a) = a := by
    apply op_ext
    intro j
    rw [flipTime_run, flipTime_run, parity_twice, parity_twice]

theorem parity_assoc (a b c : Op p g) : prod (prod a b) c = prod a (prod b c) :=
    op_ext _ _ (fun _ => rfl)

theorem flipTime_star (a : Op p g) : flipTime (star a) = star (flipTime a) := by
    unfold flipTime
    rw [star_prod, star_prod, parity_star, parity_assoc]

theorem flipTime_unit : flipTime I = I := by
    apply op_ext
    intro j
    exact congrArg read (parity_twice (mode p g j))

theorem flipTime_prod (a b : Op p g) : flipTime (prod a b) = prod (flipTime a) (flipTime b) := by
    apply op_ext
    intro j
    change read ((P).run (a.run (b.run ((P).run (mode p g j))))) =
        read ((P).run (a.run ((P).run ((P).run (b.run ((P).run (mode p g j)))))))
    rw [parity_twice]

theorem flipTime_sum (a b : Op p g) : flipTime (sum a b) = sum (flipTime a) (flipTime b) := by
    unfold flipTime
    rw [prod_sum, sum_prod]

theorem flipTime_scale (r : F) (a : Op p g) : flipTime (scale r a) = scale r (flipTime a) := by
    unfold flipTime
    rw [prod_scale, scale_prod]

theorem flipTime_vac (a : Op p g) : vac (flipTime a) = vac a := by
    unfold vac
    rw [flipTime_run, parity_first]
    exact (congrArg (fun x => form x ((P).run (a.run (mode p g o)))) parity_first.symm).trans
      (parity_isometry _ _)

theorem flipTime_clock : flipTime T = T := by
    have e (k : TreeN) : (T).run (mode p g k) = stretch (ffO6LadderCount k) (mode p g k) := by
        apply read_injective
        rw [stretch_read]
        exact number_mode k
    apply op_ext
    intro j
    rw [flipTime_run, parity_mode, run_scale, e, run_scale, run_scale, parity_mode]
    simp only [stretch_read, omegaHaarCompletion_scale_mul]
    rw [mul_comm _ (alternating j), ← mul_assoc, alternating_square, one_mul]

theorem flipTime_comm (a : Op p g) : flipTime (comm a) = comm (flipTime a) := by
    unfold comm
    rw [flipTime_sum, flipTime_scale, flipTime_prod, flipTime_prod, flipTime_clock]

theorem flipTime_raise (u : TreeN → F) :
    flipTime (liftUp p g u) = scale (-𝟙) (liftUp p g u) := by
    apply op_ext
    intro j
    rw [flipTime_run, parity_mode, run_scale, parity_raise_mode, run_scale, run_scale, parity_mode]
    change _ = read (stretch (-𝟙) ((liftUp p g u).run (mode p g j)))
    rw [parity_raise_mode]
    simp only [stretch_read, omegaHaarCompletion_scale_mul]
    rw [alternating_succ, mul_neg, mul_neg, mul_comm (u j), ← mul_assoc,
        alternating_square, one_mul, neg_mul, one_mul]

theorem flipTime_shift : flipTime U = scale (-𝟙) U := flipTime_raise _

theorem flipTime_lower (u : TreeN → F) :
    flipTime (star (liftUp p g u)) = scale (-𝟙) (star (liftUp p g u)) := by
    rw [flipTime_star, flipTime_raise, star_scale]

theorem flipTime_nontrivial : flipTime U ≠ U := by
    intro h
    rw [flipTime_shift] at h
    have e := congrArg (fun a : Op p g => form (mode p g (s o)) (a.run (mode p g o))) h
    change form (mode p g (s o)) (stretch (-𝟙) ((U).run (mode p g o))) =
        form (mode p g (s o)) ((U).run (mode p g o)) at e
    rw [shift_mode] at e
    unfold form at e
    rw [stretch_read, omegaHaarCompletion_pair_scale_right] at e
    change -𝟙 * B p (X p g (s o)) (X p g (s o)) = B p (X p g (s o)) (X p g (s o)) at e
    rw [ff_o6_lateral_unit, mul_one] at e
    have hp := TreeR.add_lt_add_right (𝟙 : F) TreeR.zero_lt_one
    rw [zero_add] at hp
    have hz : (𝟙 : F) + 𝟙 = 𝟘 := (congrArg (fun a : F => a + 𝟙) e.symm).trans (neg_add_cancel _)
    rw [hz] at hp
    exact TreeR.lt_irrefl _ (TreeR.lt_trans TreeR.zero_lt_one hp)

theorem flipTime_line (i j : TreeN) :
    flipTime (line p g i j) = scale (alternating (i + j)) (line p g i j) := by
    apply op_ext
    intro k
    let x := mode p g k
    change read ((P).run (stretch (form (mode p g j) ((P).run x)) (mode p g i))) =
        read (stretch (alternating (i+j)) (stretch (form (mode p g j) x) (mode p g i)))
    change read ((P).run (stretch (form (mode p g j) ((star P).back x)) (mode p g i))) = _
    rw [← (star P).adj, parity_star, run_scale, parity_mode, parity_mode]
    unfold form
    simp only [stretch_read, omegaHaarCompletion_pair_scale_left, omegaHaarCompletion_scale_mul]
    rw [alternating_add, mul_comm _ (alternating i), mul_assoc]

theorem parity_cross : prod P U = scale (-𝟙) (prod U P) := by
    have h := congrArg (fun a : Op p g => prod a P) flipTime_shift
    change prod (prod (prod P U) P) P = prod (scale (-𝟙) U) P at h
    rw [parity_assoc (prod P U), parity_square, scale_prod] at h
    apply op_ext
    intro j
    exact congrArg (fun a : Op p g => read (a.run (mode p g j))) h

theorem crossing_unique (a b : Op p g) (c : F)
    (h0 : a.run (mode p g o) = b.run (mode p g o))
    (ha : prod a U = scale c (prod U a))
    (hb : prod b U = scale c (prod U b)) : a = b := by
    apply op_ext
    intro j
    have h (k : TreeN) : a.run (mode p g k) = b.run (mode p g k) := by
        induction k with
        | nil => exact h0
        | cons t k ih =>
            cases t
            change a.run (mode p g (s k)) = b.run (mode p g (s k))
            rw [← shift_mode]
            change (prod a U).run (mode p g k) = (prod b U).run (mode p g k)
            rw [ha, hb]
            exact congrArg (fun x => stretch c ((U).run x)) ih
    rw [h]

theorem parity_unique (a : Op p g) (h0 : a.run (mode p g o) = mode p g o)
    (ha : prod a U = scale (-𝟙) (prod U a)) : a = P :=
    crossing_unique a P (-𝟙) (h0.trans parity_first.symm) ha parity_cross

theorem crossing_real_square (a : Op p g) (c : F)
    (h0 : a.run (mode p g o) = mode p g o)
    (ha : prod a U = scale c (prod U a))
    (hi : ∀ x : Arm p g, form (a.run x) (a.run x) = form x x) : c * c = 𝟙 := by
    have h1 : a.run (mode p g (s o)) = stretch c (mode p g (s o)) := by
        rw [← shift_mode]
        change (prod a U).run (mode p g o) = _
        rw [ha]
        change stretch c ((U).run (a.run (mode p g o))) = _
        rw [h0]
    have h := hi (mode p g (s o))
    rw [h1] at h
    unfold form at h
    rw [stretch_read, omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_right] at h
    change c * (c * B p (X p g (s o)) (X p g (s o))) =
        B p (X p g (s o)) (X p g (s o)) at h
    rw [ff_o6_lateral_unit, mul_one] at h
    exact h

theorem crossing_real_period (a : Op p g) (c : F)
    (h0 : a.run (mode p g o) = mode p g o)
    (ha : prod a U = scale c (prod U a))
    (hi : ∀ x : Arm p g, form (a.run x) (a.run x) = form x x) : prod a a = I := by
    have hc := crossing_real_square a c h0 ha hi
    have hs (x : Arm p g) : a.run ((U).run x) = stretch c ((U).run (a.run x)) :=
        congrArg (fun b : Op p g => b.run x) ha
    apply op_ext
    intro j
    have h (k : TreeN) : a.run (a.run (mode p g k)) = mode p g k := by
        induction k with
        | nil =>
            change a.run (a.run (mode p g o)) = mode p g o
            rw [h0, h0]
        | cons t k ih =>
            cases t
            change a.run (a.run (mode p g (s k))) = mode p g (s k)
            rw [← shift_mode, hs, run_scale, hs, ih]
            apply read_injective
            rw [stretch_read, stretch_read, omegaHaarCompletion_scale_mul, hc,
                omegaHaarCompletion_scale_one]
    exact congrArg read (h j)

def twoStep (t : Bool) (a : Op p g) : Op p g := if t then flipTime a else a

theorem twoStep_zero (a : Op p g) : twoStep false a = a := rfl

theorem twoStep_compose (t u : Bool) (a : Op p g) :
    twoStep t (twoStep u a) = twoStep (Bool.xor t u) a := by
    cases t
    · cases u <;> rfl
    · cases u
      · rfl
      · exact flipTime_twice a

theorem crossing_real_classification (a : Op p g) (c : F)
    (h0 : a.run (mode p g o) = mode p g o)
    (ha : prod a U = scale c (prod U a))
    (hi : ∀ x : Arm p g, form (a.run x) (a.run x) = form x x) :
    (c = 𝟙 ∧ a = I) ∨ (c = -𝟙 ∧ a = P) := by
    have hc := crossing_real_square a c h0 ha hi
    have h1 : (𝟘 : F) ≤ 𝟙 := TreeR.le_of_lt TreeR.zero_lt_one
    have only (d : F) (hd : 𝟘 < d) (hs : d * d = 𝟙) : d = 𝟙 :=
        (r84C_sqrtR_unique 𝟙 d h1 (TreeR.le_of_lt hd) hs).trans
          (r84C_sqrtR_unique 𝟙 𝟙 h1 h1 (one_mul _)).symm
    have hn : RApart c 𝟘 := by
        apply TreeR.apart_of_apart_mul_left (y := c)
        rw [hc]
        exact Or.inr TreeR.zero_lt_one
    rcases hn with h | h
    · have hp := TreeR.add_lt_add_right (-c) h
      rw [add_neg_cancel, zero_add] at hp
      have hs : -c * -c = 𝟙 := by rw [neg_mul, mul_neg, neg_neg, hc]
      have he := congrArg (fun z : F => -z) (only (-c) hp hs)
      change - -c = -𝟙 at he
      rw [neg_neg] at he
      rw [he] at ha
      exact Or.inr ⟨he, parity_unique a h0 ha⟩
    · have he := only c h hc
      rw [he] at ha
      refine Or.inl ⟨he, crossing_unique a I 𝟙 h0 ha ?_⟩
      apply op_ext
      intro j
      change read ((U).run (mode p g j)) = read (stretch 𝟙 ((U).run (mode p g j)))
      rw [stretch_read, omegaHaarCompletion_scale_one]

theorem crossing_divisible_trivial {Time : Type} (a : Time → Op p g) (c : Time → F)
    (half : ∀ t, ∃ h, a t = prod (a h) (a h))
    (h0 : ∀ t, (a t).run (mode p g o) = mode p g o)
    (ha : ∀ t, prod (a t) U = scale (c t) (prod U (a t)))
    (hi : ∀ t (x : Arm p g), form ((a t).run x) ((a t).run x) = form x x)
    (t : Time) : a t = I := by
    obtain ⟨h,hh⟩ := half t
    exact hh.trans (crossing_real_period (a h) (c h) (h0 h) (ha h) (hi h))

end LocalStar.Rootless.PaperG.Dynamics
