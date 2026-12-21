import Phase3_0244.CL205GFiniteResponse

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.PaperG

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "X" => ffLateralOut
local notation "C" => FFO6WindowCore
local notation "L" => ffO6LateralLadder
local notation "w" => ffO6LadderWeight
local notation "W" => ffO6WeightedWindow

variable {p : N} {g : FFLateralSite}

def countRange (p : N) (g : FFLateralSite) : TreeN → H p → H p
    | [], x => x
    | _ :: n, x => L p g false (countRange p g n (L p g true x))

def countSum (p : N) (g : FFLateralSite) : TreeN → H p → H p
    | [], _ => Z p
    | _ :: n, x => A p (countSum p g n x) (countRange p g (s n) x)

private theorem ladder_add (v : Bool) (x y : H p) :
    L p g v (A p x y) = A p (L p g v x) (L p g v y) := by
    unfold ffO6LateralLadder
    simp only [omegaHaarCompletion_reminimize_add, ff_lateral_limit_add]

private theorem ladder_scale (v : Bool) (c : F) (x : H p) :
    L p g v (S p c x) = S p c (L p g v x) := by
    unfold ffO6LateralLadder
    simp only [omegaHaarCompletion_reminimize_scale, ff_lateral_limit_scale]

theorem count_range_symmetric (n : TreeN) (x y : H p) :
    B p (countRange p g n x) y = B p x (countRange p g n y) := by
    induction n generalizing x y with
    | nil => rfl
    | cons h n ih =>
        rw [countRange, countRange, ff_o6_lateral_ladder_adjoint, ih,
            omegaHaarCompletion_pair_comm p x, ff_o6_lateral_ladder_adjoint,
            omegaHaarCompletion_pair_comm p (countRange p g n (L p g true y))]

theorem count_symmetric (n : TreeN) (x y : H p) :
    B p (countSum p g n x) y = B p x (countSum p g n y) := by
    induction n with
    | nil =>
        rw [countSum, countSum, omegaHaarCompletion_pair_zero_left, omegaHaarCompletion_pair_zero_right]
    | cons h n ih =>
        rw [countSum, countSum, omegaHaarCompletion_pair_add_left, omegaHaarCompletion_pair_add_right,
            ih, count_range_symmetric]

theorem count_add (n : TreeN) (x y : H p) :
    countSum p g n (A p x y) = A p (countSum p g n x) (countSum p g n y) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← count_symmetric, omegaHaarCompletion_pair_add_right, omegaHaarCompletion_pair_add_right,
        count_symmetric, count_symmetric]

theorem count_scale (n : TreeN) (c : F) (x : H p) :
    countSum p g n (S p c x) = S p c (countSum p g n x) := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← count_symmetric, omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
        count_symmetric]

theorem count_zero (n : TreeN) :
    countSum p g n (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [← count_symmetric, omegaHaarCompletion_pair_zero_right, omegaHaarCompletion_pair_zero_right]

theorem count_step (n : TreeN) (x : H p) :
    countSum p g (s n) x = L p g false (A p (L p g true x) (countSum p g n (L p g true x))) := by
    induction n with
    | nil =>
        change A p (Z p) (L p g false (L p g true x)) = L p g false (A p (L p g true x) (Z p))
        rw [omegaHaarCompletion_zero_add, omegaHaarCompletion_add_zero]
    | cons h n ih =>
        cases h
        change A p (countSum p g (s n) x) (L p g false (countRange p g (s n) (L p g true x))) =
            L p g false (A p (L p g true x)
                (A p (countSum p g n (L p g true x)) (countRange p g (s n) (L p g true x))))
        rw [ih, ← omegaHaarCompletion_add_assoc, ← ladder_add]

theorem count_vacuum (n : TreeN) : countSum p g n (X p g o) = Z p := by
    cases n with
    | nil => rfl
    | cons t n =>
        cases t
        change countSum p g (s n) _ = _
        rw [count_step, ff_o6_lateral_ladder_lower_first, count_zero,
            omegaHaarCompletion_add_zero, ff_o6_lateral_ladder_zero]

theorem count_mode (n j : TreeN) (hj : TreeN.PathLE j n) :
    countSum p g n (X p g j) = S p (ffO6LadderCount j) (X p g j) := by
    induction hj with
    | zero_le n =>
        change countSum p g n (X p g o) = S p 𝟘 (X p g o)
        rw [count_vacuum, omegaHaarCompletion_scale_zero]
    | @succ_le j n t u h ih =>
        cases t
        cases u
        have hc : ffO6LadderCount (s j) = 𝟙 + ffO6LadderCount j := by
            change ofQ ((𝟙 : QStar) + natCast j) = _
            rw [ofQ_add, ofQ_one]
            rfl
        change countSum p g (s n) (X p g (s j)) = S p (ffO6LadderCount (s j)) (X p g (s j))
        rw [count_step, ff_o6_lateral_ladder_lower, ih, ladder_add, ladder_scale,
            ff_o6_lateral_ladder_raise, hc, omegaHaarCompletion_scale_add_scalar,
            omegaHaarCompletion_scale_one]

theorem count_stable (k n m : TreeN) (hn : TreeN.PathLE k n) (hm : TreeN.PathLE k m)
    {x : H p} (hx : C p g k x) : countSum p g n x = countSum p g m x := by
    induction hx with
    | zero => rw [count_zero, count_zero]
    | mode j hj =>
        rw [count_mode n j (TreeN.le_trans (TreeN.le_of_lt hj) hn),
            count_mode m j (TreeN.le_trans (TreeN.le_of_lt hj) hm)]
    | scale c hx ih => rw [count_scale, count_scale, ih]
    | add hx hy ix iy => rw [count_add, count_add, ix, iy]

theorem count_preserves_core (k : TreeN) {x : H p} (hx : C p g k x) :
    C p g k (countSum p g k x) := by
    induction hx with
    | zero =>
        rw [count_zero]
        exact FFO6WindowCore.zero
    | mode j hj =>
        rw [count_mode k j (TreeN.le_of_lt hj)]
        exact FFO6WindowCore.scale _ (FFO6WindowCore.mode j hj)
    | scale c hx ih =>
        rw [count_scale]
        exact FFO6WindowCore.scale c ih
    | add hx hy ix iy =>
        rw [count_add]
        exact FFO6WindowCore.add ix iy

def countRep (x : ArmRep p g) : ArmRep p g :=
    ⟨x.size, countSum p g x.size x.vec, count_preserves_core x.size x.supported⟩

def number : Arm p g → Arm p g :=
    Quot.lift (fun x => put (countRep x)) (by
        intro a b h
        apply Quot.sound
        change a.vec = b.vec at h
        change countSum p g a.size a.vec = countSum p g b.size b.vec
        rcases TreeN.le_total a.size b.size with hle | hle
        · rw [count_stable a.size _ _ (TreeN.le_refl _) hle a.supported, h]
        · rw [count_stable b.size _ _ (TreeN.le_refl _) hle b.supported, h])

theorem number_read (x : Arm p g) {n : TreeN} (hx : C p g n (read x)) :
    read (number x) = countSum p g n (read x) := by
    have e : x = put (⟨n,read x,hx⟩ : ArmRep p g) := read_injective _ _ rfl
    exact congrArg (fun y : Arm p g => read (number y)) e

theorem number_mode (j : TreeN) :
    read (number (mode p g j)) = S p (ffO6LadderCount j) (X p g j) :=
    count_mode (s j) j (TreeN.le_of_lt (TreeN.lt_succ_self _))

theorem count_lift {k : TreeN} {x : H p} (hx : C p g k x) :
    C p g (s k) (L p g false x) ∧ L p g true (L p g false x) = x := by
    induction hx with
    | zero =>
        rw [ff_o6_lateral_ladder_zero, ff_o6_lateral_ladder_zero]
        exact ⟨FFO6WindowCore.zero,rfl⟩
    | mode j hj =>
        rw [ff_o6_lateral_ladder_raise, ff_o6_lateral_ladder_lower]
        exact ⟨FFO6WindowCore.mode (s j) (TreeN.PathLT.succ_lt _ _ hj),rfl⟩
    | scale c hx ih =>
        rw [ladder_scale, ladder_scale, ih.2]
        exact ⟨FFO6WindowCore.scale c ih.1,rfl⟩
    | add hx hy ix iy =>
        rw [ladder_add, ladder_add, ix.2, iy.2]
        exact ⟨FFO6WindowCore.add ix.1 iy.1,rfl⟩

theorem count_lower (k : TreeN) {x : H p} (hx : C p g (s k) x) :
    C p g k (L p g true x) := by
    induction hx with
    | zero =>
        rw [ff_o6_lateral_ladder_zero]
        exact FFO6WindowCore.zero
    | mode j hj =>
        cases j with
        | nil =>
            change C p g k (L p g true (X p g o))
            rw [ff_o6_lateral_ladder_lower_first]
            exact FFO6WindowCore.zero
        | cons t j =>
            cases t
            cases hj with
            | succ_lt _ _ hj =>
                change C p g k (L p g true (X p g (s j)))
                rw [ff_o6_lateral_ladder_lower]
                exact FFO6WindowCore.mode j hj
    | scale c hx ih =>
        rw [ladder_scale]
        exact FFO6WindowCore.scale c ih
    | add hx hy ix iy =>
        rw [ladder_add]
        exact FFO6WindowCore.add ix iy

theorem count_unit_window (v : Bool) (k : TreeN) {x : H p} (hx : C p g k x) :
    W p g (fun _ => 𝟙) v k x = L p g v x := by
    induction hx with
    | zero => rw [ff_o6_window_zero, ff_o6_lateral_ladder_zero]
    | mode j hj =>
        cases v
        · exact (ff_o6_window_inside p g (fun _ => 𝟙) false k j hj).trans
            ((omegaHaarCompletion_scale_one p _).trans (ff_o6_lateral_ladder_raise p g j).symm)
        · cases j with
          | nil => exact (ff_o6_window_lower_first p g _ k).trans (ff_o6_lateral_ladder_lower_first p g).symm
          | cons t i =>
            cases t
            have hi := TreeN.lt_trans (TreeN.lt_succ_self i) hj
            exact (ff_o6_window_inside p g (fun _ => 𝟙) true k i hi).trans
                ((omegaHaarCompletion_scale_one p _).trans (ff_o6_lateral_ladder_lower p g i).symm)
    | scale c hx ih => rw [ff_o6_weighted_window_scale, ladder_scale, ih]
    | add hx hy ix iy => rw [ff_o6_weighted_window_add, ladder_add, ix, iy]

theorem count_unit_read (x : Arm p g) (v : Bool) :
    read (act (fun _ => 𝟙) v x) = L p g v (read x) := by
    obtain ⟨k,h⟩ := arm_support x
    rw [act_from_support _ _ x h, count_unit_window v k h]

theorem number_raise (x : Arm p g) :
    read (number (act (fun _ => 𝟙) false x)) =
        A p (L p g false (read x)) (L p g false (read (number x))) := by
    obtain ⟨k,h⟩ := arm_support x
    obtain ⟨hu,hd⟩ := count_lift h
    have hc : C p g (s k) (read (act (fun _ => 𝟙) false x)) := by
        rw [count_unit_read]
        exact hu
    rw [number_read _ hc, count_unit_read, count_step, hd, ladder_add, number_read x h]

theorem number_symmetric (x y : Arm p g) :
    B p (read (number x)) (read y) = B p (read x) (read (number y)) := by
    obtain ⟨k,hx⟩ := arm_support x
    obtain ⟨l,hy⟩ := arm_support y
    rw [number_read _ (core_mono (TreeN.le_maxN_left k l) hx),
        number_read _ (core_mono (TreeN.le_maxN_right k l) hy), count_symmetric]

def countExpr (p : N) (g : FFLateralSite) : TreeN → R181ResponseExpr
    | [] => .scale 𝟘 .unit
    | _ :: n => .product (windowExpr p g (fun _ => 𝟙) false (s n))
        (.product (.sum .unit (countExpr p g n)) (windowExpr p g (fun _ => 𝟙) true (s n)))

theorem count_realized (k : TreeN) {x : H p} (hx : C p g k x) :
    r181ResponseEval p (countExpr p g k) x = countSum p g k x := by
    induction k generalizing x with
    | nil => exact omegaHaarCompletion_scale_zero p x
    | cons t k ih =>
        cases t
        have hd := count_lower k hx
        have hu := core_mono (TreeN.le_of_lt (TreeN.lt_succ_self k))
            (FFO6WindowCore.add hd (count_preserves_core k hd))
        let dn := windowExpr p g (fun _ => 𝟙) true (s k)
        change r181ResponseEval p (windowExpr p g (fun _ => 𝟙) false (s k))
            (A p (r181ResponseEval p dn x) (r181ResponseEval p (countExpr p g k)
                (r181ResponseEval p dn x))) = countSum p g (s k) x
        unfold dn
        rw [window_realized, window_realized, count_unit_window _ (s k) hx, ih hd,
            count_unit_window _ _ hu, count_step]

theorem number_response (x : Arm p g) {k : TreeN} (hx : C p g k (read x)) :
    r181ResponseEval p (countExpr p g k) (read x) = read (number x) := by
    rw [number_read _ hx, count_realized k hx]

theorem number_factor_iff (p : N) (g : FFLateralSite) (u : TreeN → F) (r : F) :
    (∀ x : Arm p g, read (act u false (act u true x)) = S p r (read (number x))) ↔
        ∀ j : TreeN, u j * u j = ffO6LadderCount (s j) * r := by
    constructor
    · intro h j
      have hm := h (mode p g (s j))
      have hh := FFO6WindowCore.scale (u j)
          (FFO6WindowCore.mode (p := p) (g := g) j (TreeN.lt_succ_self j))
      have hh' : C p g (s j) (read (act u true (mode p g (s j)))) := by
          rw [lower_mode]
          exact hh
      have hf : W p g u false (s j) (X p g j) = S p (u j) (X p g (s j)) :=
          ff_o6_window_inside p g u false (s j) j (TreeN.lt_succ_self j)
      rw [act_from_support _ _ _ hh', lower_mode, ff_o6_weighted_window_scale, hf,
          omegaHaarCompletion_scale_mul, number_mode, omegaHaarCompletion_scale_mul,
          mul_comm r] at hm
      have hb := congrArg (B p (X p g (s j))) hm
      rw [omegaHaarCompletion_pair_scale_right, omegaHaarCompletion_pair_scale_right,
          ff_o6_lateral_unit, mul_one, mul_one] at hb
      exact hb
    · intro h x
      have core (k : TreeN) {y : H p} (hy : C p g k y) :
          W p g u false k (W p g u true k y) = S p r (countSum p g k y) := by
          induction hy with
          | zero =>
            rw [ff_o6_window_zero, ff_o6_window_zero, count_zero,
                omegaHaarCompletion_scale_zeroVector]
          | mode j hj =>
            rw [count_mode k j (TreeN.le_of_lt hj), omegaHaarCompletion_scale_mul, mul_comm r]
            cases j with
            | nil =>
                change W p g u false k (W p g u true k (X p g o)) = S p (𝟘 * r) _
                rw [ff_o6_window_lower_first, ff_o6_window_zero, zero_mul,
                    omegaHaarCompletion_scale_zero]
            | cons t j =>
                cases t
                have hi := TreeN.lt_trans (TreeN.lt_succ_self j) hj
                have hu : W p g u false k (X p g j) = S p (u j) (X p g (s j)) :=
                    ff_o6_window_inside p g u false k j hi
                have hd : W p g u true k (X p g (s j)) = S p (u j) (X p g j) :=
                    ff_o6_window_inside p g u true k j hi
                change W p g u false k (W p g u true k (X p g (s j))) = _
                rw [hd, ff_o6_weighted_window_scale, hu, omegaHaarCompletion_scale_mul, h]
                rfl
          | scale c hx ih =>
            rw [ff_o6_weighted_window_scale, ff_o6_weighted_window_scale, ih,
                count_scale, omegaHaarCompletion_scale_mul, omegaHaarCompletion_scale_mul,
                mul_comm c r]
          | add hx hy ix iy =>
            rw [ff_o6_weighted_window_add, ff_o6_weighted_window_add, ix, iy, count_add,
                omegaHaarCompletion_scale_add]
      obtain ⟨k,hx⟩ := arm_support x
      have ht := core_mono (TreeN.le_of_lt (TreeN.lt_succ_self k)) hx
      have hd : C p g (s k) (read (act u true x)) := by
          rw [act_from_support _ _ _ hx]
          exact ff_o6_weighted_window_range _ _ _ _ _ _
      rw [act_from_support _ _ _ hd, act_from_support _ _ _ ht, number_read _ ht, core _ ht]

theorem number_weighted (r : F) (hr : 𝟘 ≤ r) (x : Arm p g) :
    read (act (w r) false (act (w r) true x)) = S p r (read (number x)) :=
    (number_factor_iff p g (w r) r).mpr (ff_o6_ladder_weight_squares r hr) x

theorem number_unit (x : Arm p g) :
    act (w 𝟙) false (act (w 𝟙) true x) = number x := by
    apply read_injective
    rw [number_weighted _ (TreeR.le_of_lt TreeR.zero_lt_one), omegaHaarCompletion_scale_one]

theorem count_range_core (n : TreeN) {x : H p} {k : TreeN} (hx : C p g k x) :
    ∃ l, C p g l (countRange p g n x) := by
    induction n generalizing x with
    | nil => exact ⟨k,hx⟩
    | cons t n ih =>
        have hd := count_lower k (core_mono (TreeN.le_of_lt (TreeN.lt_succ_self k)) hx)
        obtain ⟨l,hl⟩ := ih hd
        exact ⟨s l,(count_lift hl).1⟩

theorem count_range_nested {i j : TreeN} (h : TreeN.PathLE i j)
    {k : TreeN} {x : H p} (hx : C p g k x) :
    countRange p g i (countRange p g j x) = countRange p g j x ∧
        countRange p g j (countRange p g i x) = countRange p g j x := by
    induction h generalizing x with
    | zero_le j => exact ⟨rfl,rfl⟩
    | @succ_le i j a b h ih =>
        have hd := count_lower k (core_mono (TreeN.le_of_lt (TreeN.lt_succ_self k)) hx)
        obtain ⟨l,hl⟩ := count_range_core i hd
        obtain ⟨m,hm⟩ := count_range_core j hd
        obtain ⟨hi,hj⟩ := ih hd
        simp only [countRange, (count_lift hl).2, (count_lift hm).2, hi, hj, and_self]

theorem count_range_project (n : TreeN) {k : TreeN} {x : H p} (hx : C p g k x) :
    countRange p g n (countRange p g n x) = countRange p g n x :=
    (count_range_nested (TreeN.le_refl n) hx).1

theorem count_range_nonneg (n : TreeN) (x : H p) :
    𝟘 ≤ B p x (countRange p g n x) := by
    induction n generalizing x with
    | nil =>
        rw [countRange, omegaHaarCompletion_pair_self]
        exact omegaHaarCompletion_energy_nonneg p x
    | cons t n ih =>
        rw [countRange, omegaHaarCompletion_pair_comm, ff_o6_lateral_ladder_adjoint,
            omegaHaarCompletion_pair_comm]
        exact ih (L p g true x)

theorem count_nonneg (n : TreeN) (x : H p) :
    𝟘 ≤ B p x (countSum p g n x) := by
    induction n with
    | nil =>
        rw [countSum, omegaHaarCompletion_pair_zero_right]
        exact TreeR.le_refl _
    | cons t n ih =>
        rw [countSum, omegaHaarCompletion_pair_add_right]
        have h := TreeR.add_le_add ih (count_range_nonneg (g := g) (s n) x)
        rw [zero_add] at h
        exact h

theorem number_nonneg (x : Arm p g) :
    𝟘 ≤ B p (read x) (read (number x)) := by
    obtain ⟨k,hx⟩ := arm_support x
    rw [number_read _ hx]
    exact count_nonneg _ _

theorem number_no_energy_bound (p : N) (g : FFLateralSite) (b : F) :
    ∃ x : Arm p g, omegaHaarCompletion_energy p (read x) = 𝟙 ∧
        b < omegaHaarCompletion_energy p (read (number x)) := by
    obtain ⟨j,hj⟩ := TreeR.archimedean b
    have hc : ffO6LadderCount j < ffO6LadderCount (s j) :=
        TreeR.ofQ_lt_ofQ (TOField.natCast_lt (TreeN.lt_succ_self j))
    have ht : ffO6LadderCount (s o) ≤ ffO6LadderCount (s j) :=
        TreeR.ofQ_le_ofQ (TOField.natCast_le (TreeN.PathLE.succ_le _ _ (TreeN.zero_le j)))
    change ofQ ((𝟙 : QStar) + 𝟘) ≤ _ at ht
    rw [add_zero, ofQ_one] at ht
    have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_trans (TreeR.le_of_lt TreeR.zero_lt_one) ht) ht
    rw [mul_one] at h
    refine ⟨mode p g (s j),?_,?_⟩
    · rw [← omegaHaarCompletion_pair_self]
      exact ff_o6_lateral_unit p g (s j)
    · rw [number_mode, omegaHaarCompletion_energy_scale, ← omegaHaarCompletion_pair_self,
          ff_o6_lateral_unit, mul_one]
      exact TreeR.lt_of_lt_of_le (TreeR.lt_trans hj hc) h

theorem number_no_single_response (p : N) (g : FFLateralSite) (f : R181ResponseAlgebra p) :
    ∃ x : Arm p g, omegaHaarCompletion_energy p (read x) = 𝟙 ∧
        omegaHaarCompletion_energy p (r181AlgebraRep p f (read x)) <
        omegaHaarCompletion_energy p (read (number x)) := by
    induction f using Quot.ind with
    | mk t =>
        obtain ⟨c,hc⟩ := response_ball_bound p t 𝟙
        obtain ⟨x,hx,hlt⟩ := number_no_energy_bound p g c
        refine ⟨x,hx,?_⟩
        exact TreeR.lt_of_le_of_lt (hc (read x) (by rw [hx]; exact TreeR.le_refl _)) hlt

end LocalStar.Rootless.PaperG
