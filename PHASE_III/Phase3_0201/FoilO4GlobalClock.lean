import Phase3_0201.FoilR249CrossingRange
import Phase3_0199.GenesisFoilAdjacentTransport

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "K" => omegaHaarCompletion_commutator
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "G" => omegaHaarCompletion_add
local notation "C" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
private abbrev ffO4Q (p : N) (b : TreeN) := r249Base p b
private abbrev ffO4A (p : N) (b : TreeN) (c : Child (r248Arity b)) := r249Deep p b (TreeN.succ b) [c]
private abbrev ffO4V (p : N) (b : TreeN) (c : Child (r248Arity b)) := r249Eta p b [c]
private abbrev ffO4G (b : TreeN) := ofQ (ffAngleEnergyQ (ffGapAdjacent b))
local notation "J" => ffFoilAdjacentJ
local notation "X" => ffFoilAdjacentChart

theorem ff_o4_chart_commutator_square (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    K p (ffO4Q p b) (ffO4A p b c) (K p (ffO4Q p b) (ffO4A p b c) (X p b c x y)) =
        S p (-(ffO4G b)) (X p b c x y) := by
    let k := K p (ffO4Q p b) (ffO4A p b c)
    let e := ffO4V p b c
    let f := J p b c e
    let r := ffFoilAdjacentNormalizer b
    have hs : OmegaHaarSkewOperator p k := omegaHaarSkewOperator_commutator p _ _
    have h : k (k e) = S p (-(ffO4G b)) e := by
        have h0 := omegaHaarAngleMode_commutator_square p (ffO4Q p b) (ffO4A p b c) (ofQ (ffGapAdjacent b)) e
            (p3cy_adjacent_angle_mode p b c)
        have hn : (𝟙 + -ofQ (ffGapAdjacent b))*ofQ (ffGapAdjacent b) = ffO4G b := by
            unfold ffO4G ffAngleEnergyQ
            rw [ofQ_mul,ofQ_add,ofQ_one,ofQ_neg]
        rw [hn] at h0
        exact h0
    have hh : k (k f) = S p (-(ffO4G b)) f := by
        change k (k (S p r (k e))) = S p (-(ffO4G b)) (S p r (k e))
        rw [omegaHaarSkewOperator_scale p k hs,omegaHaarSkewOperator_scale p k hs,h,
            omegaHaarSkewOperator_scale p k hs,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
            mul_comm r (-(ffO4G b))]
    change k (k (G p (S p x e) (S p y f))) = S p (-(ffO4G b)) (G p (S p x e) (S p y f))
    rw [omegaHaarSkewOperator_add p k hs,omegaHaarSkewOperator_add p k hs,
        omegaHaarSkewOperator_scale p k hs,omegaHaarSkewOperator_scale p k hs,
        omegaHaarSkewOperator_scale p k hs,omegaHaarSkewOperator_scale p k hs,h,hh,
        omegaHaarCompletion_scale_add,omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,
        omegaHaarCompletion_scale_mul,omegaHaarCompletion_scale_mul,mul_comm x (-(ffO4G b)),mul_comm y (-(ffO4G b))]

theorem ff_o4_chart_commutator_energy (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) :
    E p (K p (ffO4Q p b) (ffO4A p b c) (X p b c x y)) = (ffO4G b)*E p (X p b c x y) := by
    rw [omegaHaarCompletion_commutator_square_energy,ff_o4_chart_commutator_square,
        omegaHaarCompletion_pair_scale_right,neg_mul,neg_neg,omegaHaarCompletion_pair_self]

theorem ff_o4_visible_unit_attains (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    E p (ffO4V p b c) = 𝟙 ∧ E p (K p (ffO4Q p b) (ffO4A p b c) (ffO4V p b c)) = ffO4G b := by
    have h : X p b c 𝟙 𝟘 = ffO4V p b c := by
        change G p (S p 𝟙 (ffO4V p b c)) (S p 𝟘 (J p b c (ffO4V p b c))) = _
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    have he := p3cy_adjacent_angle_unit p b c
    have hk := ff_o4_chart_commutator_energy p b c 𝟙 𝟘
    rw [h,he,mul_one] at hk
    exact ⟨he,hk⟩

private theorem ff_o4_dark_commutator_line (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p)
    (hx : P p (ffO4Q p b) x = Z p) :
    ∃ t : F, K p (ffO4Q p b) (ffO4A p b c) x = S p t (ffO4V p b c) := by
    let y := P p (ffO4Q p b) (P p (ffO4A p b c) x)
    let l := r249CL b (TreeN.succ b) [c]
    let n := r249CN b (TreeN.succ b) [c]
    let mid := r247Emid p (ffO4Q p b) (ffO4A p b c) l n
    have hlt : TreeN.PathLT b (TreeN.succ b) := TreeN.lt_succ_self _
    have hm : mid y = y := ff_r249_middle_contains_crossing p (ffO4Q p b) (ffO4A p b c) l n
        (r249C_path_poly p b _ (TreeN.le_of_lt hlt) c [])
        (r249C_normalizes b _ hlt c []) x hx
    refine ⟨r249CK b [c] * B p y (ffO4V p b c),?_⟩
    calc
        K p (ffO4Q p b) (ffO4A p b c) x = y := by
            unfold omegaHaarCompletion_commutator
            rw [hx,omegaHaarCompletion_reminimize_zero]
            apply omegaHaarCompletion_pair_ext p
            intro t
            rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]
        _ = mid y := hm.symm
        _ = _ := r249C_path_rank_one p b (TreeN.succ b) hlt c [] y

theorem ff_o4_global_commutator_two_modes (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p) :
    let k := K p (ffO4Q p b) (ffO4A p b c)
    let e := ffO4V p b c
    k x = D p (S p (B p e x) (k e)) (S p (B p (k e) x) e) := by
    dsimp only
    let u := ffO4Q p b
    let d := ffO4A p b c
    let e := ffO4V p b c
    let k := K p u d
    change k x = D p (S p (B p e x) (k e)) (S p (B p (k e) x) e)
    have hs : OmegaHaarSkewOperator p k := omegaHaarSkewOperator_commutator p _ _
    have hef : P p u e = e := r249_eta_fixed p b [c]
    have he : B p e e = 𝟙 := by
        rw [omegaHaarCompletion_pair_self]
        exact p3cy_adjacent_angle_unit p b c
    have ph (y : H p) : P p u (k (P p u y)) = Z p := by
        unfold k omegaHaarCompletion_commutator
        rw [omegaHaarCompletion_reminimize_idem,omegaHaarCompletion_reminimize_difference,
            omegaHaarCompletion_reminimize_idem]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have dh (y : H p) : P p u (C p u y) = Z p := by
        change P p u (D p y (P p u y)) = _
        rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem]
        exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl
    have ch (y : H p) : k (C p u y) = S p (-(B p (k e) y)) e := by
        obtain ⟨t,ht⟩ := ff_o4_dark_commutator_line p b c (C p u y) (dh y)
        change k (C p u y) = S p t e at ht
        have hk : P p u (k e) = Z p := by
            have hh := ph e
            rw [hef] at hh
            exact hh
        have hty : B p (k e) (C p u y) = B p (k e) y := by
            change B p (k e) (D p y (P p u y)) = _
            rw [omegaHaarCompletion_pair_difference_right,
                ← omegaHaarCompletion_reminimize_selfAdjoint p u (k e) y,hk,
                omegaHaarCompletion_pair_zero_left,neg_zero,add_zero]
        have ht' := congrArg (B p e) ht
        rw [omegaHaarCompletion_pair_scale_right,he,mul_one,
            omegaHaarSkewOperator_pair_right p k hs] at ht'
        rw [ht,← ht',hty]
    have proj (y : H p) : P p u (k y) = S p (-(B p (k e) y)) e := by
        calc
            _ = P p u (k (G p (P p u y) (C p u y))) := by rw [omegaHaarCompletion_residual_decompose]
            _ = _ := by
                rw [omegaHaarSkewOperator_add p k hs,omegaHaarCompletion_reminimize_add,ph,ch,
                    omegaHaarCompletion_reminimize_scale,hef,omegaHaarCompletion_zero_add]
    have vis : k (P p u x) = S p (B p e x) (k e) := by
        apply omegaHaarCompletion_pair_ext p
        intro y
        rw [omegaHaarSkewOperator_pair_right p k hs y (P p u x),
            ← omegaHaarCompletion_reminimize_selfAdjoint p u (k y) x,proj,
            omegaHaarCompletion_pair_scale_left,neg_mul,neg_neg,omegaHaarCompletion_pair_scale_right,
            omegaHaarCompletion_pair_comm p (k e) y,mul_comm]
    calc
        k x = k (G p (P p u x) (C p u x)) := by rw [omegaHaarCompletion_residual_decompose]
        _ = _ := by
            rw [omegaHaarSkewOperator_add p k hs,vis,ch]
            apply omegaHaarCompletion_pair_ext p
            intro t
            simp only [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
                omegaHaarCompletion_pair_scale_right,neg_mul]

def ffO4ActiveProjection (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p) : H p :=
    X p b c (B p (ffO4V p b c) x) (B p (J p b c (ffO4V p b c)) x)

theorem ff_o4_active_projection_le (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p) :
    E p (ffO4ActiveProjection p b c x) ≤ E p x := by
    let e := ffO4V p b c
    let f := J p b c e
    let u := B p e x
    let v := B p f x
    let y := ffO4ActiveProjection p b c x
    have h : B p y x = B p y y := by
        change B p (G p (S p u e) (S p v f)) x = B p (X p b c u v) (X p b c u v)
        rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
            omegaHaarCompletion_pair_scale_left,ff_foil_adjacent_chart_pair]
    have hh : B p x y = B p y y := (omegaHaarCompletion_pair_comm p x y).trans h
    have hd : E p (D p x y) = E p x + -E p y := by
        rw [← omegaHaarCompletion_pair_self p (D p x y),omegaHaarCompletion_pair_difference_left,
            omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,hh,h,
            add_neg_cancel,neg_zero,add_zero,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    change E p y ≤ E p x
    show RNonneg (E p x + -E p y)
    rw [← hd]
    exact (TreeR.nonneg_iff _).1 (omegaHaarCompletion_energy_nonneg p _)

theorem ff_o4_global_commutator_factors (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p) :
    K p (ffO4Q p b) (ffO4A p b c) x =
        K p (ffO4Q p b) (ffO4A p b c) (ffO4ActiveProjection p b c x) := by
    let k := K p (ffO4Q p b) (ffO4A p b c)
    let e := ffO4V p b c
    let f := J p b c e
    let r := ffFoilAdjacentNormalizer b
    let y := ffO4ActiveProjection p b c x
    have hrg : (r*r)*ffO4G b = 𝟙 := by
        have h := ff_foil_adjacent_normalizes b c
        have hf : (𝟙 + -ofQ (ffGapAdjacent b))*ofQ (ffGapAdjacent b) = ffO4G b := by
            unfold ffO4G ffAngleEnergyQ
            rw [ofQ_mul,ofQ_add,ofQ_one,ofQ_neg]
        rw [hf] at h
        exact h
    have hk : k e = S p (r*ffO4G b) f := by
        change k e = S p (r*ffO4G b) (S p r (k e))
        rw [omegaHaarCompletion_scale_mul,mul_right_comm r (ffO4G b) r,hrg,omegaHaarCompletion_scale_one]
    have hy := ff_foil_adjacent_read_chart p b c (B p e x) (B p f x)
    have h1 : B p e y = B p e x := congrArg Prod.fst hy
    have h2 : B p f y = B p f x := congrArg Prod.snd hy
    have h3 : B p (k e) y = B p (k e) x := by
        rw [hk,omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_left,h2]
    have hx := ff_o4_global_commutator_two_modes p b c x
    have hz := ff_o4_global_commutator_two_modes p b c y
    change k x = D p (S p (B p e x) (k e)) (S p (B p (k e) x) e) at hx
    change k y = D p (S p (B p e y) (k e)) (S p (B p (k e) y) e) at hz
    rw [h1,h3] at hz
    exact hx.trans hz.symm

theorem ff_o4_global_commutator_square (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p) :
    K p (ffO4Q p b) (ffO4A p b c) (K p (ffO4Q p b) (ffO4A p b c) x) =
        S p (-(ffO4G b)) (ffO4ActiveProjection p b c x) := by
    exact (congrArg (K p (ffO4Q p b) (ffO4A p b c)) (ff_o4_global_commutator_factors p b c x)).trans
        (ff_o4_chart_commutator_square p b c _ _)

theorem ff_o4_global_energy_norm_bound (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p) :
    E p (K p (ffO4Q p b) (ffO4A p b c) x) ≤ ffO4G b * E p x := by
    calc
        _ = ffO4G b * E p (ffO4ActiveProjection p b c x) :=
            (congrArg (E p) (ff_o4_global_commutator_factors p b c x)).trans
                (ff_o4_chart_commutator_energy p b c _ _)
        _ ≤ _ := TreeR.mul_le_mul_of_nonneg_left
            (by
                rw [← ofQ_zero]
                exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (ff_foil_adjacent_defect_pos b c)))
            (ff_o4_active_projection_le p b c x)

theorem ff_o4_global_energy_norm_least (p : N) (b : TreeN) (c : Child (r248Arity b)) (m : F)
    (h : ∀ x : H p, E p (K p (ffO4Q p b) (ffO4A p b c) x) ≤ m * E p x) :
    ffO4G b ≤ m := by
    have hu := ff_o4_visible_unit_attains p b c
    have hh := h (ffO4V p b c)
    rw [hu.1,hu.2,mul_one] at hh
    exact hh

theorem ff_o4_active_projection_idem (p : N) (b : TreeN) (c : Child (r248Arity b)) (x : H p) :
    ffO4ActiveProjection p b c (ffO4ActiveProjection p b c x) = ffO4ActiveProjection p b c x := by
    let e := ffO4V p b c
    let f := J p b c e
    let y := X p b c (B p e x) (B p f x)
    change X p b c (B p e y) (B p f y) = y
    have hh := ff_foil_adjacent_read_chart p b c (B p e x) (B p f x)
    have h1 : B p e y = B p e x := congrArg Prod.fst hh
    have h2 : B p f y = B p f x := congrArg Prod.snd hh
    rw [h1,h2]

def ffO4ActionScale (b : TreeN) : F := r84C_sqrtR (ffO4G b)

theorem ff_o4_action_scale_squared (b : TreeN) (c : Child (r248Arity b)) :
    ffO4ActionScale b * ffO4ActionScale b = ffO4G b := by
    exact r84C_sqrtR_square _ (by
        rw [← ofQ_zero]
        exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (ff_foil_adjacent_defect_pos b c)))

theorem ff_o4_action_scale_sharp (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    (∀ x : H p, E p (K p (ffO4Q p b) (ffO4A p b c) x) ≤
        (ffO4ActionScale b * ffO4ActionScale b) * E p x) ∧
    ∃ x : H p, E p x = 𝟙 ∧
        E p (K p (ffO4Q p b) (ffO4A p b c) x) = ffO4ActionScale b * ffO4ActionScale b := by
    rw [ff_o4_action_scale_squared b c]
    exact ⟨ff_o4_global_energy_norm_bound p b c,⟨ffO4V p b c,ff_o4_visible_unit_attains p b c⟩⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_o4_chart_commutator_square
#print axioms LocalStar.Rootless.ff_o4_chart_commutator_energy
#print axioms LocalStar.Rootless.ff_o4_visible_unit_attains
#print axioms LocalStar.Rootless.ff_o4_global_commutator_two_modes

#print axioms LocalStar.Rootless.ff_o4_active_projection_le
#print axioms LocalStar.Rootless.ff_o4_global_commutator_factors
#print axioms LocalStar.Rootless.ff_o4_global_commutator_square
#print axioms LocalStar.Rootless.ff_o4_global_energy_norm_bound
#print axioms LocalStar.Rootless.ff_o4_global_energy_norm_least

#print axioms LocalStar.Rootless.ff_o4_active_projection_idem
#print axioms LocalStar.Rootless.ff_o4_action_scale_squared
#print axioms LocalStar.Rootless.ff_o4_action_scale_sharp
