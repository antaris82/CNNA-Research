import Phase3_0212.CL107Actual
import Phase3_0203.FoilSiblingChartEnergy

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "J" => fun k => Child (r248Arity k)
local notation "W" => p3psWord

private theorem fixed_chart_base (p : N) (k : TreeN) (L : List (J k)) (f : J k → QStar) :
    P p (r249Base p k) (ffMCSiblingChart p k L f) = ffMCSiblingChart p k L f := by
    induction L with
    | nil => exact omegaHaarCompletion_reminimize_zero p _
    | cons i L ih =>
        change P p (r249Base p k)
            (A p (S p (ofQ (f i)) (ffMCSibV p k i)) (ffMCSiblingChart p k L f)) =
          A p (S p (ofQ (f i)) (ffMCSibV p k i)) (ffMCSiblingChart p k L f)
        rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            r249_eval_fixed p k [] i,ih]

def ffFixedPhaseRead (p : N) (v x : H p) (b : F) (y : H p) : C :=
    (b*B p v y,B p x y)

def ffFixedPhaseCuts (p : N) (k : TreeN) (L : List (J k)) (v : H p)
    (l b : F) (y : H p) : C :=
    let a := B p v (P p (r249Base p k) y)
    (b*a,SComplex.sumRL L (fun i => B p v (P p (ffMCSibCut p k i) y)) + -(l*a))

private theorem fixed_sib_pair (p : N) (k : TreeN) (L : List (J k)) (v y : H p) :
    B p (ffMCSiblingSum p k L v) y =
      SComplex.sumRL L (fun i => B p v (P p (ffMCSibCut p k i) y)) := by
    rw [omegaHaarCompletion_pair_comm p _ y]
    unfold ffMCSiblingSum
    rw [p3b_finite_linear_sum_pair]
    apply SComplex.sumRL_congr
    intro i _
    rw [one_mul,omegaHaarCompletion_pair_comm p y,
        omegaHaarCompletion_reminimize_selfAdjoint]

theorem ff_fixed_phase_actual_cut_factor (p : N) (k : TreeN) (L : List (J k))
    (hL : NodupL L) (f : J k → QStar) (hf : sumL L f = 𝟘) (b : F) (y : H p) :
    let v := ffMCSiblingChart p k L f
    let l := c107SiblingLambda k L true
    let x := omegaHaarCompletion_residual p (r249Base p k) (ffMCSiblingSum p k L v)
    ffFixedPhaseRead p v x b y = ffFixedPhaseCuts p k L v l b y := by
    dsimp only
    let v := ffMCSiblingChart p k L f
    let l := c107SiblingLambda k L true
    let x := omegaHaarCompletion_residual p (r249Base p k) (ffMCSiblingSum p k L v)
    have hv := fixed_chart_base p k L f
    have ha : B p v (P p (r249Base p k) y) = B p v y := by
        rw [← omegaHaarCompletion_reminimize_selfAdjoint,hv]
    have he : P p (r249Base p k) (ffMCSiblingSum p k L v) = S p l v :=
        ff_mc_sibling_contrast_eigen p k L hL f hf
    have hd := omegaHaarCompletion_residual_decompose p (r249Base p k)
        (ffMCSiblingSum p k L v)
    rw [he] at hd
    have hs := congrArg (fun w => B p w y) hd
    change B p (A p (S p l v) x) y = B p (ffMCSiblingSum p k L v) y at hs
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        fixed_sib_pair] at hs
    have h := congrArg (fun u : F => - (l*B p v y)+u) hs
    rw [← add_assoc,neg_add_cancel,zero_add,add_comm (-(l*B p v y))] at h
    change (b*B p v y,B p x y) = (b*B p v (P p (r249Base p k) y),_)
    rw [ha]
    exact congrArg (fun u => (b*B p v y,u)) h

private theorem fixed_word_pair (p : N) (L : List OmegaHaarAnchorIndex) (x y : H p) :
    B p (W p L x) (W p L y) = B p x y := by
    induction L generalizing x y with
    | nil => rfl
    | cons a L ih =>
        change B p (W p L (R p a x)) (W p L (R p a y)) = B p x y
        rw [ih,omegaHaarCompletion_reflection_pair]

private theorem fixed_chart_test (p : N) (v x y : H p) (b : F) (z : C) :
    B p (c107Chart p v x b z) y = z.1*(ffFixedPhaseRead p v x b y).1 +
        z.2*(ffFixedPhaseRead p v x b y).2 := by
    unfold c107Chart ffFixedPhaseRead
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,mul_comm b z.1,mul_assoc]

private theorem fixed_chart_preimage
    (p : N) (L : List OmegaHaarAnchorIndex) (v x : H p) (b : F) (q : C)
    (hq : r173RotationUnit q)
    (hU : ∀ z, W p L (c107Chart p v x b z) = c107Chart p v x b (M q z))
    (a : C) (y : H p) :
    B p (c107Chart p v x b a) (W p L y) = B p (c107Chart p v x b (M (I q) a)) y := by
    have h := fixed_word_pair p L (c107Chart p v x b (M (I q) a)) y
    rw [hU,← r173Rotation_mul_assoc,r173Rotation_mul_inv q hq,
        r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one] at h
    exact h

theorem ff_fixed_phase_read_intertwines
    (p : N) (L : List OmegaHaarAnchorIndex) (v x : H p) (b : F) (q : C)
    (hq : r173RotationUnit q)
    (hU : ∀ z, W p L (c107Chart p v x b z) = c107Chart p v x b (M q z))
    (y : H p) :
    ffFixedPhaseRead p v x b (W p L y) = M q (ffFixedPhaseRead p v x b y) := by
    have h₀ := fixed_chart_preimage p L v x b q hq hU ((𝟙,𝟘) : C) y
    have h₁ := fixed_chart_preimage p L v x b q hq hU ((𝟘,𝟙) : C) y
    rw [fixed_chart_test,fixed_chart_test] at h₀ h₁
    apply Prod.ext
    · change 𝟙*(ffFixedPhaseRead p v x b (W p L y)).1+
          𝟘*(ffFixedPhaseRead p v x b (W p L y)).2 =
        (q.1*𝟙 + -((-q.2)*𝟘))*(ffFixedPhaseRead p v x b y).1+
        ((-q.2)*𝟙+q.1*𝟘)*(ffFixedPhaseRead p v x b y).2 at h₀
      simp only [mul_one,mul_zero,one_mul,zero_mul,neg_zero,add_zero,neg_mul] at h₀
      exact h₀
    · change 𝟘*(ffFixedPhaseRead p v x b (W p L y)).1+
          𝟙*(ffFixedPhaseRead p v x b (W p L y)).2 =
        (q.1*𝟘 + -((-q.2)*𝟙))*(ffFixedPhaseRead p v x b y).1+
        ((-q.2)*𝟘+q.1*𝟙)*(ffFixedPhaseRead p v x b y).2 at h₁
      simp only [mul_one,mul_zero,one_mul,zero_mul,neg_neg,zero_add] at h₁
      exact h₁

theorem ff_fixed_phase_actual_no_forcing (p : N) (k : TreeN) (L : List (J k))
    (hL : NodupL L) (f : J k → QStar) (hf : sumL L f = 𝟘) (b : F)
    (hb : b*b = c107SiblingLambda k L true + -(c107SiblingLambda k L true*c107SiblingLambda k L true))
    (y : H p) :
    let v := ffMCSiblingChart p k L f
    let l := c107SiblingLambda k L true
    let cs := L.map (ffMCSibCut p k)
    let q := c107WordCoord (ewWordParity cs) l b
    r173RotationUnit q ∧
        ffFixedPhaseCuts p k L v l b (W p (cs ++ [r249Base p k]) y) =
            M q (ffFixedPhaseCuts p k L v l b y) := by
    dsimp only
    let v := ffMCSiblingChart p k L f
    let l := c107SiblingLambda k L true
    let x := omegaHaarCompletion_residual p (r249Base p k) (ffMCSiblingSum p k L v)
    let cs := L.map (ffMCSibCut p k)
    let q := c107WordCoord (ewWordParity cs) l b
    have ha := ff_ew_sibling_actual_list p k L hL f true (fun _ => hf)
    have hq : r173RotationUnit q := c107_coord_unit _ _ _ (c107_parity_unit cs) hb
    have hu (z : C) : W p (cs ++ [r249Base p k]) (c107Chart p v x b z) =
        c107Chart p v x b (M q z) :=
        c107_word_action p _ v x _ l b z hb ha.2.2.1 ha.2.2.2
    refine ⟨hq,?_⟩
    rw [← ff_fixed_phase_actual_cut_factor p k L hL f hf b,
        ← ff_fixed_phase_actual_cut_factor p k L hL f hf b]
    exact ff_fixed_phase_read_intertwines p _ v x b q hq hu y

theorem ff_fixed_phase_actual_orbit (p : N) (k : TreeN) (L : List (J k))
    (hL : NodupL L) (f : J k → QStar) (hf : sumL L f = 𝟘) (b : F)
    (hb : b*b = c107SiblingLambda k L true + -(c107SiblingLambda k L true*c107SiblingLambda k L true))
    (n : TreeN) (y : H p) :
    let v := ffMCSiblingChart p k L f
    let l := c107SiblingLambda k L true
    let cs := L.map (ffMCSibCut p k)
    let q := c107WordCoord (ewWordParity cs) l b
    let rd := ffFixedPhaseCuts p k L v l b
    rd (c107Iter (W p (cs ++ [r249Base p k])) n y) = M (r240Powers q n) (rd y) := by
    dsimp only
    let v := ffMCSiblingChart p k L f
    let l := c107SiblingLambda k L true
    let cs := L.map (ffMCSibCut p k)
    let q := c107WordCoord (ewWordParity cs) l b
    let rd := ffFixedPhaseCuts p k L v l b
    let u := W p (cs ++ [r249Base p k])
    change rd (c107Iter u n y) = M (r240Powers q n) (rd y)
    induction n with
    | nil =>
        change rd y = M r173RotationOne (rd y)
        rw [r173Rotation_mul_comm r173RotationOne,r173Rotation_mul_one]
    | cons h n ih =>
        cases h
        change rd (u (c107Iter u n y)) = M (M q (r240Powers q n)) (rd y)
        calc
            rd (u (c107Iter u n y)) = M q (rd (c107Iter u n y)) :=
                (ff_fixed_phase_actual_no_forcing p k L hL f hf b hb (c107Iter u n y)).2
            _ = M q (M (r240Powers q n) (rd y)) := congrArg (M q) ih
            _ = _ := (r173Rotation_mul_assoc q _ _).symm

theorem ff_fixed_phase_read_chart (p : N) (v x : H p) (b : F) (z : C)
    (hvx : B p v x = 𝟘) (hx : B p x x = (b*b)*B p v v) :
    ffFixedPhaseRead p v x b (c107Chart p v x b z) =
        (((b*b)*B p v v)*z.1,((b*b)*B p v v)*z.2) := by
    have hxv := (omegaHaarCompletion_pair_comm p x v).trans hvx
    unfold ffFixedPhaseRead c107Chart
    apply Prod.ext
    · change b*B p v (A p (S p (b*z.1) v) (S p z.2 x)) = ((b*b)*B p v v)*z.1
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,hvx,mul_zero,add_zero,
          ← mul_assoc,← mul_assoc,mul_assoc (b*b),mul_comm z.1 (B p v v),← mul_assoc]
    · change B p x (A p (S p (b*z.1) v) (S p z.2 x)) = ((b*b)*B p v v)*z.2
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
          omegaHaarCompletion_pair_scale_right,hxv,hx,mul_zero,zero_add,mul_comm z.2]

theorem ff_fixed_phase_actual_chart_injective (p : N) (k : TreeN) (L : List (J k))
    (hL : NodupL L) (f : J k → QStar) (hf : sumL L f = 𝟘) (b : F)
    (hb : b*b = c107SiblingLambda k L true + -(c107SiblingLambda k L true*c107SiblingLambda k L true))
    (hv : (b*b)*B p (ffMCSiblingChart p k L f) (ffMCSiblingChart p k L f) ≠ 𝟘) :
    let v := ffMCSiblingChart p k L f
    let l := c107SiblingLambda k L true
    let x := omegaHaarCompletion_residual p (r249Base p k) (ffMCSiblingSum p k L v)
    ∀ z z', ffFixedPhaseCuts p k L v l b (c107Chart p v x b z) =
        ffFixedPhaseCuts p k L v l b (c107Chart p v x b z') → z = z' := by
    dsimp only
    intro z z' hh
    rw [← ff_fixed_phase_actual_cut_factor p k L hL f hf b,
        ← ff_fixed_phase_actual_cut_factor p k L hL f hf b] at hh
    have ha := ff_ew_sibling_actual_list p k L hL f true (fun _ => hf)
    let v := ffMCSiblingChart p k L f
    let x := omegaHaarCompletion_residual p (r249Base p k) (ffMCSiblingSum p k L v)
    have ho : B p v x = 𝟘 := ha.1
    have he : B p x x = (b*b)*B p v v := hb.symm ▸ ha.2.1
    rw [ff_fixed_phase_read_chart p v x b z ho he,
        ff_fixed_phase_read_chart p v x b z' ho he] at hh
    exact Prod.ext (TreeR.mul_left_cancel_of_ne hv (congrArg Prod.fst hh))
        (TreeR.mul_left_cancel_of_ne hv (congrArg Prod.snd hh))

theorem ff_fixed_phase_actual_persistent_read_norm (p : N) (k : TreeN) (L : List (J k))
    (hL : NodupL L) (f : J k → QStar) (hf : sumL L f = 𝟘) (b : F)
    (hb : b*b = c107SiblingLambda k L true + -(c107SiblingLambda k L true*c107SiblingLambda k L true))
    (y : H p) :
    let v := ffMCSiblingChart p k L f
    let l := c107SiblingLambda k L true
    let cs := L.map (ffMCSibCut p k)
    let rd := ffFixedPhaseCuts p k L v l b
    r173RotationNorm (rd (W p (cs ++ [r249Base p k]) y)) = r173RotationNorm (rd y) := by
    dsimp only
    have ha := ff_fixed_phase_actual_no_forcing p k L hL f hf b hb y
    rw [ha.2,r173Rotation_norm_mul,ha.1,one_mul]

theorem ff_fixed_phase_larger_read_sufficient (p : N) (k : TreeN) (L : List (J k))
    (v : H p) (l b : F) (Q : H p → H p) (y : H p)
    (h0 : P p (r249Base p k) (Q y) = P p (r249Base p k) y)
    (hc : ∀ i, InL i L → P p (ffMCSibCut p k i) (Q y) = P p (ffMCSibCut p k i) y) :
    ffFixedPhaseCuts p k L v l b (Q y) = ffFixedPhaseCuts p k L v l b y := by
    unfold ffFixedPhaseCuts
    rw [h0]
    have h : SComplex.sumRL L (fun i => B p v (P p (ffMCSibCut p k i) (Q y))) =
        SComplex.sumRL L (fun i => B p v (P p (ffMCSibCut p k i) y)) := by
        apply SComplex.sumRL_congr
        intro i hi
        rw [hc i hi]
    rw [h]

theorem ff_fixed_phase_actual_base_only_failure (p : N) (k : TreeN) (L : List (J k))
    (hL : NodupL L) (f : J k → QStar) (hf : sumL L f = 𝟘) (b : F)
    (hb : b*b = c107SiblingLambda k L true + -(c107SiblingLambda k L true*c107SiblingLambda k L true))
    (hg : (b*b)*B p (ffMCSiblingChart p k L f) (ffMCSiblingChart p k L f) ≠ 𝟘) :
    let v := ffMCSiblingChart p k L f
    let a := r249Base p k
    let x := omegaHaarCompletion_residual p a (ffMCSiblingSum p k L v)
    let cs := L.map (ffMCSibCut p k)
    P p a x = omegaHaarCompletion_zero p ∧
        P p a (W p (cs ++ [a]) x) ≠ omegaHaarCompletion_zero p := by
    dsimp only
    let v := ffMCSiblingChart p k L f
    let a := r249Base p k
    let x := omegaHaarCompletion_residual p a (ffMCSiblingSum p k L v)
    let l := c107SiblingLambda k L true
    let cs := L.map (ffMCSibCut p k)
    let e := ewWordParity cs
    let q := c107WordCoord e l b
    let u := W p (cs ++ [a])
    have ha := ff_ew_sibling_actual_list p k L hL f true (fun _ => hf)
    have hv := fixed_chart_base p k L f
    have hu (z : C) : u (c107Chart p v x b z) = c107Chart p v x b (M q z) :=
        c107_word_action p _ v x _ l b z hb ha.2.2.1 ha.2.2.2
    have hq : r173RotationUnit q := c107_coord_unit _ _ _ (c107_parity_unit cs) hb
    have ho : B p v x = 𝟘 := ha.1
    have he : B p x x = (b*b)*B p v v := hb.symm ▸ ha.2.1
    have hnon : q.2 ≠ 𝟘 := by
        intro hh
        have hE : e ≠ 𝟘 := by
            intro hz
            have hi := c107_parity_unit cs
            change e*e = 𝟙 at hi
            rw [hz,zero_mul] at hi
            have hp : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
            rw [← hi] at hp
            exact TreeR.lt_irrefl _ hp
        have hT : omegaRealTwo ≠ 𝟘 := by
            intro hz
            have hi := r165Two_half
            rw [hz,zero_mul] at hi
            have hp : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
            rw [← hi] at hp
            exact TreeR.lt_irrefl _ hp
        change e*(omegaRealTwo*b) = 𝟘 at hh
        have hz := TreeR.eq_zero_of_mul_eq_zero_of_ne hT (TreeR.eq_zero_of_mul_eq_zero_of_ne hE hh)
        apply hg
        rw [hz,zero_mul,zero_mul]
    refine ⟨?_,?_⟩
    · change P p a x = omegaHaarCompletion_zero p
      apply omegaHaarCompletion_pair_ext p
      intro y
      rw [← omegaHaarCompletion_reminimize_selfAdjoint,omegaHaarCompletion_pair_zero_right]
      exact omegaHaarCompletion_reminimize_residual_pair_zero p a _ y
    · change P p a (u x) ≠ omegaHaarCompletion_zero p
      change P p a v = v at hv
      intro hh
      have hh' : B p v (u x) = 𝟘 := by
        rw [← hv,omegaHaarCompletion_reminimize_selfAdjoint,hh,
            omegaHaarCompletion_pair_zero_right]
      have h := ff_fixed_phase_read_intertwines p _ v x b q hq hu x
      have hc := congrArg Prod.fst h
      change b*B p v (u x) = q.1*(b*B p v x)+ -(q.2*B p x x) at hc
      rw [hh',ho,he,mul_zero,mul_zero,zero_add] at hc
      have hhx := congrArg (fun z : F => -z) hc
      rw [neg_zero,neg_neg] at hhx
      exact hg (TreeR.eq_zero_of_mul_eq_zero_of_ne hnon hhx.symm)

end LocalStar.Rootless
