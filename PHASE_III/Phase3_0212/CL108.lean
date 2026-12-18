import Phase3_0212.CL107Actual
import Phase3_0203.FoilSiblingChartEnergy
import Phase3_0203.FoilThermalTurn
-- CL-108 (claim 6e701c550a784e10a7b823d161043caa): accepted candidate file candidates/CL-108/6e701c550a784e10a7b823d161043caa/CL108.lean, body verbatim; integrated as native module Phase3_0212.CL108; import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps LocalStar.PolyId
namespace LocalStar.Rootless

local notation "F" => TreeR QStar
local notation "Z" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "V" => ffMCSibV
local notation "C" => ffMCChart
local notation "two" => ((𝟙 : F) + 𝟙)
local notation "four" => (two+two)
local notation "p0" => PE.var TreeN.zero
local notation "p1" => PE.var TreeN.one
local notation "p2" => PE.var TreeN.two
local notation "p3" => PE.var (TreeN.succ TreeN.two)

theorem c108_actual_gram_diag (p : N) (k : TreeN) (i : Child (r248Arity k)) :
    B p (V p k i) (V p k i) = 𝟙 := by
    change B p (r249Block p k [] (r249Amplitude k i)) (r249Eval p k [] i) = 𝟙
    rw [r249_eval_pair p k [] i _ (r249_amp_balanced k i),
        r249_amp_selected,ofQ_one]

theorem c108_actual_gram_off (p : N) (k : TreeN) (i j : Child (r248Arity k))
    (h : i ≠ j) : B p (V p k i) (V p k j) = ofQ (-inv (r249M k)) := by
    change B p (r249Block p k [] (r249Amplitude k i)) (r249Eval p k [] j) = _
    rw [r249_eval_pair p k [] j _ (r249_amp_balanced k i),
        r249_amp_other k i j (Ne.symm h)]

theorem c108_actual_not_orthogonal (p : N) (k : TreeN) (i j : Child (r248Arity k))
    (h : i ≠ j) : B p (V p k i) (V p k j) ≠ 𝟘 := by
    rw [c108_actual_gram_off p k i j h]
    intro hz
    have hh := TreeR.ofQ_injective (hz.trans (ofQ_zero (K := QStar)).symm)
    have h' := congrArg Neg.neg hh
    rw [neg_neg,neg_zero] at h'
    exact inv_ne_zero (TField.natCast_succ_ne_zero (K := QStar) k) h'

theorem c108_base_position_only (p : N) (k : TreeN) (i : Child (r248Arity k))
    (v u : H p) (b : F) (z : Z) :
    B p (c107Chart p v (omegaHaarCompletion_residual p (r249Base p k) u) b z) (V p k i)
      = (b*z.1)*B p v (V p k i) := by
    have hd := omegaHaarCompletion_reminimize_residual_pair_zero p (r249Base p k) u (V p k i)
    rw [r249_eval_fixed p k [] i,omegaHaarCompletion_pair_comm p (V p k i)] at hd
    unfold c107Chart
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
      omegaHaarCompletion_pair_scale_left,hd,mul_zero,add_zero]

theorem c108_actual_position_iter (p : N) (k : TreeN) (L : List (Child (r248Arity k)))
    (hn : NodupL L) (f : Child (r248Arity k) → QStar) (mode : Bool)
    (hc : mode = true → sumL L f = 𝟘) (b : F) (z : Z) (n : TreeN)
    (hb : b*b = c107SiblingLambda k L mode + -(c107SiblingLambda k L mode*c107SiblingLambda k L mode))
    (i : Child (r248Arity k)) (hi : InL i L) :
    let l := c107SiblingLambda k L mode
    let q := r249Base p k
    let a := (if mode then f else fun _ => 𝟙)
    let v := ffMCSiblingChart p k L a
    let x := omegaHaarCompletion_residual p q (ffMCSiblingSum p k L v)
    let cs := L.map (ffMCSibCut p k)
    let u := c107WordCoord (ewWordParity cs) l b
    B p (c107Iter (p3psWord p (cs ++ [q])) n (c107Chart p v x b z)) (V p k i) =
      (b*(r173RotationMul (r240Powers u n) z).1)*ofQ (inv (r249M k)*(r249P k*a i + -sumL L a)) := by
    dsimp only
    have hh := (c107_actual_word p k L hn f mode hc b z n hb).2
    rw [hh,c108_base_position_only,ff_mc_sibling_chart_gram_read p k L hn _ i hi]

def c108Scale (a : F) (z : Z) : Z := (a*z.1,a*z.2)

def c108Read (a b : F) (u v : Z) (mode : Bool) : Z :=
    if mode then c106Diff (c108Scale a u) (c108Scale b v)
    else c106Add (c108Scale a u) (c108Scale b v)

theorem c108_quadrature_difference (u v : Z) :
    D (c106Add u v) + -D (c106Diff u v) = four*(c106Cross u v).1 := by
    let o := PE.one
    let t := o+o
    have hc : polyCheck
      ((p0+p2)*(p0+p2)+(p1+p3)*(p1+p3)+ -((p0+ -p2)*(p0+ -p2)+(p1+ -p3)*(p1+ -p3)))
      ((t+t)*(p0*p2 + -(p1*(-p3)))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [u.1,u.2,v.1,v.2]) hc

theorem c108_cross_scale (a b : F) (u v : Z) :
    (c106Cross (c108Scale a u) (c108Scale b v)).1 = (a*b)*(c106Cross u v).1 := by
    let x := PE.var (TreeN.succ (TreeN.succ TreeN.two))
    let y := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))
    have hc : polyCheck (((p0*p2)*(p1*x)) + -((p0*p3)*(-(p1*y))))
      ((p0*p1)*(p2*x + -(p3*(-y)))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,u.1,u.2,v.1,v.2]) hc

theorem c108_read_contrast (a b : F) (u v : Z) :
    D (c108Read a b u v false) + -D (c108Read a b u v true) =
      four*((a*b)*(c106Cross u v).1) := by
    change D (c106Add (c108Scale a u) (c108Scale b v)) + -D (c106Diff (c108Scale a u) (c108Scale b v)) = _
    rw [c108_quadrature_difference,c108_cross_scale]

theorem c108_quadrature_cancel (u v : Z) :
    c106Diff u v = ((𝟘,𝟘) : Z) ↔ u = v := by
    constructor
    · intro h
      apply Prod.ext
      · have h' := congrArg Prod.fst h
        change u.1 + -v.1 = 𝟘 at h'
        have hh := congrArg (fun x : F => x+v.1) h'
        rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at hh
      · have h' := congrArg Prod.snd h
        change u.2 + -v.2 = 𝟘 at h'
        have hh := congrArg (fun x : F => x+v.2) h'
        rwa [add_assoc,neg_add_cancel,add_zero,zero_add] at hh
    · intro h
      subst v
      exact Prod.ext (add_neg_cancel _) (add_neg_cancel _)

theorem c108_mirror_square (a b x y : F) :
    (a*x+b*y)*(a*x+b*y) + -((a*x+ -(b*y))*(a*x+ -(b*y))) = four*(a*b*x*y) := by
    let t := PE.one+PE.one
    have hc : polyCheck
      ((p0*p2+p1*p3)*(p0*p2+p1*p3)+ -((p0*p2+ -(p1*p3))*(p0*p2+ -(p1*p3))))
      ((t+t)*(p0*p1*p2*p3)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,x,y]) hc

def c108First (p : N) (u v w s : H p) : F := B p (C p u v w 𝟙 𝟘 𝟘) s

theorem c108_actual_first (p : N) (u v w : H p) (h : FFMCGram p u v w) (a b c : F) :
    c108First p u v w (C p u v w a b c) = a := by
    unfold c108First
    rw [ff_mc_chart_pair p u v w h,one_mul,zero_mul,zero_mul,add_zero,add_zero]

theorem c108_actual_mirror (p : N) (u v w : H p) (h : FFMCGram p u v w)
    (c s x y z : F) (hn : c*c+s*s = 𝟙) :
    let l := c108First p u v w (ffMCTurn p u v c s (C p u v w x (-y) z))
    let r := c108First p u v w (ffMCTurn p u v c s (C p u v w x y z))
    l*l + -(r*r) = four*(ffTurnCos c s*ffTurnSin c s*x*y) := by
    dsimp only
    rw [ff_turn_chart_rotation p u v w h c s x (-y) z hn,
        ff_turn_chart_rotation p u v w h c s x y z hn,
        c108_actual_first p u v w h,c108_actual_first p u v w h,mul_neg,neg_neg]
    exact c108_mirror_square _ _ _ _

def c108Mix (a b : F) (l r : F) : F × F := (a*l+b*r,b*l+a*r)

theorem c108_mix_gap (a b l r : F) :
    (c108Mix a b l r).1 + -(c108Mix a b l r).2 = (a+ -b)*(l+ -r) := by
    have hc : polyCheck (p0*p2+p1*p3+ -(p1*p2+p0*p3)) ((p0+ -p1)*(p2+ -p3)) = true := by
      decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,l,r]) hc

theorem c108_mix_sum (a b l r : F) (h : a+b = 𝟙) :
    (c108Mix a b l r).1 + (c108Mix a b l r).2 = l+r := by
    have hc : polyCheck (p0*p2+p1*p3+(p1*p2+p0*p3)) ((p0+p1)*(p2+p3)) = true := by
      decide +kernel
    have hh := polyCheck_sound (ρ := lookup [a,b,l,r]) hc
    change (c108Mix a b l r).1 + (c108Mix a b l r).2 = (a+b)*(l+r) at hh
    rwa [h,one_mul] at hh

theorem c108_mirror_generates_mix (a b x y : F) :
    (a*x+ -(b*y))*(a*x+ -(b*y))+(a*x+b*y)*(a*x+b*y) =
      (c108Mix (a*a) (b*b) (x*x) (y*y)).1+(c108Mix (a*a) (b*b) (x*x) (y*y)).1 ∧
    (b*x+ -(a*y))*(b*x+ -(a*y))+(b*x+a*y)*(b*x+a*y) =
      (c108Mix (a*a) (b*b) (x*x) (y*y)).2+(c108Mix (a*a) (b*b) (x*x) (y*y)).2 := by
    constructor
    · change _ = (a*a*(x*x)+b*b*(y*y))+(a*a*(x*x)+b*b*(y*y))
      simp only [← mul_assoc]
      exact ff_turn_symmetric_energy_sum a b x y
    · change _ = (b*b*(x*x)+a*a*(y*y))+(b*b*(x*x)+a*a*(y*y))
      simp only [← mul_assoc]
      exact ff_turn_symmetric_energy_sum b a x y

end LocalStar.Rootless

#print axioms LocalStar.Rootless.c108_actual_gram_diag
#print axioms LocalStar.Rootless.c108_actual_gram_off
#print axioms LocalStar.Rootless.c108_actual_not_orthogonal
#print axioms LocalStar.Rootless.c108_base_position_only
#print axioms LocalStar.Rootless.c108_read_contrast
#print axioms LocalStar.Rootless.c108_quadrature_cancel
#print axioms LocalStar.Rootless.c108_actual_mirror
#print axioms LocalStar.Rootless.c108_mix_gap
#print axioms LocalStar.Rootless.c108_mix_sum
#print axioms LocalStar.Rootless.c108_actual_position_iter
#print axioms LocalStar.Rootless.c108_mirror_generates_mix
