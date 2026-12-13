import Phase3_0202.FoilMultiChannelChart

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
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "T" => omegaRealTwo

local notation "C" => ffMCChart
local notation "M" => ffMCArm
local notation "R" => ffOutletRankReflection

def ffMCNormal (p : N) (u v : H p) (c s : F) : H p :=
    A p (S p c u) (S p s v)

def ffMCTurn (p : N) (u v : H p) (c s : F) (x : H p) : H p :=
    R p T (ffMCNormal p u v c s) (R p T u x)

theorem ff_mc_turn_arm_eq (p v : N) (k : TreeN) (i j : Child (r248Arity k)) (c s : F) (x : H p) :
    ffMCTurn p (M p v k i) (M p v k j) c s x =
        ffFoilCellReflect p v k i j o o c s (ffFoilCellReflect p v k i j o o 𝟙 𝟘 x) := by
    have hn : ffFoilCellMixNormal p v k i j o o 𝟙 𝟘 = M p v k i := by
        unfold ffFoilCellMixNormal ffMCArm
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    change R p T (ffFoilCellMixNormal p v k i j o o c s) (R p T (M p v k i) x) = _
    unfold ffFoilCellReflect
    rw [hn]

private theorem ff_mc_normal_read (p : N) (u v w : H p) (h : FFMCGram p u v w)
    (c s x y z : F) : B p (ffMCNormal p u v c s) (C p u v w x y z) = c*x+s*y := by
    have hr := ff_mc_chart_reads p u v w h x y z
    unfold ffMCNormal
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,hr.1,hr.2.1]

private theorem ff_mc_normal_norm (p : N) (u v w : H p) (h : FFMCGram p u v w) (c s : F) :
    B p (ffMCNormal p u v c s) (ffMCNormal p u v c s) = c*c+s*s := by
    have hvu : B p v u = 𝟘 := by rw [omegaHaarCompletion_pair_comm,h.uv]
    unfold ffMCNormal
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,h.uu,h.vv,h.uv,hvu,
        mul_one,mul_zero,add_zero,zero_add]

private theorem ff_mc_sub_normal (p : N) (u v w : H p) (a b t c s d : F) :
    omegaHaarCompletion_difference p (C p u v w a b t) (S p d (ffMCNormal p u v c s)) =
        C p u v w (a+-(d*c)) (b+-(d*s)) t := by
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
        ff_mc_chart_pair_right,ff_mc_chart_pair_right]
    unfold ffMCNormal
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right]
    let pa := PE.var (TreeN.zero)
    let pb := PE.var (TreeN.one)
    let pt := PE.var (TreeN.succ (TreeN.one))
    let pc := PE.var (TreeN.succ (TreeN.succ (TreeN.one)))
    let ps := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))
    let pd := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))
    let pu := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))
    let pv := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one)))))))
    let pw := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.one))))))))
    have hc : polyCheck (pa*pu+(pb*pv+pt*pw)+-(pd*(pc*pu+ps*pv))) ((pa+-(pd*pc))*pu+((pb+-(pd*ps))*pv+pt*pw)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a,b,t,c,s,d,B p z u,B p z v,B p z w]) hc

theorem ff_mc_reflect_chart (p : N) (u v w : H p) (h : FFMCGram p u v w) (c s x y z : F) :
    R p T (ffMCNormal p u v c s) (C p u v w x y z) =
        C p u v w (x+-((T*(c*x+s*y))*c)) (y+-((T*(c*x+s*y))*s)) z := by
    unfold ffOutletRankReflection
    rw [ff_mc_normal_read p u v w h]
    exact ff_mc_sub_normal p u v w x y z c s (T*(c*x+s*y))

private theorem ff_mc_flip_chart (p : N) (u v w : H p) (h : FFMCGram p u v w) (x y z : F) :
    R p T u (C p u v w x y z) = C p u v w (-x) y z := by
    have hn : ffMCNormal p u v 𝟙 𝟘 = u := by
        unfold ffMCNormal
        rw [omegaHaarCompletion_scale_one,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
    calc
        _ = R p T (ffMCNormal p u v 𝟙 𝟘) (C p u v w x y z) := by rw [hn]
        _ = C p u v w (x+-((T*(𝟙*x+𝟘*y))*𝟙)) (y+-((T*(𝟙*x+𝟘*y))*𝟘)) z :=
            ff_mc_reflect_chart p u v w h 𝟙 𝟘 x y z
        _ = _ := by
            simp only [one_mul,zero_mul,add_zero,mul_one,mul_zero,neg_zero,omegaRealTwo_mul_eq_add,
                neg_add,← add_assoc,add_neg_cancel,zero_add]

theorem ff_mc_turn_chart (p : N) (u v w : H p) (h : FFMCGram p u v w) (c s x y z : F) :
    ffMCTurn p u v c s (C p u v w x y z) =
        C p u v w (-x+-((T*(c*(-x)+s*y))*c)) (y+-((T*(c*(-x)+s*y))*s)) z := by
    unfold ffMCTurn
    rw [ff_mc_flip_chart p u v w h,ff_mc_reflect_chart p u v w h]

theorem ff_mc_turn_pair (p : N) (u v w : H p) (h : FFMCGram p u v w) (c s : F)
    (hn : c*c+s*s = 𝟙) (x y : H p) :
    B p (ffMCTurn p u v c s x) (ffMCTurn p u v c s y) = B p x y := by
    have h₁ : T*B p u u = T := by rw [h.uu,mul_one]
    have h₂ : T*B p (ffMCNormal p u v c s) (ffMCNormal p u v c s) = T := by
        rw [ff_mc_normal_norm p u v w h,hn,mul_one]
    unfold ffMCTurn
    rw [ff_outlet_rank_pair p T _ _ _ h₂,ff_outlet_rank_pair p T _ _ _ h₁]

theorem ff_mc_turn_swap (p : N) (u v w : H p) (h : FFMCGram p u v w) (c s : F)
    (hn : c*c+s*s = 𝟙) (z : F) :
    ffMCTurn p u v c s (C p u v w (c+s) (c+-s) z) = C p u v w (c+-s) (c+s) z := by
    have hd : c*(-(c+s))+s*(c+-s) = -(c*c+s*s) := by
        let pc := PE.var (TreeN.zero)
        let ps := PE.var (TreeN.one)
        have hc : polyCheck (pc*(-(pc+ps))+ps*(pc+-ps)) (-(pc*pc+ps*ps)) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [c,s]) hc
    rw [hn] at hd
    have ha : -(c+s)+-((T*(-𝟙))*c) = c+-s := by
        change -(c+s)+-((((𝟙:F)+𝟙)*(-𝟙))*c) = c+-s
        let pc := PE.var (TreeN.zero)
        let ps := PE.var (TreeN.one)
        have hc : polyCheck (-(pc+ps)+-(((PE.one+PE.one)*(-PE.one))*pc)) (pc+-ps) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [c,s]) hc
    have hb : (c+-s)+-((T*(-𝟙))*s) = c+s := by
        change (c+-s)+-((((𝟙:F)+𝟙)*(-𝟙))*s) = c+s
        let pc := PE.var (TreeN.zero)
        let ps := PE.var (TreeN.one)
        have hc : polyCheck ((pc+-ps)+-(((PE.one+PE.one)*(-PE.one))*ps)) (pc+ps) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [c,s]) hc
    rw [ff_mc_turn_chart p u v w h,hd,ha,hb]

def ffMCSweep (p : N) (u v w : H p) (c s : F) (x : H p) : H p :=
    ffMCTurn p w u c s (ffMCTurn p v w c s (ffMCTurn p u v c s x))

def ffMCAxis (p : N) (u v w : H p) (c s : F) : H p :=
    C p u v w (c+s) (c+-s) (c+-s)

theorem ff_mc_sweep_pair (p : N) (u v w : H p) (h : FFMCGram p u v w) (c s : F)
    (hn : c*c+s*s = 𝟙) (x y : H p) :
    B p (ffMCSweep p u v w c s x) (ffMCSweep p u v w c s y) = B p x y := by
    have h' := ff_mc_gram_cycle p u v w h
    have h'' := ff_mc_gram_cycle p v w u h'
    unfold ffMCSweep
    rw [ff_mc_turn_pair p w u v h'' c s hn,ff_mc_turn_pair p v w u h' c s hn,
        ff_mc_turn_pair p u v w h c s hn]

theorem ff_mc_sweep_axis_fixed (p : N) (u v w : H p) (h : FFMCGram p u v w) (c s : F)
    (hn : c*c+s*s = 𝟙) :
    ffMCSweep p u v w c s (ffMCAxis p u v w c s) = ffMCAxis p u v w c s := by
    have h' := ff_mc_gram_cycle p u v w h
    have h'' := ff_mc_gram_cycle p v w u h'
    let a := c+s
    let b := c+-s
    have h₁ : ffMCTurn p u v c s (C p u v w a b b) = C p v w u a b b := by
        rw [show ffMCTurn p u v c s (C p u v w a b b) = C p u v w b a b from
            ff_mc_turn_swap p u v w h c s hn b]
        exact ff_mc_chart_cycle p u v w b a b
    have h₂ : ffMCTurn p v w c s (C p v w u a b b) = C p w u v a b b := by
        rw [show ffMCTurn p v w c s (C p v w u a b b) = C p v w u b a b from
            ff_mc_turn_swap p v w u h' c s hn b]
        exact ff_mc_chart_cycle p v w u b a b
    have h₃ : ffMCTurn p w u c s (C p w u v a b b) = C p u v w a b b := by
        rw [show ffMCTurn p w u c s (C p w u v a b b) = C p w u v b a b from
            ff_mc_turn_swap p w u v h'' c s hn b]
        exact ff_mc_chart_cycle p w u v b a b
    change ffMCTurn p w u c s (ffMCTurn p v w c s (ffMCTurn p u v c s (C p u v w a b b))) = C p u v w a b b
    rw [h₁,h₂,h₃]

theorem ff_mc_sweep_axis_invariant (p : N) (u v w : H p) (h : FFMCGram p u v w) (c s : F)
    (hn : c*c+s*s = 𝟙) (x : H p) (m : TreeN) :
    B p (ffMCAxis p u v w c s) (UnaryPath.iterate (ffMCSweep p u v w c s) m x) =
        B p (ffMCAxis p u v w c s) x := by
    induction m with
    | nil => rfl
    | cons i m ih =>
        let a := ffMCAxis p u v w c s
        let y := UnaryPath.iterate (ffMCSweep p u v w c s) m x
        change B p a (ffMCSweep p u v w c s y) = B p a x
        calc
            _ = B p (ffMCSweep p u v w c s a) (ffMCSweep p u v w c s y) := by
                rw [show ffMCSweep p u v w c s a = a from ff_mc_sweep_axis_fixed p u v w h c s hn]
            _ = B p a y := ff_mc_sweep_pair p u v w h c s hn a y
            _ = _ := ih

def ffMCNativeSweep (p v : N) (k : TreeN) (i j l : Child (r248Arity k)) : H p → H p :=
    ffMCSweep p (M p v k i) (M p v k j) (M p v k l) (ffMCHalf k).1 (ffMCHalf k).2

def ffMCNativeAxis (p v : N) (k : TreeN) (i j l : Child (r248Arity k)) : H p :=
    ffMCAxis p (M p v k i) (M p v k j) (M p v k l) (ffMCHalf k).1 (ffMCHalf k).2

theorem ff_mc_native_sweep_invariant (p v : N) (k : TreeN) (i j l : Child (r248Arity k))
    (hij : i.idx ≠ j.idx) (hjl : j.idx ≠ l.idx) (hli : l.idx ≠ i.idx) (x : H p) (m : TreeN) :
    B p (ffMCNativeAxis p v k i j l) (UnaryPath.iterate (ffMCNativeSweep p v k i j l) m x) =
        B p (ffMCNativeAxis p v k i j l) x :=
    ff_mc_sweep_axis_invariant p _ _ _ (ff_mc_arm_gram p v k i j l hij hjl hli) _ _ (ff_mc_half_unit k i) x m

theorem ff_mc_native_target_exclusion (p v : N) (k : TreeN) (i j l : Child (r248Arity k))
    (hij : i.idx ≠ j.idx) (hjl : j.idx ≠ l.idx) (hli : l.idx ≠ i.idx) (x y : H p)
    (hd : B p (ffMCNativeAxis p v k i j l) x ≠ B p (ffMCNativeAxis p v k i j l) y) (m : TreeN) :
    UnaryPath.iterate (ffMCNativeSweep p v k i j l) m x ≠ y := by
    intro he
    apply hd
    have hi := ff_mc_native_sweep_invariant p v k i j l hij hjl hli x m
    rw [he] at hi
    exact hi.symm

theorem ff_mc_native_axis_fixed (p v : N) (k : TreeN) (i j l : Child (r248Arity k))
    (hij : i.idx ≠ j.idx) (hjl : j.idx ≠ l.idx) (hli : l.idx ≠ i.idx) :
    ffMCNativeSweep p v k i j l (ffMCNativeAxis p v k i j l) = ffMCNativeAxis p v k i j l :=
    ff_mc_sweep_axis_fixed p _ _ _ (ff_mc_arm_gram p v k i j l hij hjl hli) _ _ (ff_mc_half_unit k i)

theorem ff_mc_native_sweep_pair (p v : N) (k : TreeN) (i j l : Child (r248Arity k))
    (hij : i.idx ≠ j.idx) (hjl : j.idx ≠ l.idx) (hli : l.idx ≠ i.idx) (x y : H p) :
    B p (ffMCNativeSweep p v k i j l x) (ffMCNativeSweep p v k i j l y) = B p x y :=
    ff_mc_sweep_pair p _ _ _ (ff_mc_arm_gram p v k i j l hij hjl hli) _ _ (ff_mc_half_unit k i) x y

theorem ff_mc_axis_chart_pair (p : N) (u v w : H p) (h : FFMCGram p u v w) (c s a b d : F) :
    B p (ffMCAxis p u v w c s) (C p u v w a b d) = (c+s)*a+((c+-s)*b+(c+-s)*d) :=
    ff_mc_chart_pair p u v w h (c+s) (c+-s) (c+-s) a b d

theorem ff_mc_mirror_energy (p : N) (u v w : H p) (h : FFMCGram p u v w) (a b d : F) :
    omegaHaarCompletion_energy p (C p u v w a b d) =
        omegaHaarCompletion_energy p (C p u v w (-a) b d) := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self,
        ff_mc_chart_pair p u v w h,ff_mc_chart_pair p u v w h,neg_mul_neg]

theorem ff_mc_mirror_axis_difference (p : N) (u v w : H p) (h : FFMCGram p u v w) (c s a b d : F) :
    B p (ffMCAxis p u v w c s) (C p u v w a b d) +
        -B p (ffMCAxis p u v w c s) (C p u v w (-a) b d) = T*((c+s)*a) := by
    rw [ff_mc_axis_chart_pair p u v w h,ff_mc_axis_chart_pair p u v w h]
    change (c+s)*a+((c+-s)*b+(c+-s)*d)+-((c+s)*(-a)+((c+-s)*b+(c+-s)*d)) = (𝟙+𝟙)*((c+s)*a)
    let x := PE.var o
    let y := PE.var TreeN.one
    let z := PE.var (TreeN.succ TreeN.one)
    have hc : polyCheck (x*y+z+-(x*(-y)+z)) ((PE.one+PE.one)*(x*y)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [c+s,a,(c+-s)*b+(c+-s)*d]) hc

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_mc_turn_arm_eq
#print axioms LocalStar.Rootless.ff_mc_reflect_chart
#print axioms LocalStar.Rootless.ff_mc_turn_chart
#print axioms LocalStar.Rootless.ff_mc_turn_pair
#print axioms LocalStar.Rootless.ff_mc_turn_swap
#print axioms LocalStar.Rootless.ff_mc_sweep_pair
#print axioms LocalStar.Rootless.ff_mc_sweep_axis_fixed
#print axioms LocalStar.Rootless.ff_mc_sweep_axis_invariant
#print axioms LocalStar.Rootless.ff_mc_native_sweep_invariant
#print axioms LocalStar.Rootless.ff_mc_native_target_exclusion
#print axioms LocalStar.Rootless.ff_mc_native_axis_fixed
#print axioms LocalStar.Rootless.ff_mc_native_sweep_pair
#print axioms LocalStar.Rootless.ff_mc_axis_chart_pair
#print axioms LocalStar.Rootless.ff_mc_mirror_energy
#print axioms LocalStar.Rootless.ff_mc_mirror_axis_difference
