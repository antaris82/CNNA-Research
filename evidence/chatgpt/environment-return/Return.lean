import Twin
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Return
open CNNA.Lab CNNA.Cascade CNNA.Contact CNNA.TransferCheck
open CNNA.AutoPhase (site)
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "i" => TreeN.one
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "R" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "D" => omegaHaarCompletion_difference
local notation "F" => ffDRPFuelVisible
local notation "M" => ffRecordMixedStep
local notation "T" => ffRecordTransverse
local notation "O" => ffLateralOut
local notation "k4" => s (s (s (s o)))
local notation "k6" => s (s k4)
inductive Port where
    | a | b | ext
    deriving DecidableEq
open Port
def g : Port → FFLateralSite
    | a => {site with address := [o]}
    | b => {site with address := [i]}
    | ext => {site with height := s i, side := by decide}
def cut (j : Port) := r249Base (g j).node k4
theorem ar (j : Port) : (g j).arity = o := by cases j <;> rfl
theorem ready (j : Port) : TreeN.PathLE (g j).arity i := by rw [ar]; decide

theorem separate (j l : Port) (h : j ≠ l) : R251EdgeDisjoint (cut j) (cut l) := by
    cases j <;> cases l
    all_goals first | exact False.elim (h rfl) | skip
    · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node o i (by decide))
    · apply cnna111_disjoint_descendant_anchors _ _ (.spine TreeZ.zeroZ) i (s i) (by decide)
      · exact ⟨[o],rfl⟩
      · exact ⟨[],rfl⟩
    · exact r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o site.node i o (by decide))
    · apply cnna111_disjoint_descendant_anchors _ _ (.spine TreeZ.zeroZ) i (s i) (by decide)
      · exact ⟨[i],rfl⟩
      · exact ⟨[],rfl⟩
    · apply cnna111_disjoint_descendant_anchors _ _ (.spine TreeZ.zeroZ) (s i) i (by decide)
      · exact ⟨[],rfl⟩
      · exact ⟨[o],rfl⟩
    · apply cnna111_disjoint_descendant_anchors _ _ (.spine TreeZ.zeroZ) (s i) i (by decide)
      · exact ⟨[],rfl⟩
      · exact ⟨[i],rfl⟩

theorem outside : R251EdgeDisjoint lab (cut ext) :=
    r188SeparatedCones_disjoint _ _ (omega_distinct_child_cones o (.spine TreeZ.zeroZ) i (s i) (by decide))

theorem belowLab (j : Port) (h : j ≠ ext) : OmegaHaarAnchorLE (cut j) lab := by
    cases j
    · exact ⟨by decide,(omegaSelectedWordReach_step_iff o site.node (s (s k6)) _ .origin o).mpr (by decide)⟩
    · exact ⟨by decide,(omegaSelectedWordReach_step_iff o site.node (s (s k6)) _ .origin i).mpr (by decide)⟩
    · exact False.elim (h rfl)

theorem sub (j : Port) :
    OmegaHaarAnchorLE (F (g j)) (cut j) ∧
    OmegaHaarAnchorLE (AutoPhase.inlet (g j)) (cut j) ∧
    OmegaHaarAnchorLE (ffRecordForeign (g j) i) (cut j) := by
    cases j <;> refine ⟨⟨by decide,(omegaSelectedWordReach_step_iff o _ k6 _ .origin o).mpr (by decide)⟩,
        ⟨by decide,(omegaSelectedWordReach_step_iff o _ k6 _ .origin i).mpr (by decide)⟩,?_⟩
    all_goals
        refine ⟨by decide,?_⟩
        exact (omegaSelectedWordReach_step_iff o _ k6 _ ((omegaSelectedWordReach_step_iff o _ k6 _ .origin o).mpr (by decide)) o).mpr (by decide)

variable (p : N)
def v (j : Port) := T p (g j) i
def out (j : Port) (n : TreeN) := O p (g j) n
theorem liftCut {q d : OmegaHaarAnchorIndex} (h : OmegaHaarAnchorLE q d) {x : H p}
    (e : P p q x = x) : P p d x = x := by
    have r := omegaHaarCompletion_reminimize_nested_up p _ _ h x
    rw [e] at r
    exact r
theorem arm (j : Port) (n : TreeN) : P p (F (g j)) (out p j n) = out p j n :=
    ff_buffer_read_same p _ _ _ _
theorem housed (j : Port) (n : TreeN) : P p (cut j) (out p j n) = out p j n :=
    liftCut p (sub j).1 (arm p j n)
theorem home (j : Port) : P p (cut j) (v p j) = v p j := by
    change P p (cut j) (D p (P p (ffRecordForeign (g j) i) (out p j o))
        (S p (ffRecordAngle (g j) i) (out p j o))) = _
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_nested_up p _ _ (sub j).2.2,
        omegaHaarCompletion_reminimize_scale,housed]
    rfl
theorem apart {j l : Port} (h : j ≠ l) {x y : H p}
    (f : P p (cut j) x = x) (q : P p (cut l) y = y) : B p x y = 𝟘 := by
    rw [← f,← q]
    exact omegaHaarCompletion_reminimize_disjoint_pair_zero p _ _ _ _ (separate j l h)
theorem vo (j l : Port) (n : TreeN) : B p (v p j) (out p l n) = 𝟘 := by
    by_cases h : j = l
    · subst l
      have e : P p (F (g j)) (v p j) = Z p := ff_record_foreign_transverse_dark p _ _ (ready j)
      rw [← arm p j n,← omegaHaarCompletion_reminimize_selfAdjoint,e,omegaHaarCompletion_pair_zero_left]
    · exact apart p h (home p j) (housed p l n)
theorem vv (j : Port) : B p (v p j) (v p j) = B p (V p) (V p) := by
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,v,V,
        ff_record_foreign_transverse_energy p _ _ (ready j),
        ff_record_foreign_transverse_energy p site _ (by decide),
        ff_record_binary_ternary_angle _ (ar j),ff_record_binary_ternary_angle site rfl]

def hit (j : Port) := M p (g j) i
theorem inert {j : Port} {x : H p} (d : P p (cut j) x = Z p) :
    hit p j x = x := by
    have orth {y : H p} (f : P p (cut j) y = y) : B p y x = 𝟘 := by
        rw [← f,omegaHaarCompletion_reminimize_selfAdjoint,d,omegaHaarCompletion_pair_zero_right]
    have z (u : OmegaHaarAnchorIndex) (hu : OmegaHaarAnchorLE u (cut j)) : P p u x = Z p := by
        rw [← omegaHaarCompletion_reminimize_nested_down p _ _ hu,d,omegaHaarCompletion_reminimize_zero]
    have r : omegaHaarCompletion_reflection p (F (g j)) x =
        omegaHaarCompletion_reflection p (ffRecordForeign (g j) i) x := by
        unfold omegaHaarCompletion_reflection
        rw [z _ (sub j).1,z _ (sub j).2.2]
    unfold hit ffRecordMixedStep omegaHaarCompletion_responseStep
    unfold ffDRPFuelVisible at r
    rw [← r,omegaHaarCompletion_reflection_involution]
    apply ff_lateral_limit_off_bank
    intro n
    exact ⟨orth (housed p j n),orth (liftCut p (sub j).2.1
        (show P p (AutoPhase.inlet (g j)) (ffLateralIn p (g j) n) = _ from
        ff_buffer_read_same p (g j).node (g j).arity (g j).inlet n))⟩

theorem idle {j l : Port} (h : j ≠ l) {x : H p} (q : P p (cut l) x = x) :
    hit p j x = x := by
    have d := Twin.zeroAcross p _ _ _ q (separate j l h)
    exact inert p d

def axis (j l : Port) := D p (v p j) (v p l)
def swap (j l : Port) := ffOutletRankReflection p gain (axis p j l)
theorem norm {j l : Port} (h : j ≠ l) :
    gain * B p (axis p j l) (axis p j l) = 𝟙+𝟙 :=
    ff_outlet_matched_reflection p _ _ _ (by rw [vv,Cascade.normalized])
        ((vv p l).trans (vv p j).symm) (apart p (Ne.symm h) (home p l) (home p j))
theorem swapV {j l : Port} (h : j ≠ l) :
    swap p j l (v p j) = v p l ∧ swap p j l (v p l) = v p j := by
    have e : swap p j l (v p j) = v p l :=
        ff_outlet_matched_swap p _ _ _ (by rw [vv,Cascade.normalized]) (apart p (Ne.symm h) (home p l) (home p j))
    exact ⟨e,by rw [← e]; exact ff_outlet_rank_involutive p _ _ _ (norm p h)⟩
theorem skipV {j l t : Port} (h : j ≠ t) (k : l ≠ t) : swap p j l (v p t) = v p t := by
    apply ff_outlet_rank_pass
    rw [axis,omegaHaarCompletion_pair_difference_left,apart p h (home p j) (home p t),
        apart p k (home p l) (home p t),neg_zero,zero_add]
theorem skipO (j l t : Port) (n : TreeN) : swap p j l (out p t n) = out p t n := by
    apply ff_outlet_rank_pass
    rw [axis,omegaHaarCompletion_pair_difference_left,vo,vo,neg_zero,zero_add]

def route (x : H p) := swap p a b (swap p a ext x)
def step (x : H p) := route p (hit p b (hit p a x))
def run : Nat → H p → H p
    | 0, x => x
    | n+1, x => step p (run n x)

theorem isometry (x y : H p) : B p (step p x) (step p y) = B p x y := by
    unfold step route swap hit ffRecordMixedStep
    rw [ff_outlet_rank_pair p _ _ _ _ (norm p (j:=a) (l:=b) (by decide)),
        ff_outlet_rank_pair p _ _ _ _ (norm p (j:=a) (l:=ext) (by decide)),
        ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair,
        ff_lateral_limit_pair,omegaHaarCompletion_responseStep_pair]

theorem budget (n : Nat) (x : H p) : E p (run p n x) = E p x := by
    rw [← omegaHaarCompletion_pair_self,← omegaHaarCompletion_pair_self]
    induction n with
    | zero => rfl
    | succ n ih => rw [run,isometry,ih]

theorem add (x y : H p) : step p (A p x y) = A p (step p x) (step p y) := by
    unfold step route swap hit ffRecordMixedStep omegaHaarCompletion_responseStep
    simp only [reflAdd,ff_lateral_limit_add,ff_outlet_rank_add]
theorem scale (t : R) (x : H p) : step p (S p t x) = S p t (step p x) := by
    unfold step route swap hit ffRecordMixedStep omegaHaarCompletion_responseStep
    simp only [reflScale,ff_lateral_limit_scale,ff_outlet_rank_scale]

theorem routeO (j : Port) (n : TreeN) : route p (out p j n) = out p j n := by
    rw [route,skipO,skipO]
theorem routeV : route p (v p a) = v p ext ∧ route p (v p b) = v p a ∧
    route p (v p ext) = v p b := by
    have h := swapV p (j:=a) (l:=ext) (by decide)
    have f := swapV p (j:=a) (l:=b) (by decide)
    unfold route
    rw [h.1,h.2,skipV p (j:=a) (l:=b) (t:=ext) (by decide) (by decide),
        skipV p (j:=a) (l:=ext) (t:=b) (by decide) (by decide),f.1,f.2]
    exact ⟨rfl,rfl,rfl⟩

theorem routeMix (x y : H p) (u w : R) :
    route p (A p (S p u x) (S p w y)) = A p (S p u (route p x)) (S p w (route p y)) := by
    unfold route swap
    simp only [ff_outlet_rank_add,ff_outlet_rank_scale]

theorem tick (j : Port) (h : j ≠ ext) (n : TreeN) :
    step p (out p j (s n)) = out p j (s (s n)) := by
    have e (l : Port) : hit p l (out p l (s n)) = out p l (s (s n)) :=
        ff_record_mixed_passes_tail p _ _ (ready l) n
    unfold step
    cases j with
    | ext => exact False.elim (h rfl)
    | a => rw [e,idle p (by decide) (housed p a _),routeO]
    | b => rw [idle p (by decide) (housed p b _),e,routeO]

theorem launch :
    step p (out p a o) = A p (S p coeff (out p a i)) (S p (-omegaRealTwo) (v p ext)) := by
    have f : hit p a (out p a o) = A p (S p coeff (out p a i)) (S p (-omegaRealTwo) (v p a)) :=
        ff_record_mixed_mouth_decomposition p _ _ (ready a)
    have q : P p (cut a) (hit p a (out p a o)) = hit p a (out p a o) := by
        rw [f,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_scale,housed,home]
    rw [step,idle p (by decide) q,f,routeMix,routeO,(routeV p).1]

theorem ingress : step p (v p ext) = v p b := by
    rw [step,idle p (by decide) (home p ext),idle p (by decide) (home p ext),(routeV p).2.2]

theorem respond :
    step p (v p b) = A p (S p coupling (out p b i)) (S p coeff (v p a)) := by
    have f : hit p b (v p b) = A p (S p coupling (out p b i)) (S p coeff (v p b)) :=
        ff_record_mixed_shadow_decomposition p _ _ (ready b)
    rw [step,idle p (by decide) (home p b),f,routeMix,routeO,(routeV p).2.1]

theorem echo :
    step p (v p a) = A p (S p coupling (out p a i)) (S p coeff (v p ext)) := by
    have f : hit p a (v p a) = A p (S p coupling (out p a i)) (S p coeff (v p a)) :=
        ff_record_mixed_shadow_decomposition p _ _ (ready a)
    have q : P p (cut a) (hit p a (v p a)) = hit p a (v p a) := by
        rw [f,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
            omegaHaarCompletion_reminimize_scale,housed,home]
    rw [step,idle p (by decide) q,f,routeMix,routeO,(routeV p).1]

theorem outsideV : P p lab (v p ext) = Z p :=
    Twin.zeroAcross p _ _ _ (home p ext) outside

theorem backIn : P p lab (step p (v p ext)) = v p b := by
    rw [ingress]
    exact liftCut p (belowLab b (by decide)) (home p b)

theorem leaves : P p (cut ext) (step p (out p a o)) = S p (-omegaRealTwo) (v p ext) := by
    rw [launch,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_scale,home,
        Twin.zeroAcross p _ _ _ (housed p a i) (separate ext a (by decide)),
        Twin.sz,omegaHaarCompletion_zero_add]

theorem unit (j : Port) (n : TreeN) : B p (out p j n) (out p j n) = 𝟙 :=
    (ff_buffer_arm_gram p (g j).node (g j).arity (g j).out).1 n

theorem outLab (j : Port) (h : j ≠ ext) (n : TreeN) :
    P p lab (out p j n) = out p j n := liftCut p (belowLab j h) (housed p j n)

theorem unseen {x y : H p} (h : P p lab x = Z p) (e : P p lab y = y) :
    B p y x = 𝟘 := by
    rw [← e,omegaHaarCompletion_reminimize_selfAdjoint,h,omegaHaarCompletion_pair_zero_right]

theorem fixed {x : H p} (h : P p lab x = Z p) (f : B p (v p ext) x = 𝟘) :
    step p x = x := by
    have q (j : Port) (hj : j ≠ ext) : hit p j x = x := by
        apply inert
        rw [← omegaHaarCompletion_reminimize_nested_down p _ _ (belowLab j hj),
            h,omegaHaarCompletion_reminimize_zero]
    have w (j : Port) : B p (v p j) x = 𝟘 := by
        by_cases e : j = ext
        · rw [e,f]
        · exact unseen p h (liftCut p (belowLab j e) (home p j))
    have z (j l : Port) : swap p j l x = x := by
        apply ff_outlet_rank_pass
        rw [axis,omegaHaarCompletion_pair_difference_left,w,w,neg_zero,zero_add]
    rw [step,q a (by decide),q b (by decide),route,z,z]

theorem splitEnv (e : H p) (h : P p lab e = Z p) :
    ∃ t : R, ∃ y : H p, e = A p (S p t (v p ext)) y ∧ P p lab y = Z p ∧ step p y = y := by
    let t := gain * B p (v p ext) e
    let y := D p e (S p t (v p ext))
    have hy : P p lab y = Z p := by
        unfold y
        rw [omegaHaarCompletion_reminimize_difference,h,
            omegaHaarCompletion_reminimize_scale,outsideV,Twin.sz,p3gp_difference_zero_right]
    refine ⟨t,y,?_,hy,fixed p hy ?_⟩
    · apply omegaHaarCompletion_pair_ext p
      intro z
      unfold y
      rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_right,
          add_comm (B p z e),← add_assoc,add_neg_cancel,zero_add]
    · unfold y t
      rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_scale_right,
          vv,mul_comm gain,mul_assoc,Cascade.normalized,mul_one,add_neg_cancel]

theorem advance (j : Port) (h : j ≠ ext) (n : TreeN) (x : H p) :
    B p (out p j (s (s n))) (step p x) = B p (out p j (s n)) x := by
    rw [← tick p j h n,isometry]

def age : Nat → TreeN
    | 0 => i
    | n+1 => s (age n)

theorem stored (j : Port) (h : j ≠ ext) (t n : Nat) (x : H p) :
    B p (out p j (age t)) (run p (n+t) x) = B p (out p j i) (run p n x) := by
    induction t with
    | zero => rfl
    | succ t ih =>
        rw [age,Nat.add_succ,run,← ih]
        cases t with
        | zero => exact advance p j h o _
        | succ k => exact advance p j h (age k) _

theorem ov (j l : Port) (n : TreeN) : B p (out p j n) (v p l) = 𝟘 := by
    rw [omegaHaarCompletion_pair_comm,vo]

theorem ba (n : TreeN) : B p (out p b i) (out p a n) = 𝟘 :=
    apart p (by decide) (housed p b i) (housed p a n)

theorem bb : B p (out p b i) (out p b (s i)) = 𝟘 :=
    (ff_buffer_arm_gram p (g b).node (g b).arity (g b).out).2 _ _ (by decide)

def start (x : R) (e : H p) := A p (S p x (out p a o)) e

theorem readings (x : R) (e : H p) (h : P p lab e = Z p) :
    B p (out p a i) (run p 1 (start p x e)) = x*coeff ∧
    B p (out p b i) (run p 2 (start p x e)) = (gain*B p (v p ext) e)*coupling ∧
    B p (out p b i) (run p 3 (start p x e)) = x*((-omegaRealTwo)*coupling) := by
    obtain ⟨t,y,r,hy,fy⟩ := splitEnv p e h
    have q : gain*B p (v p ext) e = t := by
        have u := unseen p hy (outLab p b (by decide) i)
        have z : B p (v p ext) y = 𝟘 := by
            have k := isometry p (v p ext) y
            rw [ingress,fy,unseen p hy (liftCut p (belowLab b (by decide)) (home p b))] at k
            exact k.symm
        rw [r,omegaHaarCompletion_pair_add_right,z,add_zero,omegaHaarCompletion_pair_scale_right,
            vv,mul_left_comm,Cascade.normalized,mul_one]
    rw [q,r]
    have ta : step p (out p a i) = out p a (s i) := tick p a (by decide) o
    have tb : step p (out p b i) = out p b (s i) := tick p b (by decide) o
    have ua := tick p a (by decide) i
    simp only [start,run,add,scale,launch,ingress,respond,echo,ta,tb,ua,fy,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,ov,ba,bb,unit,
        unseen p hy (outLab p a (by decide) i),unseen p hy (outLab p b (by decide) i),
        mul_one,mul_zero,zero_add,add_zero,and_self]

theorem permanent (x : R) (e : H p) (h : P p lab e = Z p) (t : Nat) :
    B p (out p a (age (t+2))) (run p (3+t) (start p x e)) = x*coeff ∧
    B p (out p b (age t)) (run p (3+t) (start p x e)) = x*((-omegaRealTwo)*coupling) := by
    have k := stored p a (by decide) (t+2) 1 (start p x e)
    rw [show 1+(t+2) = 3+t by omega] at k
    rw [k,stored p b (by decide) t 3]
    exact ⟨(readings p x e h).1,(readings p x e h).2.2⟩

theorem present (j : Port) (n : TreeN) (y : H p) (h : B p (out p j n) y ≠ 𝟘) :
    P p (F (g j)) y ≠ Z p := by
    intro q
    apply h
    rw [← arm p j n,omegaHaarCompletion_reminimize_selfAdjoint,q,omegaHaarCompletion_pair_zero_right]

theorem both (x : R) (hx : x ≠ 𝟘) (e : H p) (h : P p lab e = Z p) (t : Nat) :
    let y := run p (3+t) (start p x e)
    P p (F (g a)) y ≠ Z p ∧ P p (F (g b)) y ≠ Z p := by
    have q := Twin.firstTwo p []
    obtain ⟨_,_,_,_,_,hc,hd⟩ := q
    obtain ⟨l,r⟩ := permanent p x e h t
    constructor
    · apply present p a (age (t+2))
      rw [l]
      exact TreeR.mul_ne_zero' hx hc
    · apply present p b (age t)
      rw [r]
      exact TreeR.mul_ne_zero' hx hd

theorem drainTest (t : Nat) : E p (run p t (O p rail o)) = 𝟙 := by
    rw [budget,← omegaHaarCompletion_pair_self]
    exact (ff_buffer_arm_gram p rail.node rail.arity rail.out).1 o

theorem environmentalSignal :
    B p (out p b i) (run p 2 (start p 𝟙 (v p ext))) = coupling ∧ 𝟘 < coupling := by
    rw [(readings p 𝟙 _ (outsideV p)).2.1,vv,Cascade.normalized,one_mul]
    exact ⟨rfl,Relative.pos.2⟩

theorem sourceBudget (x : R) (e : H p) (h : P p lab e = Z p) (t : Nat) :
    E p (run p t (start p x e)) = x*x + E p e := by
    rw [budget,start,sumEnergy,omegaHaarCompletion_energy_scale,← omegaHaarCompletion_pair_self p (out p a o),
        unit,mul_one]
    rw [omegaHaarCompletion_pair_scale_left,unseen p h (outLab p a (by decide) o),mul_zero]

theorem tickOne (j : Port) (h : j ≠ ext) : step p (out p j i) = out p j (s i) := tick p j h o
theorem threeA :
    run p 3 (v p a) =
      A p (S p coupling (out p a (s (s i))))
        (S p coeff (A p (S p coupling (out p b i)) (S p coeff (v p a)))) := by
    have q := tickOne p a (by decide)
    have r := tick p a (by decide) i
    change step p (step p (step p (v p a))) = _
    rw [echo,add,scale,scale,ingress,q,add,scale,scale,r,respond]

theorem threeB :
    run p 3 (v p b) =
      A p (S p coupling (out p b (s (s i))))
        (S p coeff (A p (S p coupling (out p a (s i))) (S p coeff (v p b)))) := by
    change step p (step p (step p (v p b))) = _
    rw [respond,add,scale,scale,echo,tickOne p b (by decide),
        add,scale,scale,tick p b (by decide) i,add,scale,scale,ingress,tickOne p a (by decide)]

theorem threeExterior :
    run p 3 (v p ext) =
      A p (S p coupling (out p b (s i)))
        (S p coeff (A p (S p coupling (out p a i)) (S p coeff (v p ext)))) := by
    change step p (step p (step p (v p ext))) = _
    rw [ingress,respond,add,scale,scale,tickOne p b (by decide),echo]

end CNNA.Return
