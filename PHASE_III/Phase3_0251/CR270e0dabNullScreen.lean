import Rootless_Global.G666HaarMarkedLorentzLieClassification

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.NullScreen

local notation "K" => R175Scalar
local notation "V" => R175Coordinates
local notation "A" => Cliff.addV4
local notation "S" => Cliff.smulV4
local notation "N" => OmegaNode TreeN.zero
set_option maxHeartbeats 900000
set_option maxRecDepth 8192

def metric (x y : V) := r175Dot (r177SignVector r177LorentzSigns x) y

theorem metric_on_frame (p : N) (F : R175Frame p) (x y : V) :
    omegaHaarCompletion_pair p (r175Embed p F y)
        (r175Embed p F (r177SignVector r177LorentzSigns x)) = metric x y := by
    rw [r175Embed_dot,r175Coords_embed]
    rfl

theorem formula (x y : V) :
    metric x y = (x.y1*y.y1 + -(x.y2*y.y2)) + (-(x.y3*y.y3) + -(x.y4*y.y4)) := by
    simp only [metric,r175Dot,r177SignVector,r177LorentzSigns,neg_mul,one_mul]

theorem symmetric (x y : V) : metric x y = metric y x := by
    rw [formula,formula y x,mul_comm x.y1,mul_comm x.y2,mul_comm x.y3,mul_comm x.y4]

theorem additive (x y z : V) : metric (A x y) z = metric x z + metric y z := by
    simp only [formula,Cliff.addV4,right_distrib,neg_add]
    rw [add_add_add_comm (x.y1 * _) (y.y1 * _),add_add_add_comm (-(x.y3 * _)) (-(y.y3 * _)),
        add_add_add_comm]

theorem homogeneous (t : K) (x y : V) : metric (S t x) y = t * metric x y := by
    simp only [formula,Cliff.smulV4,mul_assoc,left_distrib,mul_neg]

abbrev Rep (k : V) := {x : V // metric k x = 𝟘}
def Gauge (k : V) (x y : Rep k) : Prop := ∃ t : K, x.val = A y.val (S t k)
def Screen (k : V) := Quot (Gauge k)
def put (k : V) (x : Rep k) : Screen k := Quot.mk _ x

theorem gauge_pair {k : V} (x y z : Rep k) (h : Gauge k x y) :
    metric x.val z.val = metric y.val z.val := by
    obtain ⟨t,ht⟩ := h
    rw [ht,additive,homogeneous,z.property,mul_zero,add_zero]

def row (k : V) (x : Rep k) : Screen k → K :=
    Quot.lift (fun y : Rep k => -(metric x.val y.val)) (by
        intro u v huv
        rw [symmetric x.val u.val,symmetric x.val v.val,gauge_pair u v x huv])

def pair (k : V) : Screen k → Screen k → K :=
    Quot.lift (row k) (by
        intro u v huv
        funext q
        induction q using Quot.ind with
        | mk x =>
            change -(metric u.val x.val) = -(metric v.val x.val)
            rw [gauge_pair u v x huv])

theorem pair_put (k : V) (x y : Rep k) :
    pair k (put k x) (put k y) = -(metric x.val y.val) := rfl

def ray : V := ⟨𝟙,𝟙,𝟘,𝟘⟩

theorem perp (x : V) : metric ray x = 𝟘 ↔ x.y1 = x.y2 := by
    simp only [formula,ray,one_mul,zero_mul,neg_zero,add_zero]
    constructor
    · exact eq_of_add_neg_eq_zero
    · intro he
      rw [he,add_neg_cancel]

theorem ray_null : metric ray ray = 𝟘 := (perp ray).mpr rfl

def lift (a : K × K) : Rep ray := ⟨⟨𝟘,𝟘,a.1,a.2⟩,(perp _).mpr rfl⟩
def point (a : K × K) := put ray (lift a)
def read : Screen ray → K × K :=
    Quot.lift (fun v : Rep ray => (v.val.y3,v.val.y4)) (by
        rintro u v ⟨t,ht⟩
        rw [ht]
        simp only [Cliff.addV4,Cliff.smulV4,ray,mul_zero,add_zero])

theorem read_point (a : K × K) : read (point a) = a := rfl

theorem point_read (x : Screen ray) : point (read x) = x := by
    induction x using Quot.ind with
    | mk u =>
        symm
        apply Quot.sound
        refine ⟨u.val.y1,?_⟩
        have h := (perp _).mp u.property
        change u.val = A (lift (u.val.y3,u.val.y4)).val (S u.val.y1 ray)
        apply Cliff.v4_ext <;>
            simp only [Cliff.addV4,Cliff.smulV4,lift,ray,mul_zero,mul_one,add_zero,zero_add,h]

theorem pair_point (a b : K × K) : pair ray (point a) (point b) = a.1*b.1 + a.2*b.2 := by
    rw [point,point,pair_put,formula]
    simp only [lift,zero_mul,neg_zero,zero_add,neg_add,neg_neg]

theorem pair_read (x y : Screen ray) :
    pair ray x y = (read x).1*(read y).1 + (read x).2*(read y).2 := by
    have h := pair_point (read x) (read y)
    rw [point_read,point_read] at h
    exact h

theorem zero_energy (x : Screen ray) (hx : pair ray x x = 𝟘) : x = point (𝟘,𝟘) := by
    rw [pair_read] at hx
    have hz (a b : K) (he : a*a+b*b = 𝟘) : a = 𝟘 := by
        have hh := TreeR.add_le_add_left (a*a) (omegaReal_square_nonneg b)
        rw [he,add_zero] at hh
        exact TreeR.eq_of_not_not_eq (fun hn =>
            TreeR.mul_ne_zero' hn hn (TreeR.le_antisymm hh (omegaReal_square_nonneg a)))
    have h1 := hz _ _ hx
    rw [add_comm] at hx
    have h2 := hz _ _ hx
    exact (point_read x).symm.trans (congrArg point (Prod.ext h1 h2))

structure Lorentz where
    run : V → V
    add : ∀ x y, run (A x y) = A (run x) (run y)
    scale : ∀ a x, run (S a x) = S a (run x)
    preserve : ∀ x y, metric (run x) (run y) = metric x y
    back : V → V
    left : ∀ x, back (run x) = x
    right : ∀ x, run (back x) = x

theorem Lorentz.injective (L : Lorentz) {x y : V} (h : L.run x = L.run y) : x = y := by
    have e := congrArg L.back h
    rw [L.left,L.left] at e
    exact e

def Lorentz.inv (L : Lorentz) : Lorentz where
    run := L.back
    add := by
        intro x y
        apply L.injective
        rw [L.right,L.add,L.right,L.right]
    scale := by
        intro t x
        apply L.injective
        rw [L.right,L.scale,L.right]
    preserve := by
        intro x y
        rw [← L.preserve (L.back x) (L.back y),L.right,L.right]
    back := L.run
    left := L.right
    right := L.left

def Lorentz.comp (L M : Lorentz) : Lorentz where
    run := fun x => L.run (M.run x)
    add := by intro x y; rw [M.add,L.add]
    scale := by intro t x; rw [M.scale,L.scale]
    preserve := by intro x y; rw [L.preserve,M.preserve]
    back := fun x => M.back (L.back x)
    left := by intro x; rw [L.left,M.left]
    right := by intro x; rw [M.right,L.right]

def act (L : Lorentz) (k l : V) (h : L.run k = l) (x : Rep k) : Rep l :=
    ⟨L.run x.val,by rw [← h,L.preserve,x.property]⟩

theorem gauge_act (L : Lorentz) (k l : V) (h : L.run k = l) (x y : Rep k)
    (hx : Gauge k x y) : Gauge l (act L k l h x) (act L k l h y) := by
    obtain ⟨t,ht⟩ := hx
    refine ⟨t,?_⟩
    change L.run x.val = A (L.run y.val) (S t l)
    rw [ht,L.add,L.scale,h]

def move (L : Lorentz) (k l : V) (h : L.run k = l) : Screen k → Screen l :=
    Quot.lift (fun x => put l (act L k l h x))
        (fun x y e => Quot.sound (gauge_act L k l h x y e))

def map (L : Lorentz) (k : V) : Screen k → Screen (L.run k) := move L k (L.run k) rfl

theorem map_put (L : Lorentz) (k : V) (x : Rep k) :
    map L k (put k x) = put (L.run k) (act L k (L.run k) rfl x) := rfl

theorem pair_move (L : Lorentz) (k l : V) (h : L.run k = l) (x y : Screen k) :
    pair l (move L k l h x) (move L k l h y) = pair k x y := by
    induction x using Quot.ind with
    | mk u =>
        induction y using Quot.ind with
        | mk v =>
            change -(metric (L.run u.val) (L.run v.val)) = -(metric u.val v.val)
            rw [L.preserve]

theorem pair_map (L : Lorentz) (k : V) (x y : Screen k) :
    pair (L.run k) (map L k x) (map L k y) = pair k x y :=
    pair_move L k _ rfl x y

theorem map_comp (L M : Lorentz) (k : V) (x : Screen k) :
    map (L.comp M) k x = map L (M.run k) (map M k x) := by
    induction x using Quot.ind with
    | mk u => rfl

def unmap (L : Lorentz) (k : V) : Screen (L.run k) → Screen k :=
    move L.inv (L.run k) k (L.left k)

theorem unmap_map (L : Lorentz) (k : V) (x : Screen k) :
    unmap L k (map L k x) = x := by
    induction x using Quot.ind with
    | mk u =>
        apply congrArg (put k)
        apply Subtype.ext
        exact L.left _

theorem map_unmap (L : Lorentz) (k : V) (x : Screen (L.run k)) :
    map L k (unmap L k x) = x := by
    induction x using Quot.ind with
    | mk u =>
        apply congrArg (put (L.run k))
        apply Subtype.ext
        exact L.right _

theorem image_chart (L : Lorentz) :
    (∀ a, read (unmap L ray (map L ray (point a))) = a) ∧
    (∀ x, map L ray (point (read (unmap L ray x))) = x) ∧
    (∀ a b, pair (L.run ray) (map L ray (point a)) (map L ray (point b)) =
        a.1*b.1 + a.2*b.2) := by
    refine ⟨?_,?_,?_⟩
    · intro a
      rw [unmap_map,read_point]
    · intro x
      rw [point_read,map_unmap]
    · intro a b
      rw [pair_map,pair_point]

theorem image_null (L : Lorentz) : metric (L.run ray) (L.run ray) = 𝟘 :=
    (L.preserve ray ray).trans ray_null

private theorem add_assoc_v (x y z : V) : A (A x y) z = A x (A y z) := by
    apply Cliff.v4_ext <;> exact add_assoc _ _ _

private theorem scale_plus (a b : K) (x : V) : A (S a x) (S b x) = S (a+b) x := by
    apply Cliff.v4_ext <;> exact (right_distrib _ _ _).symm

private theorem plus_scale (a : K) (x y : V) : S a (A x y) = A (S a x) (S a y) := by
    apply Cliff.v4_ext <;> exact left_distrib _ _ _

private theorem scale_scale (a b : K) (x : V) : S a (S b x) = S (a*b) x := by
    apply Cliff.v4_ext <;> exact (mul_assoc _ _ _).symm

private theorem add_interchange (x y z t : V) : A (A x y) (A z t) = A (A x z) (A y t) := by
    apply Cliff.v4_ext <;> exact add_add_add_comm _ _ _ _

private theorem plus_zero (x y : V) : A x (S 𝟘 y) = x := by
    apply Cliff.v4_ext <;> simp only [Cliff.addV4,Cliff.smulV4,zero_mul,add_zero]

def reflect (w : V) (a : K) (x : V) : V := A x (S (a*metric x w) w)

theorem reflect_add (w x y : V) (a : K) :
    reflect w a (A x y) = A (reflect w a x) (reflect w a y) := by
    unfold reflect
    rw [additive,left_distrib,← scale_plus,add_interchange]

theorem reflect_scale (w x : V) (a t : K) :
    reflect w a (S t x) = S t (reflect w a x) := by
    unfold reflect
    rw [homogeneous,plus_scale,scale_scale,mul_left_comm a t]

theorem reflect_self (w x y : V) (a : K) :
    metric (reflect w a x) y = metric x (reflect w a y) := by
    unfold reflect
    rw [additive,homogeneous,symmetric x (A _ _),additive,homogeneous,
        symmetric y x,symmetric w y,symmetric w x,mul_right_comm]

theorem reflect_involutive (w x : V) (a : K)
    (hw : a * metric w w = -𝟙 + -𝟙) :
    reflect w a (reflect w a x) = x := by
    have hh : metric (reflect w a x) w = -(metric x w) := by
        unfold reflect
        rw [additive,homogeneous,mul_comm a _,mul_assoc,hw,left_distrib,mul_neg,
            mul_one,← add_assoc,add_neg_cancel,zero_add]
    unfold reflect at hh ⊢
    rw [hh,mul_neg,add_assoc_v,scale_plus,add_neg_cancel,plus_zero]

def mirror (w : V) (a : K) (hw : a * metric w w = -𝟙 + -𝟙) : Lorentz where
    run := reflect w a
    add := fun x y => reflect_add w x y a
    scale := fun t x => reflect_scale w x a t
    preserve := by
        intro x y
        rw [reflect_self,reflect_involutive w y a hw]
    back := reflect w a
    left := fun x => reflect_involutive w x a hw
    right := fun x => reflect_involutive w x a hw

theorem swap_null (k l : V) (hk : metric k k = 𝟘) (hl : metric l l = 𝟘)
    (h : 𝟘 < metric k l) : ∃ L : Lorentz, L.run k = l := by
    obtain ⟨a,ha⟩ := TreeR.exists_inv_of_apart (x := metric k l) (Or.inr h)
    let w := A l (S (-𝟙) k)
    have h1 : metric k w = metric k l := by
        unfold w
        rw [symmetric,additive,homogeneous,hk,mul_zero,add_zero,symmetric]
    have h2 : metric l w = -(metric k l) := by
        unfold w
        rw [symmetric,additive,homogeneous,hl,zero_add,neg_mul,one_mul]
    have hw : a * metric w w = -𝟙 + -𝟙 := by
        change a * metric (A l (S (-𝟙) k)) w = _
        rw [additive,homogeneous,h1,h2,neg_mul,one_mul,left_distrib,mul_neg,mul_comm a _,ha]
    refine ⟨mirror w a hw,?_⟩
    change A k (S (a*metric k w) w) = l
    rw [h1,mul_comm a,ha]
    unfold w
    apply Cliff.v4_ext <;>
        simp only [Cliff.addV4,Cliff.smulV4,one_mul,neg_mul] <;> rw [add_left_comm,add_neg_cancel,add_zero]

def opposite : V := ⟨𝟙,-𝟙,𝟘,𝟘⟩

theorem opposite_null : metric opposite opposite = 𝟘 := by
    rw [formula]
    simp only [opposite,neg_mul_neg,mul_one,zero_mul,neg_zero,add_zero,add_neg_cancel]

theorem reaches (k : V) (hk : metric k k = 𝟘) (ht : 𝟘 < k.y1) :
    ∃ L : Lorentz, L.run ray = k := by
    rcases TreeR.lt_cotrans k.y2 ht with hp | hm
    · have h : 𝟘 < metric opposite k := by
          have hr := TreeR.add_lt_add_right k.y1 hp
          rw [zero_add,add_comm k.y2] at hr
          rw [formula]
          simp only [opposite,one_mul,neg_mul,neg_neg,zero_mul,neg_zero,add_zero]
          exact TreeR.lt_trans ht hr
      have hh : 𝟘 < metric ray opposite := by
          have hr := TreeR.add_lt_add_right (𝟙 : K) TreeR.zero_lt_one
          rw [zero_add] at hr
          rw [formula]
          simp only [ray,opposite,one_mul,neg_neg,zero_mul,neg_zero,add_zero]
          exact TreeR.lt_trans TreeR.zero_lt_one hr
      obtain ⟨L,hL⟩ := swap_null opposite k opposite_null hk h
      obtain ⟨M,hM⟩ := swap_null ray opposite ray_null opposite_null hh
      refine ⟨L.comp M,?_⟩
      change L.run (M.run ray) = k
      rw [hM,hL]
    · apply swap_null ray k ray_null hk
      have hh := TreeR.add_lt_add_right (-k.y2) hm
      rw [add_neg_cancel] at hh
      rw [formula]
      simp only [ray,one_mul,zero_mul,neg_zero,add_zero]
      exact hh

theorem all_null_planes (k : V) (hk : metric k k = 𝟘) (ht : 𝟘 < k.y1) :
    ∃ (write : K × K → Screen k) (get : Screen k → K × K),
    (∀ a, get (write a) = a) ∧ (∀ x, write (get x) = x) ∧
    ∀ a b, pair k (write a) (write b) = a.1*b.1 + a.2*b.2 := by
    obtain ⟨L,rfl⟩ := reaches k hk ht
    exact ⟨fun a => map L ray (point a),fun x => read (unmap L ray x),image_chart L⟩

def spin (x : V) : V := ⟨x.y1,x.y2,-x.y4,x.y3⟩
def unspin (x : V) : V := ⟨x.y1,x.y2,x.y4,-x.y3⟩

def quarter : Lorentz where
    run := spin
    add := by
        intro x y
        apply Cliff.v4_ext <;> simp only [spin,Cliff.addV4,neg_add]
    scale := by
        intro t x
        apply Cliff.v4_ext <;> simp only [spin,Cliff.smulV4,mul_neg]
    preserve := by
        intro x y
        rw [formula,formula x y]
        simp only [spin,neg_mul_neg]
        rw [add_comm (-(x.y4*y.y4))]
    back := unspin
    left := by
        intro x
        apply Cliff.v4_ext <;> simp only [spin,unspin,neg_neg]
    right := by
        intro x
        apply Cliff.v4_ext <;> simp only [spin,unspin,neg_neg]

theorem quarter_ray : quarter.run ray = ray := by
    change spin ray = _
    apply Cliff.v4_ext <;> simp only [spin,ray,neg_zero]

theorem quarter_point (a : K × K) :
    move quarter ray ray quarter_ray (point a) = point (-a.2,a.1) := rfl

theorem no_fixed_polarization (x : Screen ray)
    (hx : move quarter ray ray quarter_ray x = x) : x = point (𝟘,𝟘) := by
    rw [← point_read x,quarter_point] at hx
    have e := congrArg read hx
    rw [read_point,read_point] at e
    have h1 : -(read x).2 = (read x).1 := congrArg Prod.fst e
    have h2 : (read x).1 = (read x).2 := congrArg Prod.snd e
    rw [h2] at h1
    have hz : omegaRealTwo * (read x).2 = 𝟘 := by
        rw [omegaRealTwo_mul_eq_add]
        exact (congrArg (fun y => (read x).2+y) h1.symm).trans (add_neg_cancel _)
    have h0 : (read x).2 = 𝟘 := by
        rw [← omegaRealHalf_two_mul (read x).2,hz,mul_zero]
    exact (point_read x).symm.trans (congrArg point (Prod.ext (h2.trans h0) h0))

private theorem boost_inv (a b t x : K) (h : a*a + -(b*b) = 𝟙) :
    a*(a*t+b*x)+ -b*(b*t+a*x) = t ∧ -b*(a*t+b*x)+a*(b*t+a*x) = x := by
    constructor
    · rw [left_distrib,neg_mul,left_distrib,neg_add,add_add_add_comm,
          ← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,mul_comm b a,add_neg_cancel,add_zero,
          ← neg_mul,← right_distrib,h,one_mul]
    · rw [neg_mul,left_distrib,left_distrib,neg_add,add_add_add_comm,
          ← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,mul_comm b a,neg_add_cancel,zero_add,
          add_comm,← neg_mul,← right_distrib,h,one_mul]

def axial (a b : K) (x : V) : V :=
    ⟨a*x.y1+b*x.y2,b*x.y1+a*x.y2,x.y3,x.y4⟩

theorem axial_inverse (a b : K) (h : a*a + -(b*b) = 𝟙) (x : V) :
    axial a (-b) (axial a b x) = x := by
    obtain ⟨hx,hy⟩ := boost_inv a b x.y1 x.y2 h
    exact Cliff.v4_ext hx hy rfl rfl

private theorem boost_pair (a b t x u y : K) (h : a*a + -(b*b) = 𝟙) :
    (a*t+b*x)*(a*u+b*y) + -((b*t+a*x)*(b*u+a*y)) = t*u + -(x*y) := by
    let i := PE.var TreeN.zero
    let j := PE.var (TreeN.succ TreeN.zero)
    let r := PE.var (TreeN.succ (TreeN.succ TreeN.zero))
    let s := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))
    let m := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero))))
    let n := PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.zero)))))
    have hw := polyCheck_sound (lookup [a,b,t,x,u,y]) (show polyCheck
        ((i*r+j*s)*(i*m+j*n) + -((j*r+i*s)*(j*m+i*n))) ((i*i+ -(j*j))*(r*m+ -(s*n))) = true
        from by decide +kernel)
    change (a*t+b*x)*(a*u+b*y) + -((b*t+a*x)*(b*u+a*y)) = (a*a+ -(b*b))*(t*u+ -(x*y)) at hw
    rw [h,one_mul] at hw
    exact hw

def boost (a b : K) (h : a*a + -(b*b) = 𝟙) : Lorentz where
    run := axial a b
    add := by
        intro x y
        apply Cliff.v4_ext <;> simp only [axial,Cliff.addV4,left_distrib] <;> rw [add_add_add_comm]
    scale := by
        intro t x
        apply Cliff.v4_ext <;> simp only [axial,Cliff.smulV4,left_distrib] <;>
            rw [mul_left_comm a t,mul_left_comm b t]
    preserve := by
        intro x y
        rw [formula,formula x y]
        exact congrArg (fun z => z + (-(x.y3*y.y3) + -(x.y4*y.y4)))
            (boost_pair a b x.y1 x.y2 y.y1 y.y2 h)
    back := axial a (-b)
    left := axial_inverse a b h
    right := by
        intro x
        have hn : a*a + -(-b * -b) = 𝟙 := by rw [neg_mul_neg,h]
        have hw := axial_inverse a (-b) hn x
        rw [neg_neg] at hw
        exact hw

theorem boost_ray (a b : K) (h : a*a + -(b*b) = 𝟙) :
    (boost a b h).run ray = S (a+b) ray ∧ (boost a b h).run opposite = S (a+ -b) opposite := by
    constructor
    · change axial a b ray = _
      apply Cliff.v4_ext <;> simp only [axial,Cliff.smulV4,ray,mul_zero,mul_one] <;> rw [add_comm]
    · change axial a b opposite = _
      apply Cliff.v4_ext <;> simp only [axial,Cliff.smulV4,opposite,mul_zero,mul_one,mul_neg,
          neg_add,neg_neg] <;> rw [add_comm]

theorem boost_point (a b : K) (h : a*a + -(b*b) = 𝟙) (v : K × K) :
    ∃ x : Rep ((boost a b h).run ray), x.val = (lift v).val ∧
        map (boost a b h) ray (point v) = put ((boost a b h).run ray) x := by
    refine ⟨act (boost a b h) ray _ rfl (lift v),?_,rfl⟩
    change axial a b (lift v).val = (lift v).val
    apply Cliff.v4_ext <;> simp only [axial,lift,mul_zero,add_zero]

def plusRep (k : V) (x y : Rep k) : Rep k :=
    ⟨A x.val y.val,by
        rw [symmetric,additive,symmetric x.val,symmetric y.val,x.property,y.property,add_zero]⟩

def timesRep (k : V) (a : K) (x : Rep k) : Rep k :=
    ⟨S a x.val,by rw [symmetric,homogeneous,symmetric x.val,x.property,mul_zero]⟩

def plusRow (k : V) (x : Rep k) : Screen k → Screen k :=
    Quot.lift (fun y => put k (plusRep k x y)) (by
        rintro y z ⟨t,ht⟩
        apply Quot.sound
        refine ⟨t,?_⟩
        change A x.val y.val = A (A x.val z.val) (S t k)
        rw [ht,add_assoc_v])

def plus (k : V) : Screen k → Screen k → Screen k :=
    Quot.lift (plusRow k) (by
        rintro x y ⟨t,ht⟩
        funext q
        induction q using Quot.ind with
        | mk z =>
            apply Quot.sound
            refine ⟨t,?_⟩
            change A x.val z.val = A (A y.val z.val) (S t k)
            rw [ht]
            apply Cliff.v4_ext <;> exact add_right_comm _ _ _)

def times (k : V) (a : K) : Screen k → Screen k :=
    Quot.lift (fun x => put k (timesRep k a x)) (by
        rintro x y ⟨t,ht⟩
        apply Quot.sound
        refine ⟨a*t,?_⟩
        change S a x.val = A (S a y.val) (S (a*t) k)
        rw [ht,plus_scale,scale_scale])

theorem point_plus (a b : K × K) :
    plus ray (point a) (point b) = point (a.1+b.1,a.2+b.2) := by
    apply congrArg (put ray)
    apply Subtype.ext
    change A (lift a).val (lift b).val = (lift (a.1+b.1,a.2+b.2)).val
    apply Cliff.v4_ext <;> simp only [Cliff.addV4,lift,add_zero]

theorem point_times (a : K) (v : K × K) :
    times ray a (point v) = point (a*v.1,a*v.2) := by
    apply congrArg (put ray)
    apply Subtype.ext
    change S a (lift v).val = (lift (a*v.1,a*v.2)).val
    apply Cliff.v4_ext <;> simp only [Cliff.smulV4,lift,mul_zero]

theorem map_plus (L : Lorentz) (k : V) (x y : Screen k) :
    map L k (plus k x y) = plus (L.run k) (map L k x) (map L k y) := by
    induction x using Quot.ind with
    | mk u =>
        induction y using Quot.ind with
        | mk v =>
            apply congrArg (put (L.run k))
            apply Subtype.ext
            exact L.add _ _

theorem map_times (L : Lorentz) (k : V) (a : K) (x : Screen k) :
    map L k (times k a x) = times (L.run k) a (map L k x) := by
    induction x using Quot.ind with
    | mk u =>
        apply congrArg (put (L.run k))
        apply Subtype.ext
        exact L.scale _ _

theorem all_null_linear (k : V) (hk : metric k k = 𝟘) (ht : 𝟘 < k.y1) :
    ∃ (write : K × K → Screen k) (get : Screen k → K × K),
    (∀ a, get (write a) = a) ∧ (∀ x, write (get x) = x) ∧
    (∀ a b, pair k (write a) (write b) = a.1*b.1 + a.2*b.2) ∧
    (∀ a b, plus k (write a) (write b) = write (a.1+b.1,a.2+b.2)) ∧
    (∀ t a, times k t (write a) = write (t*a.1,t*a.2)) := by
    obtain ⟨L,rfl⟩ := reaches k hk ht
    obtain ⟨hi,hj,hp⟩ := image_chart L
    refine ⟨fun a => map L ray (point a),fun x => read (unmap L ray x),hi,hj,hp,?_,?_⟩
    · intro a b
      rw [← map_plus,point_plus]
    · intro t a
      rw [← map_times,point_times]

end CNNA.NullScreen

