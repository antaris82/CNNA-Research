import Phase3_0251.CR270e0dabNullScreen
import ConsolidatedRun2.B04MarkedHolonomy

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
namespace CNNA.NullScreen

local notation "K" => R175Scalar
local notation "V" => R175Coordinates
local notation "W" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "J" => r173RotationInv
local notation "A" => Cliff.addV4
local notation "S" => Cliff.smulV4
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

def axis (q : W) (x : V) : V :=
    ⟨x.y1,x.y2,(M q (x.y3,x.y4)).1,(M q (x.y3,x.y4)).2⟩

theorem axis_comp (q r : W) (x : V) : axis q (axis r x) = axis (M q r) x := by
    have e := (r173Rotation_mul_assoc q r (x.y3,x.y4)).symm
    exact Cliff.v4_ext rfl rfl (congrArg Prod.fst e) (congrArg Prod.snd e)

theorem axis_one (x : V) : axis r173RotationOne x = x := by
    have e := (r173Rotation_mul_comm r173RotationOne (x.y3,x.y4)).trans (r173Rotation_mul_one _)
    exact Cliff.v4_ext rfl rfl (congrArg Prod.fst e) (congrArg Prod.snd e)

def turn (q : W) (h : r173RotationUnit q) : Lorentz where
    run := axis q
    add := by
        intro x y
        apply Cliff.v4_ext <;>
            simp only [axis,r173RotationMul,Cliff.addV4,left_distrib,neg_add] <;> rw [add_add_add_comm]
    scale := by
        intro t x
        apply Cliff.v4_ext <;>
            simp only [axis,r173RotationMul,Cliff.smulV4,left_distrib,mul_neg] <;>
            rw [mul_left_comm q.1 t,mul_left_comm q.2 t]
    preserve := by
        intro x y
        rw [formula,formula x y,← neg_add,← neg_add]
        have e := r173Rotation_dot_identity q.1 q.2 x.y3 x.y4 y.y3 y.y4
        change q.1*q.1 + q.2*q.2 = 𝟙 at h
        rw [h,one_mul] at e
        exact congrArg (fun z => x.y1*y.y1 + -(x.y2*y.y2) + -z) e
    back := axis (J q)
    left := by
        intro x
        rw [axis_comp,r173Rotation_mul_comm,r173Rotation_mul_inv q h,axis_one]
    right := by
        intro x
        rw [axis_comp,r173Rotation_mul_inv q h,axis_one]

theorem turn_ray (q : W) (h : r173RotationUnit q) : (turn q h).run ray = ray := by
    change axis q ray = _
    apply Cliff.v4_ext <;> simp only [axis,ray,r173RotationMul,mul_zero,neg_zero,add_zero]

theorem turn_point (q : W) (h : r173RotationUnit q) (u : W) :
    move (turn q h) ray ray (turn_ray q h) (point u) = point (M q u) := rfl

theorem turn_mul (q r : W) (h : r173RotationUnit q) (g : r173RotationUnit r) (x : V) :
    ((turn q h).comp (turn r g)).run x = (turn (M q r) (r173Rotation_mul_unit q r h g)).run x :=
    axis_comp q r x

theorem move_comp_ray (L R : Lorentz) (h : L.run ray = ray) (g : R.run ray = ray)
    (e : (L.comp R).run ray = ray) (x : Screen ray) :
    move (L.comp R) ray ray e x = move L ray ray h (move R ray ray g x) := by
    induction x using Quot.ind with
    | mk x => rfl


def normal (t : K) : V := ⟨ofQ omegaHalfQ * t, ofQ omegaHalfQ * t,𝟙,𝟘⟩

theorem normal_sq (t : K) : omegaRealTwo * metric (normal t) (normal t) = -𝟙 + -𝟙 := by
    rw [omegaRealTwo_mul_eq_add,formula]
    simp only [normal,add_neg_cancel,mul_one,mul_zero,neg_zero,add_zero,zero_add]

def planeFlip (t : K) := mirror (normal t) omegaRealTwo (normal_sq t)

def face (w x y : K) : V := ⟨w,w,x,y⟩

theorem planeFlip_face (t w x y : K) :
    (planeFlip t).run (face w x y) = face (w + -(t*x)) (-x) y := by
    have e : metric (face w x y) (normal t) = -x := by
        simp only [formula,face,normal,add_neg_cancel,mul_one,mul_zero,neg_zero,add_zero,zero_add]
    have b : omegaRealTwo * -x * (ofQ omegaHalfQ * t) = -(t*x) := by
        rw [← mul_assoc,mul_comm _ (ofQ _),omegaRealHalf_two_mul,neg_mul,mul_comm]
    have c : x + omegaRealTwo * -x = -x := by
        rw [omegaRealTwo_mul_eq_add,← add_assoc,add_neg_cancel,zero_add]
    change reflect (normal t) omegaRealTwo (face w x y) = _
    rw [reflect,e]
    apply Cliff.v4_ext <;> simp only [Cliff.addV4,Cliff.smulV4,normal,face,b,c,mul_zero,mul_one,add_zero]

def shiftX (t : K) := (planeFlip t).comp (planeFlip 𝟘)

theorem shiftX_face (t w x y : K) :
    (shiftX t).run (face w x y) = face (w+t*x) x y := by
    change (planeFlip t).run ((planeFlip 𝟘).run _) = _
    rw [planeFlip_face,planeFlip_face,zero_mul,neg_zero,add_zero,mul_neg,neg_neg,neg_neg]

def shiftY (t : K) := quarter.comp ((shiftX t).comp quarter.inv)

theorem shiftY_face (t w x y : K) :
    (shiftY t).run (face w x y) = face (w+t*y) x y := by
    change spin ((shiftX t).run (face w y (-x))) = _
    rw [shiftX_face]
    apply Cliff.v4_ext <;> simp only [spin,face,neg_neg]

def shear (u : W) := (shiftX u.1).comp (shiftY u.2)

theorem shear_face (u : W) (w x y : K) :
    (shear u).run (face w x y) = face (w+(u.1*x+u.2*y)) x y := by
    change (shiftX u.1).run ((shiftY u.2).run _) = _
    rw [shiftY_face,shiftX_face,add_assoc,add_comm (u.2*y)]

theorem shear_ray (u : W) : (shear u).run ray = ray := by
    change (shear u).run (face 𝟙 𝟘 𝟘) = face 𝟙 𝟘 𝟘
    rw [shear_face,mul_zero,mul_zero,add_zero,add_zero]

theorem shear_trivial (u : W) (x : Screen ray) :
    move (shear u) ray ray (shear_ray u) x = x := by
    rw [← point_read x]
    apply Quot.sound
    let a := (read x).1
    let b := (read x).2
    refine ⟨u.1*a+u.2*b,?_⟩
    change (shear u).run (face 𝟘 a b) = A (face 𝟘 a b) (S (u.1*a+u.2*b) ray)
    rw [shear_face]
    apply Cliff.v4_ext <;> simp only [face,Cliff.addV4,Cliff.smulV4,ray,mul_one,mul_zero,add_zero]


def ex : V := face 𝟘 𝟙 𝟘
def ey : V := face 𝟘 𝟘 𝟙
def et : V := ⟨𝟙,𝟘,𝟘,𝟘⟩

theorem metric_et (x : V) : metric et x = x.y1 := by
    simp only [formula,et,one_mul,zero_mul,neg_zero,add_zero]

theorem metric_ray (x : V) : metric ray x = x.y1 + -x.y2 := by
    simp only [formula,ray,one_mul,zero_mul,neg_zero,add_zero]

theorem metric_ex (x : V) : metric ex x = -x.y3 := by
    simp only [formula,ex,face,one_mul,zero_mul,neg_zero,add_zero,zero_add]

theorem metric_ey (x : V) : metric ey x = -x.y4 := by
    simp only [formula,ey,face,one_mul,zero_mul,neg_zero,add_zero,zero_add]

private theorem neg_injective {a b : K} (h : -a = -b) : a = b := by
    rw [← neg_neg a,h,neg_neg]

private theorem fix_et (x : V)
    (h : x.y1 + -x.y2 = 𝟙) (g : x.y3 = 𝟘) (f : x.y4 = 𝟘) (e : metric x x = 𝟙) :
    x = et := by
    rw [formula,g,f,zero_mul,neg_zero,add_zero,add_zero] at e
    have d : x.y1 = 𝟙 + x.y2 := by rw [← h,add_assoc,neg_add_cancel,add_zero]
    rw [d,left_distrib,mul_one,right_distrib,one_mul,add_assoc,add_assoc,add_assoc,add_neg_cancel,add_zero] at e
    have eq : omegaRealTwo * x.y2 = 𝟘 := by
        rw [omegaRealTwo_mul_eq_add]
        apply add_left_cancel (a := (𝟙 : K))
        rw [e,add_zero]
    have hz : x.y2 = 𝟘 := by rw [← omegaRealHalf_two_mul x.y2,eq,mul_zero]
    rw [hz,add_zero] at d
    exact Cliff.v4_ext d hz g f

theorem fix_three (L : Lorentz) (hr : L.run ray = ray) (hx : L.run ex = ex) (hy : L.run ey = ey)
    (z : V) : L.run z = z := by
    have aux (w : V) :
        (L.run w).y1 + -(L.run w).y2 = w.y1 + -w.y2 ∧
        (L.run w).y3 = w.y3 ∧ (L.run w).y4 = w.y4 := by
        have a := L.preserve ray w
        have b := L.preserve ex w
        have c := L.preserve ey w
        rw [hr,metric_ray,metric_ray] at a
        rw [hx,metric_ex,metric_ex] at b
        rw [hy,metric_ey,metric_ey] at c
        exact ⟨a,neg_injective b,neg_injective c⟩
    have ht : L.run et = et := by
        obtain ⟨a,b,c⟩ := aux et
        refine fix_et _ ?_ b c ?_
        · rw [a]
          change (𝟙 : K) + -𝟘 = 𝟙
          rw [neg_zero,add_zero]
        · rw [L.preserve,metric_et]
          rfl
    have e := L.preserve et z
    rw [ht,metric_et,metric_et] at e
    obtain ⟨a,b,c⟩ := aux z
    rw [e] at a
    exact Cliff.v4_ext e (neg_injective (add_left_cancel a)) b c

theorem agree_three (L R : Lorentz) (hr : L.run ray = R.run ray)
    (hx : L.run ex = R.run ex) (hy : L.run ey = R.run ey) (z : V) :
    L.run z = R.run z := by
    have aux (w : V) (hw : L.run w = R.run w) : (R.inv.comp L).run w = w := by
        change R.back (L.run w) = w
        rw [hw,R.left]
    have h := fix_three (R.inv.comp L) (aux _ hr) (aux _ hx) (aux _ hy) z
    change R.back (L.run z) = z at h
    exact R.inv.injective (h.trans (R.left z).symm)


def xy (x : V) : W := (x.y3,x.y4)
def column (L : Lorentz) : W := xy (L.run ex)
def drift (L : Lorentz) : W := ((L.run ex).y1,(L.run ey).y1)
def screenDet (L : Lorentz) : K :=
    (L.run ex).y3 * (L.run ey).y4 + -((L.run ex).y4 * (L.run ey).y3)

theorem screen_columns (L : Lorentz) (hr : L.run ray = ray) :
    r173RotationUnit (column L) ∧ screenDet L * screenDet L = 𝟙 ∧
    xy (L.run ey) = M (column L) (𝟘,screenDet L) := by
    have a (v : V) (hv : v.y1 = v.y2) : (L.run v).y1 = (L.run v).y2 := by
        apply (perp _).mp
        rw [← hr,L.preserve]
        exact (perp _).mpr hv
    have hx := a ex rfl
    have hy := a ey rfl
    have uu (v : V) (hv : v.y1 = v.y2) (h : metric v v = -𝟙) :
        r173RotationUnit (xy (L.run v)) := by
        have hg := (L.preserve v v).trans h
        rw [formula,a _ hv,add_neg_cancel,zero_add,← neg_add] at hg
        exact neg_injective hg
    have u : r173RotationUnit (column L) := uu ex rfl (metric_ex ex)
    have v := uu ey rfl (metric_ey ey)
    have e : M (J (column L)) (xy (L.run ey)) = (𝟘,screenDet L) := by
        apply Prod.ext
        · have g := L.preserve ex ey
          rw [metric_ex,formula,hx,hy,add_neg_cancel,zero_add,← neg_add] at g
          change (L.run ex).y3 * (L.run ey).y3 + -(-(L.run ex).y4 * (L.run ey).y4) = 𝟘
          rw [neg_mul,neg_neg]
          exact neg_injective g
        · change -(L.run ex).y4 * (L.run ey).y3 + (L.run ex).y3 * (L.run ey).y4 = _
          rw [neg_mul,add_comm]
          rfl
    refine ⟨u,?_,?_⟩
    · have h := r173Rotation_mul_unit _ _ (r173Rotation_inv_unit _ u) v
      rw [e] at h
      change 𝟘 * 𝟘 + screenDet L * screenDet L = 𝟙 at h
      rw [zero_mul,zero_add] at h
      exact h
    · rw [← e,← r173Rotation_mul_assoc,r173Rotation_mul_inv _ u,r173Rotation_mul_comm,
          r173Rotation_mul_one]

def parityAxis (d : K) (x : V) : V := ⟨x.y1,x.y2,x.y3,d*x.y4⟩

def parity (d : K) (hd : d*d = 𝟙) : Lorentz where
    run := parityAxis d
    add := by
        intro x y
        apply Cliff.v4_ext <;> simp only [parityAxis,Cliff.addV4,left_distrib]
    scale := by
        intro t x
        apply Cliff.v4_ext <;> simp only [parityAxis,Cliff.smulV4] <;> rw [mul_left_comm]
    preserve := by
        intro x y
        rw [formula,formula x y]
        simp only [parityAxis,mul_assoc]
        rw [mul_left_comm x.y4 d,← mul_assoc d d,hd,one_mul]
    back := parityAxis d
    left := by
        intro x
        apply Cliff.v4_ext <;> simp only [parityAxis,← mul_assoc,hd,one_mul]
    right := by
        intro x
        apply Cliff.v4_ext <;> simp only [parityAxis,← mul_assoc,hd,one_mul]

theorem parity_ray (d : K) (hd : d*d = 𝟙) : (parity d hd).run ray = ray := by
    change parityAxis d ray = _
    apply Cliff.v4_ext <;> simp only [parityAxis,ray,mul_zero]


def little (q : W) (hq : r173RotationUnit q) (d : K) (hd : d*d = 𝟙) (u : W) :=
    (turn q hq).comp ((parity d hd).comp (shear u))

theorem little_ray (q : W) (hq : r173RotationUnit q) (d : K) (hd : d*d = 𝟙) (u : W) :
    (little q hq d hd u).run ray = ray := by
    change (turn q hq).run ((parity d hd).run ((shear u).run ray)) = ray
    rw [shear_ray,parity_ray,turn_ray]

theorem little_face (q : W) (hq : r173RotationUnit q) (d : K) (hd : d*d = 𝟙) (u : W) (w x y : K) :
    (little q hq d hd u).run (face w x y) =
        face (w+(u.1*x + u.2*y)) (M q (x,d*y)).1 (M q (x,d*y)).2 := by
    change axis q (parityAxis d ((shear u).run (face w x y))) = _
    rw [shear_face]
    rfl

theorem little_decomposition (L : Lorentz) (hr : L.run ray = ray) :
    ∃ (hq : r173RotationUnit (column L)) (hd : screenDet L * screenDet L = 𝟙), ∀ z,
    L.run z = (little (column L) hq (screenDet L) hd (drift L)).run z := by
    obtain ⟨hq,hd,hcol⟩ := screen_columns L hr
    refine ⟨hq,hd,agree_three _ _ (hr.trans (little_ray _ _ _ _ _).symm) ?_ ?_⟩
    · have h : (L.run ex).y1 = (L.run ex).y2 := by
          apply (perp _).mp
          rw [← hr,L.preserve]
          exact (perp _).mpr rfl
      conv => rhs; rw [ex,little_face,mul_one,mul_zero,add_zero,zero_add,mul_zero]
      rw [show M (column L) (𝟙,𝟘) = column L from r173Rotation_mul_one _]
      exact Cliff.v4_ext rfl h.symm rfl rfl
    · have h : (L.run ey).y1 = (L.run ey).y2 := by
          apply (perp _).mp
          rw [← hr,L.preserve]
          exact (perp _).mpr rfl
      conv => rhs; rw [ey,little_face,mul_zero,mul_one,zero_add,zero_add,mul_one]
      rw [← hcol]
      exact Cliff.v4_ext rfl h.symm rfl rfl

theorem little_action (L : Lorentz) (hr : L.run ray = ray) (a : W) :
    move L ray ray hr (point a) = point (M (column L) (a.1,screenDet L * a.2)) := by
    obtain ⟨hq,hd,h⟩ := little_decomposition L hr
    rw [← point_read (move L ray ray hr (point a))]
    apply congrArg point
    change xy (L.run (face 𝟘 a.1 a.2)) = _
    rw [h,little_face]
    rfl

theorem little_oriented (L : Lorentz) (hr : L.run ray = ray) (hd : screenDet L = 𝟙) (a : W) :
    move L ray ray hr (point a) = point (M (column L) a) := by
    rw [little_action,hd,one_mul]


theorem shear_sum (u v : W) (x : V) :
    (shear u).run ((shear v).run x) = (shear (u.1+v.1,u.2+v.2)).run x := by
    refine agree_three ((shear u).comp (shear v)) (shear (u.1+v.1,u.2+v.2)) ?_ ?_ ?_ x
    · change (shear u).run ((shear v).run ray) = _
      rw [shear_ray,shear_ray,shear_ray]
    · change (shear u).run ((shear v).run ex) = _
      rw [ex,shear_face,shear_face,shear_face]
      simp only [mul_zero,mul_one,add_zero,zero_add]
      rw [add_comm]
    · change (shear u).run ((shear v).run ey) = _
      rw [ey,shear_face,shear_face,shear_face]
      simp only [mul_zero,mul_one,zero_add]
      rw [add_comm]

theorem shear_faithful (u v : W) (h : ∀ x, (shear u).run x = (shear v).run x) :
    u = v := by
    have e := congrArg (fun w : V => w.y1) (h ex)
    have f := congrArg (fun w : V => w.y1) (h ey)
    rw [ex,shear_face,shear_face] at e
    rw [ey,shear_face,shear_face] at f
    simp only [face,mul_zero,mul_one,add_zero,zero_add] at e f
    exact Prod.ext e f

theorem shear_kernel (L : Lorentz) (hr : L.run ray = ray) :
    (∀ x, move L ray ray hr x = x) ↔ ∃ u : W, ∀ z, L.run z = (shear u).run z := by
    constructor
    · intro h
      refine ⟨drift L,agree_three _ _ (hr.trans (shear_ray _).symm) ?_ ?_⟩
      · have g := congrArg read (h (point (𝟙,𝟘)))
        change xy (L.run ex) = (𝟙,𝟘) at g
        have m : (L.run ex).y1 = (L.run ex).y2 := by
            apply (perp _).mp
            rw [← hr,L.preserve]
            exact (perp _).mpr rfl
        conv => rhs; rw [ex,shear_face,mul_one,mul_zero,add_zero,zero_add]
        exact Cliff.v4_ext rfl m.symm (congrArg Prod.fst g) (congrArg Prod.snd g)
      · have g := congrArg read (h (point (𝟘,𝟙)))
        change xy (L.run ey) = (𝟘,𝟙) at g
        have m : (L.run ey).y1 = (L.run ey).y2 := by
            apply (perp _).mp
            rw [← hr,L.preserve]
            exact (perp _).mpr rfl
        conv => rhs; rw [ey,shear_face,mul_zero,mul_one,zero_add,zero_add]
        exact Cliff.v4_ext rfl m.symm (congrArg Prod.fst g) (congrArg Prod.snd g)
    · rintro ⟨u,h⟩ x
      refine Eq.trans ?_ (shear_trivial u x)
      induction x using Quot.ind with
      | mk a =>
          apply congrArg (put ray)
          apply Subtype.ext
          exact h a.val

theorem stabilizer_comp (L R : Lorentz) (hl : L.run ray = ray) (hr : R.run ray = ray) :
    (L.comp R).run ray = ray := by
    change L.run (R.run ray) = _
    rw [hr,hl]

theorem oriented_column_comp (L R : Lorentz) (hl : L.run ray = ray) (hr : R.run ray = ray)
    (dl : screenDet L = 𝟙) :
    column (L.comp R) = M (column L) (column R) := by
    change read (move (L.comp R) ray ray (stabilizer_comp L R hl hr) (point (𝟙,𝟘))) = _
    rw [move_comp_ray _ _ hl hr,← point_read (move R ray ray hr (point (𝟙,𝟘))),
        little_oriented _ _ dl,read_point]
    rfl


def orientArea (a b : W) : K := a.1*b.2 + -(a.2*b.1)

theorem area_turn (q : W) (h : r173RotationUnit q) (a b : W) :
    orientArea (M q a) (M q b) = orientArea a b := by
    have d := r173Rotation_dot_identity q.1 q.2 a.1 a.2 b.2 (-b.1)
    change q.1*q.1 + q.2*q.2 = 𝟙 at h
    rw [h,one_mul,mul_neg,neg_neg,mul_neg,mul_neg,add_comm (q.1*b.2)] at d
    unfold orientArea r173RotationMul
    dsimp only
    rw [← mul_neg (q.2*a.1+q.1*a.2),neg_add,neg_neg,add_comm (-(q.1*b.1))]
    exact d

theorem area_parity (d : K) (a b : W) :
    orientArea (a.1,d*a.2) (b.1,d*b.2) = d * orientArea a b := by
    unfold orientArea
    dsimp only
    rw [left_distrib,mul_neg,mul_left_comm a.1 d,mul_assoc d]

theorem little_xy (L : Lorentz) (hr : L.run ray = ray) (a : V) (ha : a.y1 = a.y2) :
    xy (L.run a) = M (column L) (a.y3,screenDet L * a.y4) := by
    obtain ⟨hq,hd,h⟩ := little_decomposition L hr
    have hf : a = face a.y1 a.y3 a.y4 := Cliff.v4_ext rfl ha.symm rfl rfl
    conv => lhs; rw [h,hf,little_face]
    rfl

theorem screenDet_comp (L R : Lorentz) (hl : L.run ray = ray) (hr : R.run ray = ray) :
    screenDet (L.comp R) = screenDet L * screenDet R := by
    have f (v : V) (hv : v.y1 = v.y2) : (R.run v).y1 = (R.run v).y2 := by
        apply (perp _).mp
        rw [← hr,R.preserve]
        exact (perp _).mpr hv
    change orientArea (xy (L.run (R.run ex))) (xy (L.run (R.run ey))) = _
    rw [little_xy L hl _ (f ex rfl),little_xy L hl _ (f ey rfl),area_turn _ (screen_columns L hl).1]
    exact area_parity _ (xy (R.run ex)) (xy (R.run ey))


def frameChange (L D E : Lorentz) : Lorentz := E.inv.comp (L.comp D)

theorem frameChange_ray (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray) :
    (frameChange L D E).run ray = ray := by
    change E.back (L.run (D.run ray)) = _
    rw [h,E.left]

theorem frameChange_screen (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray) (a : W) :
    unmap E ray (move L (D.run ray) (E.run ray) h (map D ray (point a))) =
    point (M (column (frameChange L D E)) (a.1,screenDet (frameChange L D E)*a.2)) :=
    little_action (frameChange L D E) (frameChange_ray L D E h) a

theorem frameChange_degrees (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray) :
    r173RotationUnit (column (frameChange L D E)) ∧
        screenDet (frameChange L D E) * screenDet (frameChange L D E) = 𝟙 :=
    ⟨(screen_columns _ (frameChange_ray L D E h)).1,
        (screen_columns _ (frameChange_ray L D E h)).2.1⟩

theorem frameChange_oriented (L D E : Lorentz) (h : L.run (D.run ray) = E.run ray)
    (hd : screenDet (frameChange L D E) = 𝟙) (a : W) :
    move L (D.run ray) (E.run ray) h (map D ray (point a)) =
    map E ray (point (M (column (frameChange L D E)) a)) := by
    have d := frameChange_screen L D E h a
    rw [hd,one_mul] at d
    rw [← d,map_unmap]

theorem frameChange_chain (L R D E F : Lorentz) (x : V) :
    (frameChange (L.comp R) D F).run x =
    ((frameChange L E F).comp (frameChange R D E)).run x := by
    change F.back (L.run (R.run (D.run x))) = F.back (L.run (E.run (E.back (R.run (D.run x)))))
    rw [E.right]

theorem frameChange_det_chain (L R D E F : Lorentz)
    (hl : L.run (E.run ray) = F.run ray) (hr : R.run (D.run ray) = E.run ray) :
    screenDet (frameChange (L.comp R) D F) =
        screenDet (frameChange L E F) * screenDet (frameChange R D E) := by
    rw [← screenDet_comp _ _ (frameChange_ray _ _ _ hl) (frameChange_ray _ _ _ hr)]
    unfold screenDet
    rw [frameChange_chain L R D E F ex,frameChange_chain L R D E F ey]

theorem frameChange_cocycle (L R D E F : Lorentz)
    (hl : L.run (E.run ray) = F.run ray) (hr : R.run (D.run ray) = E.run ray)
    (dl : screenDet (frameChange L E F) = 𝟙) :
    column (frameChange (L.comp R) D F) =
        M (column (frameChange L E F)) (column (frameChange R D E)) := by
    rw [← oriented_column_comp _ _ (frameChange_ray _ _ _ hl) (frameChange_ray _ _ _ hr) dl]
    unfold column
    rw [frameChange_chain L R D E F ex]


def relabel (D E : Lorentz) : Lorentz := E.inv.comp D

theorem relabel_ray (D E : Lorentz) (h : D.run ray = E.run ray) :
    (relabel D E).run ray = ray := by
    change E.back (D.run ray) = _
    rw [h,E.left]

theorem closed_conjugate (L D E : Lorentz) (x : V) :
    ((relabel D E).comp (frameChange L D D)).run x =
    ((frameChange L E E).comp (relabel D E)).run x := by
    change E.back (D.run (D.back (L.run (D.run x)))) =
        E.back (L.run (E.run (E.back (D.run x))))
    rw [D.right,E.right]

theorem closed_choice (L D E : Lorentz) (h : D.run ray = E.run ray)
    (hL : L.run (D.run ray) = D.run ray) (ho : screenDet (frameChange L D D) = 𝟙) :
    screenDet (frameChange L E E) = 𝟙 ∧
    column (frameChange L E E) =
        ((column (frameChange L D D)).1,screenDet (relabel D E) * (column (frameChange L D D)).2) := by
    have d := frameChange_ray L D D hL
    have e := frameChange_ray L E E (by rw [← h,hL])
    have g := relabel_ray D E h
    obtain ⟨hg,hu,_⟩ := screen_columns _ g
    have a : screenDet ((relabel D E).comp (frameChange L D D)) =
             screenDet ((frameChange L E E).comp (relabel D E)) := by
        unfold screenDet
        rw [closed_conjugate L D E ex,closed_conjugate L D E ey]
    rw [screenDet_comp _ _ g d,screenDet_comp _ _ e g,ho,mul_one] at a
    have he : screenDet (frameChange L E E) = 𝟙 := by
        have h₀ := congrArg (fun z => z * screenDet (relabel D E)) a
        rw [mul_assoc,hu,mul_one] at h₀
        exact h₀.symm
    refine ⟨he,?_⟩
    have b : column ((frameChange L E E).comp (relabel D E)) =
            column ((relabel D E).comp (frameChange L D D)) := congrArg xy (closed_conjugate L D E ex).symm
    rw [oriented_column_comp _ _ e g he] at b
    have r := little_xy _ g ((frameChange L D D).run ex) (by
        apply (perp _).mp
        rw [← d,Lorentz.preserve]
        exact (perp _).mpr rfl)
    have w := b.trans (r.trans (r173Rotation_mul_comm _ _))
    have y := congrArg (fun z => M z (J (column (relabel D E)))) w
    rw [r173Rotation_mul_assoc,r173Rotation_mul_assoc _ (column (relabel D E)),
        r173Rotation_mul_inv _ hg,r173Rotation_mul_one,r173Rotation_mul_one] at y
    exact y

theorem closed_choice_positive (L D E : Lorentz) (h : D.run ray = E.run ray)
    (hL : L.run (D.run ray) = D.run ray) (ho : screenDet (frameChange L D D) = 𝟙)
    (hp : screenDet (relabel D E) = 𝟙) :
    column (frameChange L E E) = column (frameChange L D D) := by
    rw [(closed_choice L D E h hL ho).2,hp,one_mul]

theorem closed_choice_negative (L D E : Lorentz) (h : D.run ray = E.run ray)
    (hL : L.run (D.run ray) = D.run ray) (ho : screenDet (frameChange L D D) = 𝟙)
    (hp : screenDet (relabel D E) = -𝟙) :
    column (frameChange L E E) = J (column (frameChange L D D)) := by
    rw [(closed_choice L D E h hL ho).2,hp,neg_mul,one_mul]
    rfl

end CNNA.NullScreen
