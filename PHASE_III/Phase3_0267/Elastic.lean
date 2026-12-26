import Phase3_0267.RelativeClock

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.Rootless.ResponseCone
open CNNA.ModeClock
namespace CNNA.Elastic
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => NullPair

def future (x : N) : Prop := 𝟘 < x.1 ∧ 𝟘 < x.2
def massSq (x : N) : F := x.1*x.2
def total (x y : N) : N := (x.1+y.1, x.2+y.2)
def ep (e p : F) : N := (e+p,e+ -p)
def energy2 (x : N) : F := x.1+x.2
def momentum2 (x : N) : F := x.1+ -x.2
def allowed (x y z w : N) : Prop :=
    total z w = total x y ∧ massSq z = massSq x ∧ massSq w = massSq y
def fitted (t : N) (g : Boost) : Prop := g.u*t.2 = t.1 ∧ g.v*t.1 = t.2
def reflect (g : Boost) (x : N) : N := boost g (x.2,x.1)
def scaled (t x : N) : N := (t.2*x.1,t.1*x.2)
def reversed (x : N) : N := (x.2,x.1)

theorem sum_pos {a b : F} (ha : 𝟘 < a) (hb : 𝟘 < b) : 𝟘 < a+b := by
    have h := TreeR.add_lt_add_right b ha
    rw [zero_add] at h
    exact TreeR.lt_trans hb h

theorem future_total {x y : N} (hx : future x) (hy : future y) : future (total x y) :=
    ⟨sum_pos hx.1 hy.1,sum_pos hx.2 hy.2⟩

theorem fit_exists {t : N} (ht : future t) : ∃ g : Boost, fitted t g := by
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (x := t.1) (Or.inr ht.1)
    obtain ⟨j,hj⟩ := TreeR.exists_inv_of_apart (x := t.2) (Or.inr ht.2)
    have pi : 𝟘 < i := c109_pos_of_mul_pos ht.1 (by rw [mul_comm,hi]; exact TreeR.zero_lt_one)
    have pj : 𝟘 < j := c109_pos_of_mul_pos ht.2 (by rw [mul_comm,hj]; exact TreeR.zero_lt_one)
    have h : t.1*j*(t.2*i) = 𝟙 := by
        rw [mul_comm t.2,mul_mul_mul_comm,mul_comm j,hj,hi,mul_one]
    refine ⟨⟨t.1*j,t.2*i,TreeR.mul_pos ht.1 pj,TreeR.mul_pos ht.2 pi,h⟩,?_,?_⟩
    · change t.1*j*t.2 = _
      rw [mul_assoc,mul_comm j,hj,mul_one]
    · change t.2*i*t.1 = _
      rw [mul_assoc,mul_comm i,hi,mul_one]

theorem reflect_twice (g : Boost) (x : N) : reflect g (reflect g x) = x := by
    apply Prod.ext
    · change g.u*(g.v*x.1) = _
      rw [← mul_assoc,g.unit,one_mul]
    · change g.v*(g.u*x.2) = _
      rw [← mul_assoc,mul_comm g.v,g.unit,one_mul]

theorem reflect_future (g : Boost) {x : N} (hx : future x) : future (reflect g x) :=
    ⟨TreeR.mul_pos g.up hx.2,TreeR.mul_pos g.vp hx.1⟩

theorem reflect_mass (g : Boost) (x : N) : massSq (reflect g x) = massSq x := by
    change g.u*x.2*(g.v*x.1) = x.1*x.2
    rw [mul_mul_mul_comm,g.unit,one_mul,mul_comm]

theorem reflect_allowed {x y : N} {g : Boost} (hg : fitted (total x y) g) :
        allowed x y (reflect g x) (reflect g y) := by
    refine ⟨?_,reflect_mass g x,reflect_mass g y⟩
    apply Prod.ext
    · change g.u*x.2+g.u*y.2 = _
      rw [← left_distrib]
      exact hg.1
    · change g.v*x.1+g.v*y.1 = _
      rw [← left_distrib]
      exact hg.2

theorem free_allowed (x y : N) : allowed x y x y := ⟨rfl,rfl,rfl⟩

theorem reflect_scaled {t : N} {g : Boost} (hg : fitted t g) (x : N) :
        scaled t (reflect g x) = reversed (scaled t x) := by
    apply Prod.ext
    · change t.2*(g.u*x.2) = t.1*x.2
      rw [← mul_assoc,mul_comm t.2,hg.1]
    · change t.1*(g.v*x.1) = t.2*x.1
      rw [← mul_assoc,mul_comm t.1,hg.2]

theorem scaled_injective {t x z : N} (ht : future t) (h : scaled t z = scaled t x) :
        z = x := by
    apply Prod.ext
    · exact TreeR.mul_left_cancel_of_apart (Or.inr ht.2) (congrArg Prod.fst h)
    · exact TreeR.mul_left_cancel_of_apart (Or.inr ht.1) (congrArg Prod.snd h)

theorem scaled_sum (x y : N) :
        energy2 (scaled (total x y) x) + massSq y = massSq (total x y) + massSq x := by
    let A := PE.var o
    let B := PE.var (s o)
    let U := PE.var (s (s o))
    let V := PE.var (s (s (s o)))
    exact polyCheck_sound (lookup [x.1,x.2,y.1,y.2]) (show polyCheck
        ((B+V)*A+(A+U)*B+U*V) ((A+U)*(B+V)+A*B) = true from by decide +kernel)

theorem scaled_product (t x : N) : massSq (scaled t x) = massSq t*massSq x := by
    change t.2*x.1*(t.1*x.2) = t.1*t.2*(x.1*x.2)
    rw [mul_mul_mul_comm,mul_comm t.2]

theorem scaled_data {x y z w : N} (h : allowed x y z w) :
        energy2 (scaled (total x y) z) = energy2 (scaled (total x y) x) ∧
        massSq (scaled (total x y) z) = massSq (scaled (total x y) x) := by
    constructor
    · have hzw := scaled_sum z w
      rw [h.1,h.2.1,h.2.2,← scaled_sum x y] at hzw
      exact add_right_cancel hzw
    · rw [scaled_product,scaled_product,h.2.1]

theorem factor {x z : N} (hs : energy2 z = energy2 x) (hp : massSq z = massSq x) :
        (z.1+ -x.1)*(z.1+ -x.2) = 𝟘 := by
    have eq : (z.1+ -x.1)*(z.1+ -x.2) = z.1*z.1+ -(z.1*energy2 x)+massSq x := by
        let X := PE.var o
        let Y := PE.var (s o)
        let Z := PE.var (s (s o))
        exact polyCheck_sound (lookup [x.1,x.2,z.1]) (show polyCheck
            ((Z+ -X)*(Z+ -Y)) (Z*Z+ -(Z*(X+Y))+X*Y) = true from by decide +kernel)
    rw [eq,← hs,← hp,energy2,massSq,left_distrib,neg_add,← add_assoc,add_neg_cancel,
        zero_add,neg_add_cancel]

theorem sum_zero {a b : F} (h : a+ -b = 𝟘) : a = b :=
    add_right_cancel (h.trans (add_neg_cancel b).symm)

theorem independent {x z : N} (hs : energy2 z = energy2 x) (hp : massSq z = massSq x)
        (hn : z ≠ x) : z = reversed x := by
    have ha : z.1+ -x.1 ≠ 𝟘 := by
        intro he
        have h1 := sum_zero he
        unfold energy2 at hs
        rw [h1] at hs
        exact hn (Prod.ext h1 (add_left_cancel hs))
    have h2 := sum_zero (TreeR.eq_zero_of_mul_eq_zero_of_ne ha (factor hs hp))
    unfold energy2 at hs
    rw [h2,add_comm x.1] at hs
    exact Prod.ext h2 (add_left_cancel hs)

theorem uniquely_reflected {x y z w : N} {g : Boost}
        (ht : future (total x y)) (hg : fitted (total x y) g)
        (h : allowed x y z w) (hn : z ≠ x) : z = reflect g x ∧ w = reflect g y := by
    have d := scaled_data h
    have e := independent d.1 d.2 (fun hc => hn (scaled_injective ht hc))
    rw [← reflect_scaled hg x] at e
    have hz := scaled_injective ht e
    have kt := h.1.trans (reflect_allowed hg).1.symm
    rw [hz] at kt
    exact ⟨hz,Prod.ext (add_left_cancel (congrArg Prod.fst kt))
        (add_left_cancel (congrArg Prod.snd kt))⟩


theorem total_cancel {x y z w : N} (h : total z w = total x y) (hz : z = x) : w = y := by
    rw [hz] at h
    exact Prod.ext (add_left_cancel (congrArg Prod.fst h))
        (add_left_cancel (congrArg Prod.snd h))

theorem first_eq {x z : N} (hs : energy2 z = energy2 x) (h : z.1 = x.1) : z = x := by
    unfold energy2 at hs
    rw [h] at hs
    exact Prod.ext h (add_left_cancel hs)

theorem alternatives {x y z w : N} {g : Boost}
        (ht : future (total x y)) (hg : fitted (total x y) g)
        (h : allowed x y z w)
        (hsep : RApart (scaled (total x y) x).1 (scaled (total x y) x).2) :
        (z = x ∧ w = y) ∨ (z = reflect g x ∧ w = reflect g y) := by
    rcases TreeR.apart_cotrans (scaled (total x y) z).1 hsep with ha | hb
    · right
      exact uniquely_reflected ht hg h (fun hz => TreeR.ne_of_apart ha (by rw [hz]))
    · left
      have hb' : (scaled (total x y) z).1+ -(scaled (total x y) x).2 ≠ 𝟘 :=
          fun hu => TreeR.ne_of_apart hb (sum_zero hu)
      have hd := scaled_data h
      have he := factor hd.1 hd.2
      rw [mul_comm] at he
      have hz := scaled_injective ht (first_eq hd.1
          (sum_zero (TreeR.eq_zero_of_mul_eq_zero_of_ne hb' he)))
      exact ⟨hz,total_cancel h.1 hz⟩

theorem comoving {x y z w : N} (ht : future (total x y)) (h : allowed x y z w)
        (hco : (scaled (total x y) x).1 = (scaled (total x y) x).2) :
        z = x ∧ w = y := by
    have d := scaled_data h
    have he := factor d.1 d.2
    rw [hco] at he
    have hz : (scaled (total x y) z).1 = (scaled (total x y) x).1 := by
        apply TreeR.eq_of_not_apart
        intro hn
        rw [hco] at hn
        have hne : (scaled (total x y) z).1+ -(scaled (total x y) x).2 ≠ 𝟘 :=
            fun hu => TreeR.ne_of_apart hn (sum_zero hu)
        exact hne (TreeR.eq_zero_of_mul_eq_zero_of_ne hne he)
    have hx := scaled_injective ht (first_eq d.1 hz)
    exact ⟨hx,total_cancel h.1 hx⟩

def approaching (x y : N) : Prop :=
    (scaled (total x y) x).2 < (scaled (total x y) x).1

def noncrossing (x y : N) : Prop :=
    (scaled (total x y) x).1 ≤ (scaled (total x y) x).2

theorem leaves {x y : N} {g : Boost} (hg : fitted (total x y) g) (h : approaching x y) :
        noncrossing (reflect g x) (reflect g y) := by
    unfold noncrossing
    rw [(reflect_allowed hg).1,reflect_scaled hg]
    exact TreeR.le_of_lt h

theorem hard_contact {x y z w : N} {g : Boost}
        (ht : future (total x y)) (hg : fitted (total x y) g) (hi : approaching x y) :
        (allowed x y z w ∧ noncrossing z w) ↔ (z = reflect g x ∧ w = reflect g y) := by
    constructor
    · rintro ⟨h,ho⟩
      apply uniquely_reflected ht hg h
      intro hz
      rw [total_cancel h.1 hz,hz] at ho
      exact TreeR.not_lt_of_le ho hi
    · rintro ⟨rfl,rfl⟩
      exact ⟨reflect_allowed hg,leaves hg hi⟩

theorem scaled_covariant (g : Boost) (t x : N) :
        scaled (boost g t) (boost g x) = scaled t x := by
    apply Prod.ext
    · change g.v*t.2*(g.u*x.1) = t.2*x.1
      rw [mul_mul_mul_comm,mul_comm g.v,g.unit,one_mul]
    · change g.u*t.1*(g.v*x.2) = t.1*x.2
      rw [mul_mul_mul_comm,g.unit,one_mul]

theorem total_boost (g : Boost) (x y : N) :
        total (boost g x) (boost g y) = boost g (total x y) := by
    apply Prod.ext
    · exact (left_distrib g.u x.1 y.1).symm
    · exact (left_distrib g.v x.2 y.2).symm

theorem future_boost (g : Boost) {x : N} (hx : future x) : future (boost g x) :=
    ⟨TreeR.mul_pos g.up hx.1,TreeR.mul_pos g.vp hx.2⟩

theorem reflect_covariant {x y : N} {g k : Boost} (b : Boost)
        (ht : future (total x y)) (hg : fitted (total x y) g)
        (hk : fitted (total (boost b x) (boost b y)) k) :
        boost b (reflect g x) = reflect k (boost b x) := by
    rw [total_boost] at hk
    apply scaled_injective (future_boost b ht)
    rw [scaled_covariant,reflect_scaled hg,reflect_scaled hk,scaled_covariant]

theorem contact_covariant (g : Boost) (x y : N) :
        approaching (boost g x) (boost g y) ↔ approaching x y := by
    unfold approaching
    rw [total_boost,scaled_covariant]


local notation "D" => r173RotationNorm
local notation "M" => r173RotationMul
local notation "I" => r173RotationInv
local notation "S" => r179ComplexScale
local notation "rt" => r84C_sqrtR

def mix (z r : C) : C := M z (I r)
def directions (r l : C) : N := (D r,D l)
def charges (r l : C) : N := (r.1*r.1,l.1*l.1)
def other (r l : C) : N := (r.2*r.2,l.2*l.2)
def normalizes (r l z : C) : Prop := S (rt (D r * D l)) z = M r l

theorem charges_total (r l : C) : total (charges r l) (other r l) = directions r l := rfl

theorem norm_scale (a : F) (z : C) : D (S a z) = a*a*D z := by
    change a*z.1*(a*z.1)+a*z.2*(a*z.2) = a*a*(z.1*z.1+z.2*z.2)
    rw [mul_mul_mul_comm a z.1 a,mul_mul_mul_comm a z.2 a,left_distrib]

theorem root_pos {a : F} (h : 𝟘 < a) : 𝟘 < rt a := by
    have hh := r84C_sqrtR_nonneg a
    apply RelativeClock.positive_pair _ _ hh hh
    rw [r84C_sqrtR_square _ (TreeR.le_of_lt h)]
    exact h

theorem scale_cancel {a : F} {x y : C} (ha : 𝟘 < a) (h : S a x = S a y) : x = y := by
    apply Prod.ext
    · exact TreeR.mul_left_cancel_of_apart (Or.inr ha) (congrArg Prod.fst h)
    · exact TreeR.mul_left_cancel_of_apart (Or.inr ha) (congrArg Prod.snd h)

theorem scatter_unique {r l z w : C} (h : future (directions r l))
        (hz : normalizes r l z) (hw : normalizes r l w) : z = w :=
    scale_cancel (root_pos (TreeR.mul_pos h.1 h.2)) (Eq.trans hz (Eq.symm hw))

theorem scatter_unit {r l z : C} (h : future (directions r l)) (hn : normalizes r l z) :
        r173RotationUnit z := by
    have hp : 𝟘 < D r * D l := TreeR.mul_pos h.1 h.2
    have hq := congrArg D hn
    rw [norm_scale,r84C_sqrtR_square _ (TreeR.le_of_lt hp),r173Rotation_norm_mul] at hq
    exact TreeR.mul_left_cancel_of_apart (Or.inr hp) (hq.trans (mul_one _).symm)

theorem scatter_exists {r l : C} (h : future (directions r l)) :
        ∃ z : C, r173RotationUnit z ∧ normalizes r l z := by
    have hp : 𝟘 < D r * D l := TreeR.mul_pos h.1 h.2
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr (root_pos hp))
    have hz : normalizes r l (S i (M r l)) := by
        unfold normalizes r179ComplexScale
        dsimp only
        rw [← mul_assoc,← mul_assoc,hi,one_mul,one_mul]
    exact ⟨_,scatter_unit h hz,hz⟩

theorem mix_involution (z : C) (hz : r173RotationUnit z) (r : C) :
        mix z (mix z r) = r := by
    have h : I (mix z r) = M (I z) r := by
        unfold mix r173RotationInv r173RotationMul
        dsimp only
        simp only [neg_add,neg_mul,mul_neg,neg_neg]
    change M z (I (mix z r)) = r
    rw [h,r173Rotation_mul_comm (I z),← r173Rotation_mul_assoc,
        r173Rotation_mul_comm _ (I z), JointStep.cancel_back z hz]

theorem mix_norm (z : C) (hz : r173RotationUnit z) (r : C) :
        D (mix z r) = D r := by
    change D z = 𝟙 at hz
    rw [mix,r173Rotation_norm_mul,hz,one_mul]
    change r.1*r.1+ -r.2*(-r.2) = _
    rw [r67C_id7]
    rfl


theorem scale_mul (a : F) (x y : C) : S a (M x y) = M (S a x) y := by
    unfold r179ComplexScale r173RotationMul
    dsimp only
    rw [left_distrib,mul_neg,left_distrib]
    simp only [mul_assoc]

theorem scale_pair (a b : F) (x y : C) : M (S a x) (S b y) = S (a*b) (M x y) := by
    rw [← scale_mul,r173Rotation_mul_comm x,← scale_mul,r173Rotation_mul_comm y]
    unfold r179ComplexScale
    dsimp only
    rw [mul_assoc,mul_assoc]

theorem scatter_image {r l z : C} (hn : normalizes r l z) :
        S (rt (D r * D l)) (mix z r) = S (D r) l ∧
        S (rt (D r * D l)) (mix z l) = S (D l) r := by
    have self (x : C) : M x (I x) = (D x,𝟘) := by
        unfold r173RotationInv r173RotationNorm r173RotationMul
        dsimp only
        rw [mul_neg,neg_neg,mul_neg,mul_comm x.2 x.1,add_neg_cancel]
    have data (x y : C) : M (D x,𝟘) y = S (D x) y := by
        unfold r173RotationMul r179ComplexScale
        dsimp only
        rw [zero_mul,neg_zero,add_zero,zero_mul,zero_add]
    unfold normalizes at hn
    constructor
    · rw [mix,scale_mul,hn,r173Rotation_mul_comm r l,r173Rotation_mul_assoc,
          self,r173Rotation_mul_comm,data]
    · rw [mix,scale_mul,hn,r173Rotation_mul_assoc,self,r173Rotation_mul_comm,data]

theorem scatter_stable {r l z : C} (h : future (directions r l)) (hn : normalizes r l z) :
        normalizes (mix z r) (mix z l) z := by
    have hu := scatter_unit h hn
    have hp : 𝟘 < D r * D l := TreeR.mul_pos h.1 h.2
    unfold normalizes
    rw [mix_norm z hu,mix_norm z hu,show S _ z = M r l from hn]
    apply scale_cancel hp
    have him := scatter_image hn
    have he : M (S (rt (D r * D l)) (mix z r)) (S (rt (D r * D l)) (mix z l)) =
            M (S (D r) l) (S (D l) r) := by rw [him.1,him.2]
    rw [scale_pair,scale_pair,r84C_sqrtR_square _ (TreeR.le_of_lt hp),r173Rotation_mul_comm l r] at he
    exact he.symm


theorem one_square {a b x y : F} (ha : 𝟘 < a) (hb : 𝟘 < b)
        (he : rt (a*b)*x = a*y) : b*(x*x) = a*(y*y) := by
    have hh := congrArg (fun w : F => w*w) he
    rw [mul_mul_mul_comm,mul_mul_mul_comm a y a,
        r84C_sqrtR_square _ (TreeR.le_of_lt (TreeR.mul_pos ha hb)),mul_assoc a b,
        mul_assoc a a] at hh
    exact TreeR.mul_left_cancel_of_apart (Or.inr ha) hh

theorem charges_after {r l z : C} {g : Boost}
        (h : future (directions r l)) (hn : normalizes r l z)
        (hg : fitted (directions r l) g) :
        charges (mix z r) (mix z l) = reflect g (charges r l) ∧
        other (mix z r) (mix z l) = reflect g (other r l) := by
    have hi := scatter_image hn
    have hi' := hi.2
    rw [mul_comm (D r)] at hi'
    constructor
    · apply scaled_injective h
      rw [reflect_scaled hg]
      exact Prod.ext (one_square h.1 h.2 (congrArg Prod.fst hi.1))
          (one_square h.2 h.1 (congrArg Prod.fst hi'))
    · apply scaled_injective h
      rw [reflect_scaled hg]
      exact Prod.ext (one_square h.1 h.2 (congrArg Prod.snd hi.1))
          (one_square h.2 h.1 (congrArg Prod.snd hi'))

theorem scatter_allowed {r l z : C} (h : future (directions r l)) (hn : normalizes r l z) :
        allowed (charges r l) (other r l) (charges (mix z r) (mix z l)) (other (mix z r) (mix z l)) := by
    obtain ⟨g,hg⟩ := fit_exists h
    have eq := charges_after h hn hg
    rw [eq.1,eq.2]
    exact reflect_allowed hg

theorem contact_output {r l z : C} (h : future (directions r l)) (hn : normalizes r l z)
        (hi : approaching (charges r l) (other r l)) (a b : N) :
        (allowed (charges r l) (other r l) a b ∧ noncrossing a b) ↔
        (a = charges (mix z r) (mix z l) ∧ b = other (mix z r) (mix z l)) := by
    obtain ⟨g,hg⟩ := fit_exists h
    have eq := charges_after h hn hg
    rw [eq.1,eq.2]
    exact hard_contact h hg hi

theorem clock_products {r l z : C} (h : future (directions r l)) (hn : normalizes r l z) :
        (mix z r).1*(mix z l).1 = r.1*l.1 ∧ (mix z r).2*(mix z l).2 = r.2*l.2 := by
    have hi := scatter_image hn
    have hp : 𝟘 < D r * D l := TreeR.mul_pos h.1 h.2
    have keep {a b c d : F} (ha : rt (D r*D l)*c = D r*b)
            (hb : rt (D r*D l)*d = D l*a) : c*d = a*b := by
        apply TreeR.mul_left_cancel_of_apart (Or.inr hp)
        calc
            _ = rt (D r*D l)*c*(rt (D r*D l)*d) := by
                rw [mul_mul_mul_comm (rt _) c (rt _),r84C_sqrtR_square _ (TreeR.le_of_lt hp)]
            _ = _ := by rw [ha,hb,mul_mul_mul_comm,mul_comm b a]
    exact ⟨keep (congrArg Prod.fst hi.1) (congrArg Prod.fst hi.2),
        keep (congrArg Prod.snd hi.1) (congrArg Prod.snd hi.2)⟩


def tag (r l : C) : C := (r.1,l.1)
def mate (r l : C) : C := (r.2,l.2)

theorem spinor (x : C) : eigen (current x) (compareRate x) (D x) x := by
    let A := PE.var o
    let B := PE.var (s o)
    let P := A*A+ -(B*B)
    let H := A*B+A*B
    let E := A*A+B*B
    apply Prod.ext
    · exact polyCheck_sound (lookup [x.1,x.2]) (show polyCheck
        (P*A+H*B) (E*A) = true from by decide +kernel)
    · exact polyCheck_sound (lookup [x.1,x.2]) (show polyCheck
        (H*A+ -(P*B)) (E*B) = true from by decide +kernel)

theorem tag_shell (x : C) : shell (current x) (compareRate x) (D x) :=
    (quadratures x).symm

theorem keep_clocks {r l z : C} (h : future (directions r l)) (hn : normalizes r l z) :
        compareRate (tag (mix z r) (mix z l)) = compareRate (tag r l) ∧
        compareRate (mate (mix z r) (mix z l)) = compareRate (mate r l) := by
    have hh := clock_products h hn
    simp only [compareRate,tag,mate,hh.1,hh.2,and_self]

def changeOf (f : N → F) (x z : N) : F := f z + -(f x)

theorem work_balance {x y z w : N} (h : allowed x y z w) :
        changeOf energy2 x z = changeOf energy2 w y ∧
        changeOf momentum2 x z = changeOf momentum2 w y := by
    have aux (a b c d : F) (he : a+b = c+d) : a+ -c = d+ -b := by
        apply add_right_cancel (c := c+b)
        rw [← add_assoc,add_assoc a,neg_add_cancel,add_zero,add_comm c b,← add_assoc,
            add_assoc d,neg_add_cancel,add_zero,add_comm d c,he]
    have hed (a b : N) : energy2 (total a b) = energy2 a + energy2 b :=
        add_add_add_comm a.1 b.1 a.2 b.2
    have hpd (a b : N) : momentum2 (total a b) = momentum2 a + momentum2 b := by
        change a.1+b.1+ -(a.2+b.2) = _
        rw [neg_add,add_add_add_comm]
        rfl
    constructor
    · exact aux _ _ _ _ (by rw [← hed,← hed,h.1])
    · exact aux _ _ _ _ (by rw [← hpd,← hpd,h.1])

theorem scaled_cost {t : N} {g : Boost} (hg : fitted t g) (a : F) :
        massSq t * changeOf energy2 (a,a) (reflect g (a,a)) =
        a * (t.1+ -t.2) * (t.1+ -t.2) := by
    have left : t.1*t.2*(g.u*a) = t.1*t.1*a := by
        rw [← mul_assoc, mul_assoc t.1 t.2,mul_comm t.2,hg.1]
    have right : t.1*t.2*(g.v*a) = t.2*t.2*a := by
        rw [mul_comm t.1 t.2,← mul_assoc,mul_assoc t.2 t.1,mul_comm t.1,hg.2]
    change t.1*t.2*((g.u*a+g.v*a)+ -(a+a)) = _
    rw [left_distrib,left_distrib,left,right,mul_neg]
    let U := PE.var o
    let V := PE.var (s o)
    let A := PE.var (s (s o))
    exact polyCheck_sound (lookup [t.1,t.2,a]) (show polyCheck
        ((U*U*A+V*V*A)+ -(U*V*(A+A))) (A*(U+ -V)*(U+ -V)) = true from by decide +kernel)

theorem scaled_kick {t : N} {g : Boost} (hg : fitted t g) (a : F) :
        massSq t * momentum2 (reflect g (a,a)) =
        a * (t.1+ -t.2) * (t.1+t.2) := by
    have left : t.1*t.2*(g.u*a) = t.1*t.1*a := by
        rw [← mul_assoc, mul_assoc t.1 t.2,mul_comm t.2,hg.1]
    have right : t.1*t.2*(g.v*a) = t.2*t.2*a := by
        rw [mul_comm t.1 t.2,← mul_assoc,mul_assoc t.2 t.1,mul_comm t.1,hg.2]
    change t.1*t.2*(g.u*a+ -(g.v*a)) = _
    rw [left_distrib,left,mul_neg,right]
    let U := PE.var o
    let V := PE.var (s o)
    let A := PE.var (s (s o))
    exact polyCheck_sound (lookup [t.1,t.2,a]) (show polyCheck
        (U*U*A+ -(V*V*A)) (A*(U+ -V)*(U+V)) = true from by decide +kernel)


theorem recoil {a c d : F} {g : Boost} (hg : fitted (total (a,a) (c,d)) g) :
        massSq (total (a,a) (c,d)) * momentum2 (reflect g (c,d)) =
        (c+ -d)*(c*d+ -(a*a)) := by
    have hu : g.u*(a+d) = a+c := hg.1
    have hv : g.v*(a+c) = a+d := hg.2
    have left : (a+c)*(a+d)*(g.u*d) = (a+c)*(a+c)*d := by
        rw [← mul_assoc,mul_assoc (a+c) (a+d),mul_comm (a+d),hu]
    have right : (a+c)*(a+d)*(g.v*c) = (a+d)*(a+d)*c := by
        rw [mul_comm (a+c) (a+d),← mul_assoc,mul_assoc (a+d) (a+c),mul_comm (a+c),hv]
    change (a+c)*(a+d)*(g.u*d+ -(g.v*c)) = _
    rw [left_distrib,left,mul_neg,right]
    let A := PE.var o
    let B := PE.var (s o)
    let L := PE.var (s (s o))
    exact polyCheck_sound (lookup [a,c,d]) (show polyCheck
        ((A+B)*(A+B)*L+ -((A+L)*(A+L)*B)) ((B+ -L)*(B*L+ -(A*A))) = true from by decide +kernel)

theorem pos_diff {a b : F} (h : b < a) : 𝟘 < a+ -b := by
    have he := TreeR.add_lt_add_right (-b) h
    rw [add_neg_cancel] at he
    exact he

theorem diff_pos {a b : F} (h : 𝟘 < a+ -b) : b < a := by
    have he := TreeR.add_lt_add_right b h
    rw [zero_add,add_assoc,neg_add_cancel,add_zero] at he
    exact he

theorem kick_and_work {t : N} {g : Boost} {a : F}
        (ht : future t) (hg : fitted t g) (ha : 𝟘 < a) (hu : t.2 < t.1) :
        𝟘 < momentum2 (reflect g (a,a)) ∧ energy2 (a,a) < energy2 (reflect g (a,a)) := by
    have hp : 𝟘 < massSq t := TreeR.mul_pos ht.1 ht.2
    have hd := pos_diff hu
    constructor
    · apply c109_pos_of_mul_pos hp
      rw [mul_comm,scaled_kick hg]
      exact TreeR.mul_pos (TreeR.mul_pos ha hd) (sum_pos ht.1 ht.2)
    · apply diff_pos
      apply c109_pos_of_mul_pos hp
      change 𝟘 < changeOf energy2 (a,a) (reflect g (a,a))*massSq t
      rw [mul_comm,scaled_cost hg]
      exact TreeR.mul_pos (TreeR.mul_pos ha hd) hd

theorem slowed {a b t : F} (ha : 𝟘 < a) (hab : a < b) (he : b*t = a) :
        𝟘 < t ∧ t < 𝟙 := by
    have hb := TreeR.lt_trans ha hab
    constructor
    · apply c109_pos_of_mul_pos hb
      rw [mul_comm,he]
      exact ha
    · apply diff_pos
      apply c109_pos_of_mul_pos hb
      rw [mul_comm,left_distrib,mul_one,mul_neg,he]
      exact pos_diff hab

theorem rest_scattering {r l z : C} (h : future (directions r l)) (hn : normalizes r l z)
        (hr : r.1 = l.1) (ha : 𝟘 < r.1*r.1) (hu : D l < D r) :
        𝟘 < current (tag (mix z r) (mix z l)) ∧
        D (tag r l) < D (tag (mix z r) (mix z l)) ∧
        (D (tag (mix z r) (mix z l)) + -(D (tag r l))) =
             (D (mate r l) + -(D (mate (mix z r) (mix z l)))) ∧
        compareRate (tag (mix z r) (mix z l)) = D (tag r l) ∧
        ∃ t : F, D (tag (mix z r) (mix z l))*t = compareRate (tag (mix z r) (mix z l)) ∧
                 𝟘 < t ∧ t < 𝟙 := by
    obtain ⟨g,hg⟩ := fit_exists h
    have hz := (charges_after h hn hg).1
    have hs : charges r l = (r.1*r.1,r.1*r.1) := by unfold charges; rw [hr]
    have hk := kick_and_work h hg ha hu
    rw [← hs,← hz] at hk
    have he : compareRate (tag (mix z r) (mix z l)) = D (tag r l) := by
        rw [(keep_clocks h hn).1]
        unfold compareRate tag r173RotationNorm
        dsimp only
        rw [hr]
    have he0 : 𝟘 < D (tag r l) := by
        change 𝟘 < r.1*r.1+l.1*l.1
        rw [← hr]
        exact sum_pos ha ha
    have he1 : D (tag r l) < D (tag (mix z r) (mix z l)) := hk.2
    refine ⟨hk.1,he1,(work_balance (scatter_allowed h hn)).1,he,?_⟩
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr (TreeR.lt_trans he0 he1))
    have ht : D (tag (mix z r) (mix z l))*(i*D (tag r l)) = D (tag r l) := by
        rw [← mul_assoc,hi,one_mul]
    exact ⟨_,ht.trans he.symm,slowed he0 he1 ht⟩


theorem cross_order {x y : N} (h : x.2*y.1 < x.1*y.2) : approaching x y := by
    change (x.1+y.1)*x.2 < (x.2+y.2)*x.1
    rw [right_distrib,right_distrib,mul_comm x.2 x.1,mul_comm y.1 x.2,mul_comm y.2 x.1,
        add_comm (x.1*x.2),add_comm (x.1*x.2)]
    exact TreeR.add_lt_add_right _ h

theorem swap_total (x y : N) : total x y = total y x :=
    Prod.ext (add_comm _ _) (add_comm _ _)

theorem rear_contact {r l z : C} (h : future (directions r l)) (hn : normalizes r l z)
        (hr : r.1 = l.1) (ha : 𝟘 < r.1*r.1) (hd : l.2*l.2 < r.2*r.2) (a b : N) :
        (allowed (other r l) (charges r l) a b ∧ noncrossing a b) ↔
        (a = other (mix z r) (mix z l) ∧ b = charges (mix z r) (mix z l)) := by
    obtain ⟨g,hg⟩ := fit_exists h
    have eq := charges_after h hn hg
    rw [eq.1,eq.2]
    have ht : total (other r l) (charges r l) = directions r l := swap_total _ _
    have hi : approaching (other r l) (charges r l) := by
        apply cross_order
        change l.2*l.2*(r.1*r.1) < r.2*r.2*(l.1*l.1)
        rw [← hr,mul_comm (l.2*l.2),mul_comm (r.2*r.2)]
        exact TreeR.mul_lt_mul_of_pos_left ha hd
    exact hard_contact (by rw [ht]; exact h) (by rw [ht]; exact hg) hi

theorem backward {a c d : F} {g : Boost} (hg : fitted (total (a,a) (c,d)) g)
        (ht : future (total (a,a) (c,d))) (hi : d < c) (hl : c*d < a*a) :
        momentum2 (reflect g (c,d)) < 𝟘 := by
    have hp : 𝟘 < massSq (total (a,a) (c,d)) := TreeR.mul_pos ht.1 ht.2
    have hs : 𝟘 < -momentum2 (reflect g (c,d)) := by
        apply c109_pos_of_mul_pos hp
        rw [mul_comm,mul_neg,recoil hg,← mul_neg,neg_add,neg_neg,add_comm (-(c*d))]
        exact TreeR.mul_pos (pos_diff hi) (pos_diff hl)
    have ht' := TreeR.add_lt_add_right (momentum2 (reflect g (c,d))) hs
    rw [zero_add,neg_add_cancel] at ht'
    exact ht'

theorem equal_mass_exchange {a c d : F} {g : Boost} (hg : fitted (total (a,a) (c,d)) g)
        (ht : future (total (a,a) (c,d))) (he : c*d = a*a) :
        reflect g (a,a) = (c,d) ∧ reflect g (c,d) = (a,a) := by
    have hx : reflect g (a,a) = (c,d) := by
        apply scaled_injective ht
        rw [reflect_scaled hg]
        apply Prod.ext
        · change (a+c)*a=(a+d)*c
          rw [right_distrib,right_distrib,mul_comm d c,he,mul_comm c a,add_comm]
        · change (a+d)*a=(a+c)*d
          rw [right_distrib,right_distrib,he,mul_comm d a,add_comm]
    exact ⟨hx,by rw [← hx,reflect_twice g (a,a)]⟩


theorem normalized_read (x : C) (h : 𝟘 < compareRate x) :
        ∃ g : Boost, g.u*compareRate x = D x+current x ∧
        g.v*compareRate x = D x+ -(current x) := by
    obtain ⟨g,hl,hr⟩ := RelativeClock.native_boost x h
    rw [(RelativeClock.readings x).1] at hl
    rw [(RelativeClock.readings x).2] at hr
    exact ⟨g,hl,hr⟩

theorem port_work {r l z : C} (h : future (directions r l)) (hn : normalizes r l z)
        (hr : r.1 = l.1) :
        (D (mate r l) + -(D (mate (mix z r) (mix z l)))) *
        (D (tag (mix z r) (mix z l)) + D (tag r l)) =
            current (tag (mix z r) (mix z l))*current (tag (mix z r) (mix z l)) := by
    have hc : compareRate (tag (mix z r) (mix z l)) = D (tag r l) := by
        rw [(keep_clocks h hn).1]
        unfold compareRate tag r173RotationNorm
        dsimp only
        rw [hr]
    have he := ModeClock.kinetic _ _ _ (tag_shell (tag (mix z r) (mix z l)))
    have hb : D (tag (mix z r) (mix z l)) + -(D (tag r l)) =
            D (mate r l) + -(D (mate (mix z r) (mix z l))) :=
        (work_balance (scatter_allowed h hn)).1
    rw [hc,hb] at he
    exact he

theorem inertial_clock {r l z : C} (h : future (directions r l)) (hn : normalizes r l z)
        (hr : r.1 = l.1) (ha : 𝟘 < r.1*r.1) (hu : D l < D r) :
        ∃ v t : F, D (tag (mix z r) (mix z l))*v = current (tag (mix z r) (mix z l)) ∧
            D (tag (mix z r) (mix z l))*t =
                JointStep.plus (tag (mix z r) (mix z l))+ -JointStep.minus (tag (mix z r) (mix z l)) ∧
            𝟘 < v ∧ 𝟘 < t ∧ t < 𝟙 ∧ v*v+t*t = 𝟙 ∧
            (D (mate r l) + -(D (mate (mix z r) (mix z l))))*t = D (tag r l)*(𝟙+ -t) := by
    let x := tag (mix z r) (mix z l)
    obtain ⟨hp,he,hb,hc,t,ht,hpos,hlt⟩ := rest_scattering h hn hr ha hu
    have he0 : 𝟘 < D (tag r l) := by
        change 𝟘 < r.1*r.1+l.1*l.1
        rw [← hr]
        exact sum_pos ha ha
    have he1 : 𝟘 < D x := TreeR.lt_trans he0 he
    obtain ⟨i,hi⟩ := TreeR.exists_inv_of_apart (Or.inr he1)
    let v := i * current x
    have hv : D x * v = current x := by unfold v; rw [← mul_assoc,hi,one_mul]
    have pv : 𝟘 < v := c109_pos_of_mul_pos he1 (by rw [mul_comm,hv]; exact hp)
    change D x * t = compareRate x at ht
    refine ⟨v,t,hv,ht.trans (rate_from_ports _).symm,pv,hpos,hlt,?_,?_⟩
    · apply TreeR.mul_left_cancel_of_apart (Or.inr (TreeR.mul_pos he1 he1))
      rw [mul_one,left_distrib,mul_mul_mul_comm (D x) (D x) v,mul_mul_mul_comm (D x) (D x) t,
          hv,ht,quadratures]
    · change D x + -(D (tag r l)) = _ at hb
      rw [← hb,right_distrib,neg_mul,ht,hc,left_distrib,mul_one,mul_neg]

end CNNA.Elastic
