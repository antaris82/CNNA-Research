import Phase3_0246.CR66c3a130BinaryMode
import Rootless_Global.G0j40PinnedRealEnergyAlgebra

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ResponseDynamics.Relay
open PolyId Binary

local notation "R" => TreeR QStar

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

private def p := PE.var TreeN.zero
private def q := PE.var TreeN.one
private def r := PE.var TreeN.two
private def s := PE.var (TreeN.succ TreeN.two)
private def t := PE.var (TreeN.succ (TreeN.succ TreeN.two))
private def u := PE.var (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))

section Forms
variable {α : Type}

def sq [Mul α] (a : α) := a*a

variable [Add α]

def n7 (a : α) := four a + tri a
def n11 (a : α) := eight a + tri a
def n13 (a : α) := nine a + four a
def n17 (a : α) := sixteen a + a
def n27 (a : α) := tri (nine a)
def n191 (a : α) := sixteen (n11 a) + five (tri a)
def n205 (a : α) := sixteen (n11 a) + (n27 a + dbl a)
def n389 (a : α) := sixteen (sixteen a + eight a) + five a

variable [Neg α]

def feed (a b zero : α) : Triple α := ⟨zero,a + -b,a+b⟩
def dark (v : Triple α) := v.z + -v.y

variable [Mul α]

def target (v : Triple α) := sq v.x + sq (dark v)
def source (v : Triple α) := sq v.x + sq (v.z + v.y)
def row (v : Triple α) := four (sq v.x)
def mix (x y z a b : α) := x*sq a + dbl (y*(a*b)) + z*sq b
end Forms

theorem regional_split (v : Triple R) :
    row v + source v + target v = dbl (Binary.pair v v) := by
    let w : Triple PE := ⟨p,q,r⟩
    have hc : polyCheck (row w + source w + target w) (dbl (Binary.pair w w)) = true := by
        decide +kernel
    exact polyCheck_sound (lookup [v.x,v.y,v.z]) hc

def word16 (a b : R) := directed4 w1 z1 (directed4 w0 z0 (feed a b 𝟘))

theorem word_formula (a b : R) : word16 a b = sweep16 (feed a b 𝟘) :=
    ordered_word _

theorem word_energy (a b : R) :
    row (word16 a b) + source (word16 a b) + target (word16 a b) =
        dbl (sixteen (sixteen (Binary.pair (feed a b 𝟘) (feed a b 𝟘)))) := by
    rw [regional_split, word_formula, sweep_pair]

theorem word_ports (a b : R) :
    (word16 a b).x = n7 𝟙*a + -(n11 𝟙*b) ∧
    dark (word16 a b) = n27 𝟙*a + n17 𝟙*b ∧
    (word16 a b).z = n13 𝟙*a + n7 𝟙*b := by
    rw [word_formula]
    let w := sweep16 (feed p q PE.zero)
    have h₁ : polyCheck w.x (n7 PE.one*p + -(n11 PE.one*q)) = true := by decide +kernel
    have h₂ : polyCheck (dark w) (n27 PE.one*p + n17 PE.one*q) = true := by decide +kernel
    have h₃ : polyCheck w.z (n13 PE.one*p + n7 PE.one*q) = true := by decide +kernel
    exact ⟨polyCheck_sound (lookup [a,b]) h₁,polyCheck_sound (lookup [a,b]) h₂,
        polyCheck_sound (lookup [a,b]) h₃⟩

private theorem target_form (x y z w a b : R) :
    sq (x*a + -(y*b)) + sq (z*a+w*b) =
        mix (sq x + sq z) (z*w + -(x*y)) (sq y + sq w) a b := by
    have hc : polyCheck (sq (p*t + -(q*u)) + sq (r*t+s*u))
        (mix (sq p + sq r) (r*s + -(p*q)) (sq q + sq s) t u) = true := by decide +kernel
    exact polyCheck_sound (lookup [x,y,z,w,a,b]) hc

private theorem gain :
    (sq (n7 𝟙) + sq (n27 𝟙) : R) = dbl (n389 𝟙) := by
    rw [← natR_one]
    simp only [sq,n7,n27,n389,nine,tri,sixteen,eight,five,four,dbl,← natR_add,← natR_mul]
    rfl

private theorem cross :
    (n27 𝟙*n17 𝟙 + -(n7 𝟙*n11 𝟙) : R) = dbl (n191 𝟙) := by
    have h : (n27 𝟙*n17 𝟙 : R) = dbl (n191 𝟙) + n7 𝟙*n11 𝟙 := by
        rw [← natR_one]
        simp only [n7,n11,n17,n27,n191,nine,tri,sixteen,eight,five,four,dbl,← natR_add,← natR_mul]
        rfl
    rw [h,add_assoc,add_neg_cancel,add_zero]

private theorem stay :
    (sq (n11 𝟙) + sq (n17 𝟙) : R) = dbl (n205 𝟙) := by
    rw [← natR_one]
    simp only [sq,n11,n17,n27,n205,nine,tri,sixteen,eight,four,dbl,← natR_add,← natR_mul]
    rfl

theorem word_target (a b : R) :
    target (word16 a b) = dbl (mix (n389 𝟙) (n191 𝟙) (n205 𝟙) a b) := by
    obtain ⟨hx,hd,_⟩ := word_ports a b
    rw [target,hx,hd,target_form,gain,cross,stay]
    have hc : polyCheck (mix (dbl p) (dbl q) (dbl r) s t)
        (dbl (mix p q r s t)) = true := by decide +kernel
    exact polyCheck_sound (lookup [n389 𝟙,n191 𝟙,n205 𝟙,a,b]) hc

def h2 : R := ofQ (inv (𝟙+𝟙 : QStar))
def h4 := h2*h2
def h8 := h2*h4
def h16 := h2*h8
def h32 := h2*h16
def h4096 := h16 * sq h16

private theorem two_positive : (𝟘 : QStar) < 𝟙+𝟙 :=
    TOField.lt_trans TOField.zero_lt_one (lt_add_of_pos_right TOField.zero_lt_one)

private theorem half_double (x : R) : h2 * dbl x = x := by
    have hc : h2 * (𝟙+𝟙) = 𝟙 := by
        change ofQ (inv (𝟙+𝟙 : QStar)) * (ofQ 𝟙 + ofQ 𝟙) = 𝟙
        rw [← ofQ_add, ← ofQ_mul, inv_mul_cancel' (Ne.symm (TOField.ne_of_lt two_positive)),ofQ_one]
    have hi : (𝟙+𝟙 : R) * x = dbl x := by rw [right_distrib, one_mul, dbl]
    rw [← hi, ← mul_assoc, hc, one_mul]

private theorem half_twice (x : R) : dbl (h2*x) = x := by
    change h2*x + h2*x = x
    rw [← left_distrib]
    exact half_double x

def moment (a b : R) := h32 * (word16 a b).z

def received (a b : R) := h32 * sq h16 * target (word16 a b)

theorem received_form (a b : R) :
    received a b = h4096 * mix (n389 𝟙) (n191 𝟙) (n205 𝟙) a b := by
    rw [received, word_target, h32, mul_assoc h2, mul_comm h2, mul_assoc,
        half_double, h4096]

theorem initial_dark : (feed (𝟙 : R) (-𝟙) 𝟘).z = 𝟘 := add_neg_cancel _

theorem initial_return : moment 𝟙 (-𝟙) = h16 * tri 𝟙 := by
    have hc : polyCheck (n13 PE.one*PE.one + n7 PE.one*(-PE.one))
        (dbl (tri PE.one)) = true := by decide +kernel
    have he : n13 𝟙*𝟙 + n7 𝟙*(-𝟙 : R) = dbl (tri 𝟙) := polyCheck_sound (lookup [𝟘]) hc
    rw [moment, (word_ports _ _).2.2, he, h32, mul_comm h2, mul_assoc, half_double]

def rate := h32 * n13 𝟙

theorem next_return (a : R) : moment a 𝟘 = rate * a := by
    rw [moment, (word_ports _ _).2.2, mul_zero, add_zero, rate, mul_assoc]

def depthPower (x : R) (n : TreeN) := UnaryPath.iterate (fun y => x * y) n 𝟙

def relay (n : TreeN) := UnaryPath.iterate (fun a => moment a 𝟘) n (moment 𝟙 (-𝟙))

theorem relay_exact (n : TreeN) : relay n = (h16 * tri 𝟙) * depthPower rate n := by
    induction n with
    | nil =>
        change moment 𝟙 (-𝟙) = _ * 𝟙
        rw [mul_one,initial_return]
    | cons c n ih =>
        cases c
        change moment (relay n) 𝟘 = _ * (rate * depthPower rate n)
        rw [next_return,ih,mul_left_comm]

theorem depth_square (x : R) (n : TreeN) :
    sq (depthPower x n) = depthPower (sq x) n := by
    induction n with
    | nil =>
        change (𝟙 : R) * 𝟙 = 𝟙
        rw [one_mul]
    | cons c n ih =>
        cases c
        change sq (x * depthPower x n) = sq x * depthPower (sq x) n
        rw [← ih]
        exact mul_mul_mul_comm _ _ _ _

def normalizedTarget (n : TreeN) := received (dbl (relay n)) 𝟘

private theorem pair_square (x y : R) : sq (x*y) = sq x * sq y :=
    mul_mul_mul_comm _ _ _ _

theorem relay_energy (n : TreeN) :
    normalizedTarget n = (h4096 * sq h8) * (n389 𝟙 * sq (tri 𝟙)) * depthPower (sq rate) n := by
    have hd : dbl (relay n) = h8 * (tri 𝟙 * depthPower rate n) := by
        rw [relay_exact, h16, mul_assoc h2, mul_assoc h2, half_twice, mul_assoc]
    have hz : sq (𝟘 : R) = 𝟘 := zero_mul _
    rw [normalizedTarget, received_form, hd, mix, hz,mul_zero,mul_zero,mul_zero,dbl,
        zero_add,add_zero,add_zero,pair_square,pair_square,depth_square]
    rw [← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,mul_right_comm h4096]

private theorem plus_pos {x y : R} (hx : 𝟘 < x) (hy : 𝟘 < y) : 𝟘 < x+y :=
    (pos_iff _).2 (rpos_add ((pos_iff x).1 hx) ((pos_iff y).1 hy))

private theorem dbl_pos {x : R} (hx : 𝟘 < x) : 𝟘 < dbl x := plus_pos hx hx

private theorem sq_pos {x : R} (hx : 𝟘 < x) : 𝟘 < sq x := TreeR.mul_pos hx hx

private theorem h2_pos : 𝟘 < h2 := ofQ_lt_ofQ (inv_pos two_positive)

private theorem h8_pos : 𝟘 < h8 := TreeR.mul_pos h2_pos (sq_pos h2_pos)

private theorem h16_pos : 𝟘 < h16 := TreeR.mul_pos h2_pos h8_pos

private theorem h32_pos : 𝟘 < h32 := TreeR.mul_pos h2_pos h16_pos

private theorem tri_pos {x : R} (hx : 𝟘 < x) : 𝟘 < tri x := plus_pos (dbl_pos hx) hx

private theorem one_pos : (𝟘 : R) < 𝟙 := TreeR.zero_lt_one

private theorem sixteen_pos {x : R} (hx : 𝟘 < x) : 𝟘 < sixteen x :=
    dbl_pos (dbl_pos (dbl_pos (dbl_pos hx)))

theorem rate_positive : 𝟘 < rate :=
    TreeR.mul_pos h32_pos (plus_pos (tri_pos (tri_pos one_pos)) (dbl_pos (dbl_pos one_pos)))

theorem rate_below_skip : rate < h2 := by
    have hc : polyCheck (n13 PE.one + tri PE.one) (sixteen PE.one) = true := by decide +kernel
    have he : n13 𝟙 + tri 𝟙 = sixteen (𝟙 : R) := polyCheck_sound (lookup [𝟘]) hc
    have hr : h32 * (tri 𝟙) + rate = h2 := by
        rw [rate, add_comm, ← left_distrib, he, h32, mul_assoc,h16,h8,h4,sixteen,eight,four]
        simp only [mul_assoc,half_double,mul_one]
    have h := TreeR.add_lt_add_right rate (TreeR.mul_pos h32_pos (tri_pos one_pos))
    rw [zero_add,hr] at h
    exact h

theorem depth_positive {x : R} (hx : 𝟘 < x) (n : TreeN) : 𝟘 < depthPower x n := by
    induction n with
    | nil => exact one_pos
    | cons c n ih =>
        cases c
        exact TreeR.mul_pos hx ih

theorem target_positive (n : TreeN) : 𝟘 < normalizedTarget n := by
    rw [relay_energy]
    have h4' := dbl_pos (dbl_pos one_pos)
    have h389 : 𝟘 < n389 (𝟙 : R) :=
        plus_pos (sixteen_pos (plus_pos (sixteen_pos one_pos) (dbl_pos h4'))) (plus_pos h4' one_pos)
    exact TreeR.mul_pos
        (TreeR.mul_pos
            (TreeR.mul_pos (TreeR.mul_pos h16_pos (sq_pos h16_pos)) (sq_pos h8_pos))
            (TreeR.mul_pos h389 (sq_pos (tri_pos one_pos))))
        (depth_positive (sq_pos rate_positive) n)

theorem target_attenuation (n : TreeN) :
    normalizedTarget (TreeN.succ n) < h4 * normalizedTarget n := by
    have ht : normalizedTarget (TreeN.succ n) = sq rate * normalizedTarget n := by
        rw [relay_energy,relay_energy]
        exact mul_left_comm _ _ _
    have hq : sq rate < h4 := by
        have h := TreeR.mul_lt_mul_of_pos_left rate_positive rate_below_skip
        rw [mul_comm rate h2] at h
        exact TreeR.lt_trans h (TreeR.mul_lt_mul_of_pos_left h2_pos rate_below_skip)
    rw [ht, mul_comm (sq rate), mul_comm h4]
    exact TreeR.mul_lt_mul_of_pos_left (target_positive n) hq

theorem relative_phase (a b : R) :
    received a b + -received a (-b) = h4096 * four (n191 𝟙 * (a*b)) := by
    rw [received_form, received_form, ← mul_neg, ← left_distrib]
    have hc : polyCheck (mix p q r s t + -mix p q r s (-t))
        (four (q * (s*t))) = true := by decide +kernel
    exact congrArg (fun z => h4096 * z) (polyCheck_sound (lookup [n389 𝟙,n191 𝟙,n205 𝟙,a,b]) hc)

theorem phase_at_depth (n : TreeN) :
    received (relay n) 𝟙 + -received (relay n) (-𝟙) =
        (h8 * tri 𝟙) * (dbl h4096 * n191 𝟙 * depthPower rate n) := by
    rw [relative_phase,mul_one,relay_exact,h16]
    have hc : polyCheck (p * four (q * (r*s*t*u))) (dbl r * ((s*t)*(dbl p*q*u))) = true := by
        decide +kernel
    have he : h4096 * four (n191 𝟙 * (h2*h8*tri 𝟙*depthPower rate n)) =
        dbl h2 * ((h8 * tri 𝟙) * (dbl h4096 * n191 𝟙 * depthPower rate n)) :=
        polyCheck_sound (lookup [h4096,n191 𝟙,h2,h8,tri 𝟙,depthPower rate n]) hc
    have hd := half_twice 𝟙
    rw [mul_one] at hd
    rw [he,hd,one_mul]

def skewAction (v : Triple R) := map3 (fun x => h32 * five x) (rot v)

theorem skew_from_word (v w : Triple R) :
    Binary.pair (skewAction v) w = h32 *
        (Binary.pair (directed4 w1 z1 (directed4 w0 z0 v)) w +
        -Binary.pair v (directed4 w1 z1 (directed4 w0 z0 w))) := by
    rw [ordered_word,ordered_word,sweep_skew]
    have hc : polyCheck
        (Binary.pair (map3 (fun x => PE.one * five x) (⟨p,q,r⟩ : Triple PE)) ⟨s,t,u⟩)
        (PE.one * five (Binary.pair ⟨p,q,r⟩ ⟨s,t,u⟩)) = true := by decide +kernel
    have hh : Binary.pair (map3 (fun x => 𝟙 * five x) (rot v)) w =
        𝟙 * five (Binary.pair (rot v) w) :=
        polyCheck_sound (lookup [(rot v).x,(rot v).y,(rot v).z,w.x,w.y,w.z]) hc
    simp only [map3, one_mul] at hh
    rw [← hh]
    simp only [skewAction,map3,Binary.pair,tri,dbl,mul_assoc,left_distrib]

def skewAmplitude (n : TreeN) :=
    (h2 * (skewAction (feed (dbl 𝟙) (-dbl 𝟙) 𝟘)).z) * depthPower h2 n

theorem skew_amplitude (n : TreeN) :
    skewAmplitude n = (h16 * five (tri 𝟙)) * depthPower h2 n := by
    have hc : polyCheck (five (rot (feed (dbl PE.one) (-dbl PE.one) PE.zero)).z)
        (dbl (dbl (five (tri PE.one)))) = true := by decide +kernel
    have he : five (rot (feed (dbl (𝟙 : R)) (-dbl 𝟙) 𝟘)).z = dbl (dbl (five (tri 𝟙))) :=
        polyCheck_sound (lookup [𝟘]) hc
    change (h2 * (h32 * five (rot (feed (dbl 𝟙) (-dbl 𝟙) 𝟘)).z)) * _ = _
    rw [he,h32,mul_comm h2 h16,mul_assoc h16,half_double,mul_left_comm h2 h16,half_double]

theorem skew_target (a : R) :
    h32 * target (skewAction (feed a 𝟘 𝟘)) =
        (h32 * sq h16) * (n13 𝟙 * sq (five 𝟙)) * sq a := by
    have hc : polyCheck
        (target (map3 (fun x => q * x) (rot (feed p PE.zero PE.zero))))
        (sq (dbl q) * n13 PE.one * sq p) = true := by decide +kernel
    have hh : dbl h32 = h16 := half_twice h16
    have he : target (map3 (fun x => h32 * five 𝟙 * x) (rot (feed a 𝟘 𝟘))) =
        sq (dbl (h32 * five 𝟙)) * n13 𝟙 * sq a :=
        polyCheck_sound (lookup [a,h32 * five 𝟙]) hc
    have hm (x : R) : h32 * five 𝟙 * x = h32 * five x := by
        simp only [mul_assoc, five, four, dbl, right_distrib, one_mul]
    have hd : dbl (h32 * five 𝟙) = h16 * five 𝟙 := by
        rw [← hh]
        exact (right_distrib _ _ _).symm
    rw [hd,pair_square,mul_assoc (sq h16),mul_comm (sq (five 𝟙))] at he
    simp only [map3,hm] at he
    rw [skewAction,map3,he,← mul_assoc,← mul_assoc]

def fourthCoefficient (n : TreeN) :=
    h4 * (h32 * target (skewAction (feed (skewAmplitude n) 𝟘 𝟘)))

theorem fourth_coefficient (n : TreeN) :
    fourthCoefficient n =
        (h4 * (h32 * sq h16) * sq h16) *
        ((n13 𝟙 * sq (five 𝟙)) * sq (five (tri 𝟙))) * depthPower h4 n := by
    rw [fourthCoefficient,skew_target,skew_amplitude,pair_square (h16 * five (tri 𝟙)) (depthPower h2 n),
        pair_square h16 (five (tri 𝟙)),depth_square]
    have hc : polyCheck (p * (q*r*(s*t*u))) (p*q*s*(r*t)*u) = true := by decide +kernel
    exact polyCheck_sound
        (lookup [h4,h32 * sq h16,n13 𝟙 * sq (five 𝟙),sq h16,sq (five (tri 𝟙)),depthPower h4 n]) hc

theorem fourth_positive (n : TreeN) : 𝟘 < fourthCoefficient n := by
    have hf {x : R} (hx : 𝟘 < x) : 𝟘 < five x := plus_pos (dbl_pos (dbl_pos hx)) hx
    have ht : 𝟘 < n13 (𝟙 : R) := plus_pos (tri_pos (tri_pos one_pos)) (dbl_pos (dbl_pos one_pos))
    rw [fourth_coefficient]
    exact TreeR.mul_pos
        (TreeR.mul_pos
            (TreeR.mul_pos (TreeR.mul_pos (sq_pos h2_pos) (TreeR.mul_pos h32_pos (sq_pos h16_pos)))
                (sq_pos h16_pos))
            (TreeR.mul_pos (TreeR.mul_pos ht (sq_pos (hf one_pos))) (sq_pos (hf (tri_pos one_pos)))))
        (depth_positive (sq_pos h2_pos) n)

private theorem split_mix (a b k x y d f : R) :
    mix (k+sq x+sq d+sq f) (x*y+sq d) (k+sq y+sq d) a b =
        k*(sq a + sq b) +
            (sq (x*a+y*b) + sq (d*(a+b)) + sq (f*a)) := by
    have hc : polyCheck
        (mix (p+sq q+sq r) (q*s+sq r) (p+sq s+sq r) t u)
        (p*(sq t + sq u) + (sq (q*t+s*u) + sq (r*(t+u)))) = true := by decide +kernel
    have he : mix (k+sq x+sq d) (x*y+sq d) (k+sq y+sq d) a b =
        k*(sq a + sq b) + (sq (x*a+y*b) + sq (d*(a+b))) :=
        polyCheck_sound (lookup [k,x,d,y,a,b]) hc
    rw [← add_assoc,← he,pair_square f a]
    unfold mix
    rw [right_distrib, add_right_comm _ (sq f * sq a), add_right_comm _ (sq f * sq a)]

def n80 (x : R) := sixteen (five x)

theorem target_lower_bound (a b : R) :
    h4096 * (n80 𝟙 * (sq a + sq b)) ≤ received a b := by
    have hx : n389 (𝟙 : R) = n80 𝟙 + sq (n17 𝟙) + sq (dbl 𝟙) + sq (four 𝟙) := by
        rw [← natR_one]
        simp only [n389,n80,sq,n17,sixteen,eight,five,four,dbl,← natR_add,← natR_mul]
        rfl
    have hy : n191 (𝟙 : R) = n17 𝟙*n11 𝟙 + sq (dbl 𝟙) := by
        rw [← natR_one]
        simp only [n191,sq,n17,n11,tri,sixteen,eight,five,four,dbl,← natR_add,← natR_mul]
        rfl
    have hz : n205 (𝟙 : R) = n80 𝟙 + sq (n11 𝟙) + sq (dbl 𝟙) := by
        rw [← natR_one]
        simp only [n205,n80,sq,n27,n11,nine,tri,sixteen,eight,five,four,dbl,← natR_add,← natR_mul]
        rfl
    rw [received_form,hx,hy,hz,split_mix]
    apply TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (TreeR.mul_pos h16_pos (sq_pos h16_pos)))
    have hh (x y z : R) : 𝟘 ≤ sq x + sq y + sq z :=
        (nonneg_iff _).2 (rnonneg_add (rnonneg_add
            ((nonneg_iff _).1 (omegaReal_square_nonneg x))
            ((nonneg_iff _).1 (omegaReal_square_nonneg y)))
            ((nonneg_iff _).1 (omegaReal_square_nonneg z)))
    rw [add_comm (n80 𝟙 * _)]
    exact (show n80 𝟙 * (sq a + sq b) ≤ _ from by
        have h := TreeR.add_le_add_right (n80 𝟙 * (sq a + sq b))
            (hh (n17 𝟙*a+n11 𝟙*b) (dbl 𝟙*(a+b)) (four 𝟙*a))
        rw [zero_add] at h
        exact h)

theorem no_phase_extinction (a b : R) (h : 𝟘 < sq a + sq b) : 𝟘 < received a b :=
    TreeR.lt_of_lt_of_le
        (TreeR.mul_pos (TreeR.mul_pos h16_pos (sq_pos h16_pos))
            (TreeR.mul_pos (sixteen_pos (plus_pos (dbl_pos (dbl_pos one_pos)) one_pos)) h))
        (target_lower_bound a b)

end LocalStar.Rootless.ResponseDynamics.Relay
