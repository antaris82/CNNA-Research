import Phase3_0265.DurationBound

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ContactTreeN (turn turn_unit)
open CNNA.SixArm (Site)
open CNNA.WeakTrain (train inside outside)
open CNNA.DurationBound (chord state state_zero gap)
open CNNA.LoadedContact (pilot meter orbit history)

namespace CNNA.SecondMoment

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "I" => (natR (K := QStar))
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

def eight : F := DurationBound.four+DurationBound.four
def rate (j : TreeN) : F := ofQ (inv (natCast (K := QStar) (s j)))
def weight (j : TreeN) : F := I (s j) * I (s j)
private def allowance (j : TreeN) := rate j * rate (s j)
private def bill (j : TreeN) := I (s j) * I (s (s j))

private theorem pos (j : TreeN) : 𝟘 < natCast (K := QStar) (s j) :=
    TOField.lt_of_lt_of_le TOField.zero_lt_one
        (TOField.le_add_of_nonneg_right (natCast_nonneg j))

private theorem rate_nn (j : TreeN) : 𝟘 ≤ rate j :=
    TreeR.ofQ_le_ofQ (TOField.le_of_lt (TOField.inv_pos (pos j)))

private theorem mirror (j : TreeN) : I (s j) * rate j = 𝟙 := by
    unfold rate natR
    rw [← ofQ_mul,mul_inv_cancel' (LocalStar.ne_zero_of_pos (pos j)),ofQ_one]

private theorem next (j : TreeN) : I (s j) = 𝟙+ I j := by
    change ofQ ((𝟙:QStar)+natCast j) = _
    rw [ofQ_add,ofQ_one]
    rfl

private theorem telescope (j : TreeN) : allowance j + rate (s j) = rate j := by
    calc
        _ = rate j * ((𝟙+I (s j))*rate (s j)) := by
            rw [right_distrib,one_mul,left_distrib,← mul_assoc (rate j) (I (s j)),
                mul_comm (rate j) (I (s j)),mirror,one_mul]
            rfl
        _ = _ := by rw [← next,mirror,mul_one]

private theorem ceiling (j : TreeN) : bill j ≤ weight j + weight j := by
    have hu : 𝟙 ≤ I (s j) := by
        rw [← ofQ_one]
        exact TreeR.ofQ_le_ofQ (TOField.le_add_of_nonneg_right (natCast_nonneg j))
    have hh := TreeR.add_le_add_right (I (s j)) hu
    rw [← next] at hh
    unfold weight bill
    rw [← left_distrib]
    exact TreeR.mul_le_mul_of_nonneg_left (TreeR.ofQ_le_ofQ (natCast_nonneg _)) hh

private theorem weighted (a b u v : F) (ha : 𝟘≤a) (hab : a*b = 𝟙) :
        u*v+u*v ≤ b*(u*u)+a*(v*v) := by
    have h := TreeR.mul_le_mul_of_nonneg_left ha (omegaReal_square_nonneg (b*u+ -v))
    rw [mul_zero] at h
    let x := PE.var o
    let y := PE.var (s o)
    let z := PE.var (s (s o))
    let w := PE.var (s (s (s o)))
    have eq : a*((b*u+ -v)*(b*u+ -v)) =
            (a*b)*(b*(u*u)) + a*(v*v) + -((a*b)*(u*v+u*v)) :=
        polyCheck_sound (lookup [a,b,u,v]) (show polyCheck
            (x*((y*z+ -w)*(y*z+ -w))) ((x*y)*(y*(z*z)) + x*(w*w) + -((x*y)*(z*w+z*w)))
            = true from by decide +kernel)
    rw [eq,hab,one_mul,one_mul] at h
    have hh := TreeR.add_le_add_right (u*v+u*v) h
    rwa [zero_add,add_assoc _ (-(u*v+u*v)),neg_add_cancel,add_zero] at hh

def cross (z w : C) : F := (z.1*w.1+z.1*w.1)+(z.2*w.2+z.2*w.2)

private theorem nn (z : C) : 𝟘 ≤ D z := by
    have h := TreeR.add_le_add (omegaReal_square_nonneg z.1) (omegaReal_square_nonneg z.2)
    rwa [zero_add] at h

private theorem young (j : TreeN) (v w : C) :
        cross v w ≤ bill j * D v + allowance j * D w := by
    have ha := TreeR.mul_le_mul_of_nonneg_left (rate_nn j) (rate_nn (s j))
    rw [mul_zero] at ha
    have hb : allowance j * bill j = 𝟙 := by
        rw [mul_comm,allowance,bill,mul_mul_mul_comm,mirror,mirror,one_mul]
    have h := TreeR.add_le_add (weighted _ _ v.1 w.1 ha hb) (weighted _ _ v.2 w.2 ha hb)
    rw [add_add_add_comm (bill j * (v.1*v.1)),← left_distrib (bill j),← left_distrib (rate j * rate (s j))] at h
    exact h

private theorem step (j : TreeN) (v w : C) (x : F) (hv : D v ≤ DurationBound.four * (x*x)) :
        cross v w + rate (s j)*D w ≤ eight*(weight j*(x*x)) + rate j*D w := by
    have h := TreeR.mul_le_mul_of_nonneg_left (nn v) (ceiling j)
    rw [mul_comm (D v),mul_comm (D v),right_distrib] at h
    have hr := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (I (s j))) hv
    have hh := TreeR.le_trans h (TreeR.add_le_add hr hr)
    rw [mul_left_comm (I (s j) * I (s j)) DurationBound.four,← right_distrib] at hh
    have hl := TreeR.le_trans (young j v w) (TreeR.add_le_add_right _ hh)
    have hm := TreeR.add_le_add_right (rate (s j)*D w) hl
    rwa [add_assoc _ (allowance j * D w),← right_distrib,telescope] at hm

private theorem split (x y w u₀ : C) :
        cross (gap y u₀) w = cross (gap x u₀) w + cross (gap y x) w := by
    have h (u v t : F) : v + -t = (u + -t) + (v + -u) := by
        rw [add_comm u,add_assoc,add_left_comm u,add_neg_cancel,add_zero,add_comm]
    unfold gap cross
    rw [h x.1 y.1 u₀.1,h x.2 y.2 u₀.2]
    simp only [right_distrib,add_assoc,add_comm,add_left_comm]

variable (p : N) (c : Site)
local notation "W" => ffLateralIn p c.g.second

def moment (x : V p) : TreeN → F
  | [] => 𝟘
  | _::j => moment x j + weight j * (B p (W j) x * B p (W j) x)

theorem moment_step (x : V p) (j : TreeN) :
    moment p c x (s j) = moment p c x j + weight j * (B p (W j) x * B p (W j) x) := rfl

variable (b d : TreeN) (f : TreeN → F) (n : TreeN)
local notation "z" => state p c b d f n
local notation "Q" => moment p c (train p c d f n)

theorem before (m : TreeN) (hm : m ≤ₚ d) : Q m = 𝟘 := by
    induction m with
    | nil => rfl
    | cons h m ih =>
        cases h
        have hl := TreeN.lt_of_succ_le hm
        change Q (s m) = _
        rw [moment_step,outside p c d f n m (Or.inl hl),zero_mul,mul_zero,add_zero]
        exact ih (TreeN.le_of_lt hl)

theorem moment_nonneg (x : V p) (j : TreeN) : 𝟘 ≤ moment p c x j := by
    induction j with
    | nil => exact TreeR.le_refl _
    | cons h j ih =>
        cases h
        have hh := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (I (s j)))
            (omegaReal_square_nonneg (B p (W j) x))
        rw [mul_zero] at hh
        have ht := TreeR.add_le_add ih hh
        rwa [zero_add] at ht

theorem eight_nonneg : 𝟘 ≤ eight := by
    have hu := omegaReal_square_nonneg (𝟙 : F)
    rw [one_mul] at hu
    have hh := TreeR.add_le_add hu hu
    rw [zero_add] at hh
    have ht := TreeR.add_le_add hh hh
    rw [zero_add] at ht
    have hm := TreeR.add_le_add ht ht
    rwa [zero_add] at hm

section
variable (x : V p)
local notation "Q₀" => moment p c x

theorem orbit_estimate (hp : pilot p c x = 𝟙) (hu₀ : r173RotationUnit (meter p c (orbit p c b x (s d)))) (m : TreeN) :
        r173RotationUnit (meter p c (orbit p c b x (s (d+m)))) ∧ ∀ w : C,
        cross (gap (meter p c (orbit p c b x (s (d+m)))) (meter p c (orbit p c b x (s d)))) w + rate (d+m)*D w ≤ eight * Q₀ (d+m) + rate d * D w := by
    induction m with
    | nil =>
        change r173RotationUnit (meter p c (orbit p c b x (s (d+o)))) ∧ ∀ w : C,
            cross (gap (meter p c (orbit p c b x (s (d+o)))) (meter p c (orbit p c b x (s d)))) w + rate (d+o)*D w ≤ eight * Q₀ (d+o) + rate d * D w
        rw [TreeN.add_zero]
        refine ⟨hu₀,?_⟩
        intro w
        simp only [gap,cross,add_neg_cancel,zero_mul,zero_add]
        have hh := TreeR.mul_le_mul_of_nonneg_left eight_nonneg (moment_nonneg p c x d)
        have ht := TreeR.add_le_add_right (rate d * D w) hh
        rwa [mul_zero,zero_add] at ht
    | cons j m ih =>
        cases j
        obtain ⟨hu,he⟩ := ih
        change r173RotationUnit (meter p c (orbit p c b x (s (d+s m)))) ∧ ∀ w : C,
            cross (gap (meter p c (orbit p c b x (s (d+s m)))) (meter p c (orbit p c b x (s d)))) w + rate (d+s m)*D w ≤
                eight * Q₀ (d+s m) + rate d * D w
        rw [TreeN.add_succ]
        let a := B p (W (d+m)) x
        have hr : meter p c (orbit p c b x (s (s (d+m)))) = r173RotationMul (turn a) (meter p c (orbit p c b x (s (d+m)))) := by
            rw [history,hp,one_mul]
            rfl
        constructor
        · rw [hr]
          exact r173Rotation_mul_unit _ _ (turn_unit _) hu
        intro w
        have hv : D (gap (meter p c (orbit p c b x (s (s (d+m))))) (meter p c (orbit p c b x (s (d+m))))) ≤ DurationBound.four * (a*a) := by
            rw [hr]
            exact chord _ _ hu
        have hh := TreeR.add_le_add_left (cross (gap (meter p c (orbit p c b x (s (d+m)))) (meter p c (orbit p c b x (s d)))) w) (step (d+m) _ w _ hv)
        rw [← add_assoc,add_left_comm (cross _ _) (eight*_)] at hh
        rw [moment_step,split (meter p c (orbit p c b x (s (d+m)))) (meter p c (orbit p c b x (s (s (d+m))))),
            left_distrib eight,add_comm (eight*Q₀ _),add_assoc (eight*_)]
        exact TreeR.le_trans hh (TreeR.add_le_add_left _ (he w))

private def dilate (a : F) (v : C) : C := (a*v.1,a*v.2)

private theorem pairing (v : C) (a : F) : cross v (dilate a v) = a*D v + a*D v := by
    unfold cross dilate r173RotationNorm
    simp only [left_distrib,mul_left_comm,add_assoc,add_comm,add_left_comm]

private theorem scaling (v : C) (a : F) : D (dilate a v) = a*(a*D v) := by
    unfold dilate r173RotationNorm
    simp only [left_distrib,mul_comm,mul_left_comm]

theorem orbit_exact (hp : pilot p c x = 𝟙) (hu : r173RotationUnit (meter p c (orbit p c b x (s d)))) (m : TreeN) :
        I (s d)*D (gap (meter p c (orbit p c b x (s (d+m)))) (meter p c (orbit p c b x (s d)))) +
            rate (d+m)*(I (s d)*(I (s d)*D (gap (meter p c (orbit p c b x (s (d+m)))) (meter p c (orbit p c b x (s d)))))) ≤ eight * Q₀ (d+m) := by
    let a := I (s d)
    let v := gap (meter p c (orbit p c b x (s (d+m)))) (meter p c (orbit p c b x (s d)))
    have hh := (orbit_estimate p c b d x hp hu m).2 (dilate a v)
    change cross v (dilate a v) + rate (d+m)*D (dilate a v) ≤
        eight * Q₀ (d+m) + rate d * D (dilate a v) at hh
    rw [pairing,scaling,← mul_assoc (rate d) a,mul_comm (rate d),mirror,one_mul,
        add_assoc,add_comm (a*D v) (_+_)] at hh
    have h := TreeR.add_le_add_right (-(a*D v)) hh
    rwa [add_assoc (_+_) (a*D v),add_neg_cancel,add_zero,add_assoc (eight*_),
        add_neg_cancel,add_zero] at h

theorem orbit_bound (hp : pilot p c x = 𝟙) (hu : r173RotationUnit (meter p c (orbit p c b x (s d)))) (m : TreeN) :
        I (s d)*D (gap (meter p c (orbit p c b x (s (d+m)))) (meter p c (orbit p c b x (s d)))) ≤ eight * Q₀ (d+m) := by
    let v := gap (meter p c (orbit p c b x (s (d+m)))) (meter p c (orbit p c b x (s d)))
    have hh := TreeR.mul_le_mul_of_nonneg_left (rate_nn (d+m)) (nn (dilate (I (s d)) v))
    rw [mul_zero,scaling] at hh
    have hn := TreeR.add_le_add_left (I (s d) * D v) hh
    rw [add_zero] at hn
    exact TreeR.le_trans hn (orbit_exact p c b d x hp hu m)

end

local notation "x₀" => WeakTrain.start p c 𝟙 d f n

theorem start_moment (m : TreeN) : moment p c x₀ m = Q m := by
    induction m with
    | nil => rfl
    | cons i m ih =>
        cases i
        have he : B p (W m) x₀ = B p (W m) (train p c d f n) :=
            WeakTrain.incoming p c d f 𝟙 n m
        change moment p c x₀ (s m) = Q (s m)
        rw [moment_step,moment_step,he,ih]

private theorem initial : meter p c (orbit p c b x₀ (s d)) = U :=
    WeakTrain.waiting p c b d f 𝟙 n _ (TreeN.le_refl _)

theorem displacement :
        I (s d)*D (gap (z n) U) + rate (d+n)*(I (s d)*(I (s d)*D (gap (z n) U)))
            ≤ eight * Q (d+n) := by
    have hi := initial p c b d f n
    have hh := orbit_exact p c b d x₀ (WeakTrain.init p c d f 𝟙 n).2.1
        (by rw [hi]; exact r173Rotation_one_unit) n
    rwa [hi,start_moment] at hh

private theorem full_gap (h : (z n).2*(z n).2 = 𝟙) : D (gap (z n) U) = 𝟙 + 𝟙 := by
    have hi := initial p c b d f n
    have hu : D (z n) = 𝟙 := (orbit_estimate p c b d x₀ (WeakTrain.init p c d f 𝟙 n).2.1
        (by rw [hi]; exact r173Rotation_one_unit) n).1
    unfold r173RotationNorm at hu
    rw [h] at hu
    have he : (z n).1*(z n).1 = 𝟘 := add_right_cancel (hu.trans (zero_add _).symm)
    have hx : (z n).1 = 𝟘 := TreeR.eq_of_not_not_eq fun hne => TreeR.mul_ne_zero' hne hne he
    have hv : D (gap (z n) U) = 𝟙 + 𝟙 := by
        unfold r173RotationNorm gap r173RotationOne
        rw [hx,zero_add,neg_mul_neg,one_mul,neg_zero,add_zero,h]
    exact hv

theorem complete_exact (h : (z n).2*(z n).2 = 𝟙) :
        I (s d)*(𝟙+𝟙) + rate (d+n)*(I (s d)*(I (s d)*(𝟙+𝟙))) ≤ eight * Q (d+n) := by
    have hv := full_gap p c b d f n h
    have hd := displacement p c b d f n
    rwa [hv] at hd

theorem complete (h : (z n).2*(z n).2 = 𝟙) :
        I (s d)*(𝟙+𝟙) ≤ eight * Q (d+n) := by
    have hh := TreeR.mul_le_mul_of_nonneg_left (rate_nn (d+n))
        (nn (dilate (I (s d)) (gap (z n) U)))
    rw [mul_zero,scaling] at hh
    have hn := TreeR.add_le_add_left (I (s d) * D (gap (z n) U)) hh
    rw [add_zero] at hn
    have hv := full_gap p c b d f n h
    rw [hv] at hn
    exact TreeR.le_trans hn (complete_exact p c b d f n h)

end CNNA.SecondMoment
