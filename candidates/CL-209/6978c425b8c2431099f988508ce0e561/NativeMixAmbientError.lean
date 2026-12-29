import NativeMixAmbient
import Phase3_0256.CR91d2748cMarkCoupling

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixAmbientError
open CNNA.MarkCoupling NativeMixChord NativeMixFixedBasis NativeMixFixedPlane PolyId SComplex
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "G" => omegaHaarCompletion_neg
local notation "E" => omegaHaarCompletion_energy
local notation "Q" => r73HaarSqDist
local notation "d" => r86C_haarDist
local notation "cap" => MarkerModulus.precision
local notation "s" => TreeN.succ
local notation "C" => r173RotationCoord

def inc2 (k : TreeN) := s (s k)
def inc4 (k : TreeN) := inc2 (inc2 k)
def inc6 (k : TreeN) := inc2 (inc4 k)
def inc8 (k : TreeN) := inc2 (inc6 k)
def inc10 (k : TreeN) := inc2 (inc8 k)
def inc12 (k : TreeN) := inc2 (inc10 k)


theorem equal_error (p : N) (x w : H p) (k : TreeN) (hx : x = w) :
    Q p x w ≤ cap k * E p x := by
    subst w
    rw [← r86C_haarDist_square,(r86C_haarDist_zero_iff p x x).mpr rfl,zero_mul]
    exact r84C_mul_nonneg (ofQ_le_ofQ (eps_nonneg k)) (omegaHaarCompletion_energy_nonneg p x)

theorem zero_error (p : N) (x : H p) (e : F) (k : TreeN) (he : 𝟘 ≤ e) :
    Q p x x ≤ cap k*e := by
    rw [← r86C_haarDist_square,(r86C_haarDist_zero_iff p x x).mpr rfl,zero_mul]
    exact r84C_mul_nonneg (ofQ_le_ofQ (eps_nonneg k)) he

theorem sum_error (p : N) (x y u v : H p) (e : F) (k : TreeN)
    (hx : Q p x u ≤ cap (inc2 k)*e) (hy : Q p y v ≤ cap (inc2 k)*e) :
    Q p (A p x y) (A p u v) ≤ cap k*e :=
    two_errors _ _ _ _ k (p3h_sqdist_add_bound p x u y v) hx hy

theorem neg_sqdist (p : N) (x y : H p) : Q p (G p x) (G p y) = Q p x y := by
    have hh := PrimitiveConjugateMark.signed_dist p true x y
    change d p (G p x) (G p y) = d p x y at hh
    rw [← r86C_haarDist_square,← r86C_haarDist_square,hh]

theorem difference_error (p : N) (x y u v : H p) (e : F) (k : TreeN)
    (hx : Q p x u ≤ cap (inc2 k)*e) (hy : Q p y v ≤ cap (inc2 k)*e) :
    Q p (D p x y) (D p u v) ≤ cap k*e := by
    unfold omegaHaarCompletion_difference
    apply sum_error p _ _ _ _ e k hx
    rw [neg_sqdist]
    exact hy

theorem scale_error (p : N) (x y : H p) (a e : F) (k : TreeN)
    (ha : a*a ≤ 𝟙) (hx : Q p x y ≤ cap k*e) (he : 𝟘 ≤ e) :
    Q p (S p a x) (S p a y) ≤ cap k*e := by
    rw [p3h_sqdist_scale]
    apply TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg a) hx)
    have h := TreeR.mul_le_mul_of_nonneg_left (r84C_mul_nonneg (ofQ_le_ofQ (eps_nonneg k)) he) ha
    rw [mul_one,mul_comm (ofQ (eps (K := QStar) k)*e)] at h
    exact h

theorem unit_rank_bound (p : N) (u v x : H p) (hu : B p u u = 𝟙) (hv : B p v v = 𝟙) :
    E p (rank p u v x) ≤ E p x := by
    have h := bound p u v x
    rw [← omegaHaarCompletion_pair_self p u,← omegaHaarCompletion_pair_self p v,hu,hv,one_mul,one_mul] at h
    exact h

theorem left_unit (p : N) (u e f x : H p) (hf : B p f f = 𝟙) (k : TreeN)
    (he : Q p u e ≤ cap k) :
    Q p (rank p u f x) (rank p e f x) ≤ cap k*E p x := by
    apply TreeR.le_trans (left_error p u f e x)
    rw [← omegaHaarCompletion_pair_self p f,hf,mul_one]
    exact right_le (omegaHaarCompletion_energy_nonneg p x) he

theorem right_unit (p : N) (u e f x : H p) (hf : B p f f = 𝟙) (k : TreeN)
    (he : Q p u e ≤ cap k) :
    Q p (rank p f u x) (rank p f e x) ≤ cap k*E p x := by
    apply TreeR.le_trans (right_error p f u e x)
    rw [← omegaHaarCompletion_pair_self p f,hf,mul_one]
    exact right_le (omegaHaarCompletion_energy_nonneg p x) he

theorem diagonal_unit (p : N) (u e x : H p) (hu : B p u u = 𝟙) (he : B p e e = 𝟙)
    (k : TreeN) (h : Q p u e ≤ cap (inc2 k)) :
    Q p (rank p u u x) (rank p e e x) ≤ cap k*E p x :=
    two_errors _ _ _ _ k (p3j_sqdist_triangle_bound p _ (rank p e u x) _)
      (left_unit p u e u x hu (inc2 k) h) (right_unit p u e e x he (inc2 k) h)

def proj (p : N) (u f x : H p) := A p (rank p u u x) (rank p f f x)
def rot (p : N) (u f x : H p) (q : C) :=
    A p (A p (S p q.1 (rank p u u x)) (S p (-q.2) (rank p f u x)))
        (A p (S p q.2 (rank p u f x)) (S p q.1 (rank p f f x)))

theorem projection_expr (p : N) (u f x : H p) :
    r174PlaneProjection p u f x = proj p u f x := rfl

theorem rotation_expr (p : N) (u f x : H p) (q : C) :
    r173RotationAction p u f q x = rot p u f x q := by
    apply omegaHaarCompletion_pair_ext p
    intro w
    unfold r173RotationAction rot rank r169Frame
    repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right]
    let X := PE.var TreeN.zero
    let Y := PE.var TreeN.one
    let T := PE.var TreeN.two
    let V := PE.var (s TreeN.two)
    let L := PE.var (s (s TreeN.two))
    let R := PE.var (s (s (s TreeN.two)))
    have hh : polyCheck ((X*T + -(Y*V))*L+(Y*T+X*V)*R) ((X*(T*L)+(-Y)*(V*L))+(Y*(T*R)+X*(V*R))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [q.1,q.2,B p x u,B p x f,B p w u,B p w f]) hh

theorem ambient_expr (p : N) (u f x : H p) (q : C) :
    r174AmbientRotation p u f q x = A p (D p x (proj p u f x)) (rot p u f x q) := by
    unfold r174AmbientRotation r174PlaneComplement
    rw [projection_expr,rotation_expr]

theorem unit_square (q : C) (hq : r173RotationUnit q) : q.1*q.1 ≤ 𝟙 ∧ q.2*q.2 ≤ 𝟙 := by
    obtain ⟨h1,h2⟩ := unit_abs q hq
    have hh (a : F) (h : absR a ≤ 𝟙) : a*a ≤ 𝟙 := by
      have h' := TreeR.mul_le_mul_of_nonneg_left (absR_nonneg a) h
      rw [mul_one,r85D_absR_square] at h'
      exact TreeR.le_trans h' h
    exact ⟨hh _ h1,hh _ h2⟩

theorem frame_change (p : N) (u e f x : H p) (q : C) (hq : r173RotationUnit q)
    (hu : B p u u = 𝟙) (he : B p e e = 𝟙) (hf : B p f f = 𝟙)
    (k : TreeN) (h : Q p u e ≤ cap (inc8 k)) :
    Q p (r174AmbientRotation p u f q x) (r174AmbientRotation p e f q x) ≤ cap k*E p x := by
    obtain ⟨h1,h2⟩ := unit_square q hq
    have hn : (-q.2)*(-q.2) ≤ 𝟙 := by rw [neg_mul,mul_neg,neg_neg]; exact h2
    have hp : Q p u e ≤ cap (inc6 k) := TreeR.le_trans h (ofQ_le_ofQ (eps_le_eps (TreeN.le_trans (TreeN.le_succ _) (TreeN.le_succ _))))
    have hd := diagonal_unit p u e x hu he (inc6 k) h
    have hl := left_unit p u e f x hf (inc6 k) hp
    have hr := right_unit p u e f x hf (inc6 k) hp
    have hz := zero_error p (rank p f f x) (E p x) (inc6 k) (omegaHaarCompletion_energy_nonneg p x)
    have hpr : Q p (proj p u f x) (proj p e f x) ≤ cap (inc4 k)*E p x :=
      sum_error p _ _ _ _ _ (inc4 k) hd hz
    have hc := difference_error p x (proj p u f x) x (proj p e f x) _ (inc2 k)
      (zero_error p x _ (inc4 k) (omegaHaarCompletion_energy_nonneg p x)) hpr
    have hleft := sum_error p _ _ _ _ _ (inc4 k) (scale_error p _ _ q.1 _ (inc6 k) h1 hd (omegaHaarCompletion_energy_nonneg p x))
      (scale_error p _ _ (-q.2) _ (inc6 k) hn hr (omegaHaarCompletion_energy_nonneg p x))
    have hright := sum_error p _ _ _ _ _ (inc4 k) (scale_error p _ _ q.2 _ (inc6 k) h2 hl (omegaHaarCompletion_energy_nonneg p x))
      (scale_error p _ _ q.1 _ (inc6 k) h1 hz (omegaHaarCompletion_energy_nonneg p x))
    have hrot : Q p (rot p u f x q) (rot p e f x q) ≤ cap (inc2 k)*E p x :=
      sum_error p _ _ _ _ _ (inc2 k) hleft hright
    rw [ambient_expr,ambient_expr]
    exact sum_error p _ _ _ _ _ k hc hrot

theorem coef_error (p : N) (u f x : H p) (a b : F) (hu : B p u u = 𝟙) (hf : B p f f = 𝟙) (k : TreeN)
    (h : (a + -b)*(a + -b) ≤ cap k) :
    Q p (S p a (rank p u f x)) (S p b (rank p u f x)) ≤ cap k*E p x := by
    unfold r73HaarSqDist
    rw [scale_diff,omegaHaarCompletion_energy_scale]
    apply TreeR.le_trans (right_le (omegaHaarCompletion_energy_nonneg p _) h)
    exact TreeR.mul_le_mul_of_nonneg_left (ofQ_le_ofQ (eps_nonneg k)) (unit_rank_bound p u f x hu hf)

theorem phase_change (p : N) (u f x : H p) (q q' : C)
    (hu : B p u u = 𝟙) (hf : B p f f = 𝟙) (k : TreeN) (h : chord q q' ≤ cap (inc6 k)) :
    Q p (r174AmbientRotation p u f q x) (r174AmbientRotation p u f q' x) ≤ cap k*E p x := by
    have h1 := TreeR.add_le_add_left ((q.1 + -q'.1)*(q.1 + -q'.1)) (omegaReal_square_nonneg (q.2 + -q'.2))
    rw [add_zero] at h1
    have h2 := TreeR.add_le_add_right ((q.2 + -q'.2)*(q.2 + -q'.2)) (omegaReal_square_nonneg (q.1 + -q'.1))
    rw [zero_add] at h2
    have hc : (q.1 + -q'.1)*(q.1 + -q'.1) ≤ cap (inc6 k) := TreeR.le_trans h1 h
    have hs : (q.2 + -q'.2)*(q.2 + -q'.2) ≤ cap (inc6 k) := TreeR.le_trans h2 h
    have hneg : ((-q.2) + -(-q'.2))*((-q.2) + -(-q'.2)) ≤ cap (inc6 k) := by
      have hh : ((-q.2) + -(-q'.2))*((-q.2) + -(-q'.2)) = (q.2 + -q'.2)*(q.2 + -q'.2) := by
        let X := PE.var TreeN.zero
        let Y := PE.var TreeN.one
        have hcheck : polyCheck (((-X) + -(-Y))*((-X) + -(-Y))) ((X + -Y)*(X + -Y)) = true := by decide +kernel
        exact polyCheck_sound (ρ := lookup [q.2,q'.2]) hcheck
      rw [hh]
      exact hs
    have hl := sum_error p _ _ _ _ _ (inc4 k)
      (coef_error p u u x q.1 q'.1 hu hu (inc6 k) hc)
      (coef_error p f u x (-q.2) (-q'.2) hf hu (inc6 k) hneg)
    have hr := sum_error p _ _ _ _ _ (inc4 k)
      (coef_error p u f x q.2 q'.2 hu hf (inc6 k) hs)
      (coef_error p f f x q.1 q'.1 hf hf (inc6 k) hc)
    have hrot : Q p (rot p u f x q) (rot p u f x q') ≤ cap (inc2 k)*E p x := sum_error p _ _ _ _ _ (inc2 k) hl hr
    rw [ambient_expr,ambient_expr]
    exact sum_error p _ _ _ _ _ k (zero_error p _ _ (inc2 k) (omegaHaarCompletion_energy_nonneg p x)) hrot

theorem ambient_error (p : N) (u e f x : H p) (q q' : C)
    (hq' : r173RotationUnit q') (hu : B p u u = 𝟙) (he : B p e e = 𝟙) (hf : B p f f = 𝟙)
    (k : TreeN) (h : Q p u e ≤ cap (inc10 k)) (hc : chord q q' ≤ cap (inc8 k)) :
    Q p (r174AmbientRotation p u f q x) (r174AmbientRotation p e f q' x) ≤ cap k*E p x :=
    two_errors _ _ _ _ k (p3j_sqdist_triangle_bound p _ (r174AmbientRotation p u f q' x) _)
      (phase_change p u f x q q' hu hf (inc2 k) hc)
      (frame_change p u e f x q' hq' hu he hf (inc2 k) h)

end LocalStar.Rootless.NativeMixAmbientError
