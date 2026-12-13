import RESEARCH_R235_RESPONSE_NONPERIODIC.R235_ResponseNonperiodic
import Phase3_0191.GenesisFoilRotationMoments

open CSR CRing TField TreeR
namespace LocalStar.Rootless

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "q" => (r234Cos,r234Sin)

def ffArcPow (v : C) : TreeN → C
    | [] => r173RotationOne
    | _::n => M v (ffArcPow v n)

theorem ff_arc_powers_agree (n : TreeN) : ffArcPow q n = r235Powers n := by
    induction n with
    | nil => rfl
    | cons h n ih =>
      change M q (ffArcPow q n) = M q (r235Powers n)
      rw [ih]

theorem ff_arc_nonresonant (m : TreeN) : ffArcPow q (s m) ≠ r173RotationOne := by
    intro h
    exact r235_positive_power_cos_ne_one m (by rw [← ff_arc_powers_agree (s m),h]; rfl)

private theorem ff_arc_mul_pair_mul (v w x y : C) :
    M (M v w) (M x y) = M (M v x) (M w y) := by
    rw [r173Rotation_mul_assoc v w, ← r173Rotation_mul_assoc w x y,
      r173Rotation_mul_comm w x,r173Rotation_mul_assoc x w y,← r173Rotation_mul_assoc v x]

theorem ff_arc_pow_mul (v w : C) (m : TreeN) :
    ffArcPow (M v w) m = M (ffArcPow v m) (ffArcPow w m) := by
    induction m with
    | nil => exact (r173Rotation_mul_one r173RotationOne).symm
    | cons h m ih =>
      change M (M v w) (ffArcPow (M v w) m) = M (M v (ffArcPow v m)) (M w (ffArcPow w m))
      rw [ih, ff_arc_mul_pair_mul]

def ffArcSeed (u : C) (n : TreeN) : C := M (r235Powers n) u

theorem ff_arc_seed_step (u : C) (n : TreeN) : ffArcSeed u (s n) = M q (ffArcSeed u n) :=
    r173Rotation_mul_assoc q (r235Powers n) u

theorem ff_arc_native_seed (p : N) (u : C) (n : TreeN) :
    r235Iter p n (r230Plane p u.1 u.2) = r230Plane p (ffArcSeed u n).1 (ffArcSeed u n).2 := by
    induction n with
    | nil =>
      have h := r173Rotation_mul_one u
      rw [r173Rotation_mul_comm] at h
      change r230Plane p u.1 u.2 = r230Plane p (M r173RotationOne u).1 (M r173RotationOne u).2
      rw [h]
    | cons v n ih =>
      cases v
      change r234T p (r235Iter p n (r230Plane p u.1 u.2)) =
        r230Plane p (ffArcSeed u (s n)).1 (ffArcSeed u (s n)).2
      rw [ih,ff_arc_seed_step]
      exact r234_T_plane p _ _

theorem ff_arc_harmonic_step (u : C) (m n : TreeN) :
    ffArcPow (ffArcSeed u (s n)) m = M (ffArcPow q m) (ffArcPow (ffArcSeed u n) m) := by
    rw [ff_arc_seed_step,ff_arc_pow_mul]

def ffArcAdd (x y : C) : C := (x.1+y.1,x.2+y.2)
def ffArcDiff (x y : C) : C := (x.1 + -y.1,x.2 + -y.2)

private theorem ff_arc_mul_add (r x y : C) : M r (ffArcAdd x y) = ffArcAdd (M r x) (M r y) := by
    apply Prod.ext
    · change r.1*(x.1+y.1) + -(r.2*(x.2+y.2)) =
        (r.1*x.1 + -(r.2*x.2)) + (r.1*y.1 + -(r.2*y.2))
      rw [left_distrib,left_distrib,neg_add,add_add_add_comm]
    · change r.2*(x.1+y.1)+r.1*(x.2+y.2) = (r.2*x.1+r.1*x.2)+(r.2*y.1+r.1*y.2)
      rw [left_distrib,left_distrib,add_add_add_comm]

private theorem ff_arc_add_diff (a b c d : C) :
    ffArcDiff (ffArcAdd a b) (ffArcAdd c d) = ffArcAdd (ffArcDiff a c) (ffArcDiff b d) := by
    apply Prod.ext
    · change (a.1+b.1)+ -(c.1+d.1) = (a.1+ -c.1)+(b.1+ -d.1)
      rw [neg_add,add_add_add_comm]
    · change (a.2+b.2)+ -(c.2+d.2) = (a.2+ -c.2)+(b.2+ -d.2)
      rw [neg_add,add_add_add_comm]

private theorem ff_arc_diff_telescope (x y z : C) :
    ffArcAdd (ffArcDiff y x) (ffArcDiff z y) = ffArcDiff z x := by
    have hh (a b c : F) : (b+ -a)+(c+ -b) = c+ -a := by
      rw [add_add_add_comm,add_comm b c,add_assoc c b (-a + -b),add_comm (-a) (-b),
        ← add_assoc b (-b) (-a),add_neg_cancel,zero_add]
    exact Prod.ext (hh x.1 y.1 z.1) (hh x.2 y.2 z.2)

def ffArcPrefix (u : C) (m : TreeN) : TreeN → C
    | [] => (𝟘,𝟘)
    | _::n => ffArcAdd (ffArcPrefix u m n) (ffArcPow (ffArcSeed u n) m)

theorem ff_arc_native_harmonic_prefix (u : C) (m n : TreeN) :
    ffArcDiff (M (ffArcPow q m) (ffArcPrefix u m n)) (ffArcPrefix u m n) =
      ffArcDiff (ffArcPow (ffArcSeed u n) m) (ffArcPow (ffArcSeed u o) m) := by
    induction n with
    | nil =>
      apply Prod.ext
      · change (_*𝟘 + -(_*𝟘))+ -𝟘 = (ffArcPow (ffArcSeed u o) m).1 + -(ffArcPow (ffArcSeed u o) m).1
        simp only [mul_zero,neg_zero,add_zero,add_neg_cancel]
      · change (_*𝟘+_*𝟘)+ -𝟘 = (ffArcPow (ffArcSeed u o) m).2 + -(ffArcPow (ffArcSeed u o) m).2
        simp only [mul_zero,neg_zero,add_zero,add_neg_cancel]
    | cons h n ih =>
      change ffArcDiff (M (ffArcPow q m) (ffArcAdd (ffArcPrefix u m n) (ffArcPow (ffArcSeed u n) m)))
        (ffArcAdd (ffArcPrefix u m n) (ffArcPow (ffArcSeed u n) m)) = _
      rw [ff_arc_mul_add,ff_arc_add_diff,ih,← ff_arc_harmonic_step u m n]
      exact ff_arc_diff_telescope _ _ _

theorem ff_arc_spectator_stays_outside (p : N) (x : H p) (h : r230J p x = Z p) (n : TreeN) :
    r230J p (r235Iter p n x) = Z p := by
    induction n with
    | nil => exact h
    | cons v n ih =>
      cases v
      exact r234_T_kernel p _ ih

theorem ff_arc_native_spectator_read (p : N) (u : C) (x : H p) (h : r230J p x = Z p)
    (n : TreeN) :
    (r229MiddleCoefficient p (r235Iter p n (A p (r230Plane p u.1 u.2) x)),
     r230SecondCoefficient p (r235Iter p n (A p (r230Plane p u.1 u.2) x))) = ffArcSeed u n := by
    have hadd (a b : H p) (m : TreeN) :
        r235Iter p m (A p a b) = A p (r235Iter p m a) (r235Iter p m b) := by
      induction m with
      | nil => rfl
      | cons v m ih =>
        cases v
        change r234T p (r235Iter p m (A p a b)) = A p (r234T p (r235Iter p m a)) (r234T p (r235Iter p m b))
        rw [ih,r234_T_add]
    rw [hadd,ff_arc_native_seed]
    let t := ffArcSeed u n
    let y := r235Iter p n x
    have hy := (r230_J_kernel_orthogonal p y).mp (ff_arc_spectator_stays_outside p x h n)
    have hread := r230_plane_injective p _ _ _ _ (r230_support_on_plane p t.1 t.2)
    apply Prod.ext
    · change r229MiddleCoefficient p (A p (r230Plane p t.1 t.2) y) = t.1
      unfold r229MiddleCoefficient
      rw [omegaHaarCompletion_pair_add_left,hy.1,add_zero]
      exact hread.1
    · change r230SecondCoefficient p (A p (r230Plane p t.1 t.2) y) = t.2
      unfold r230SecondCoefficient
      rw [omegaHaarCompletion_pair_add_left,hy.2,add_zero]
      exact hread.2

theorem ff_arc_affine_weight_unique (f : F → F) (h0 : f 𝟘 = 𝟘) (h1 : f 𝟙 = 𝟙)
    (mix : ∀ w : F, 𝟘 ≤ w → w ≤ 𝟙 →
      f (w*𝟙+(𝟙+ -w)*𝟘) = w*f 𝟙+(𝟙+ -w)*f 𝟘)
    (w : F) (hw₀ : 𝟘 ≤ w) (hw₁ : w ≤ 𝟙) : f w = w := by
    have hh := mix w hw₀ hw₁
    rw [h1,h0,mul_one,mul_zero,add_zero] at hh
    exact hh

theorem ff_arc_native_seed_unit (u : C) (h : r173RotationUnit u) (n : TreeN) :
    r173RotationUnit (ffArcSeed u n) := by
    induction n with
    | nil =>
      change r173RotationUnit (M r173RotationOne u)
      exact r173Rotation_mul_unit _ _ r173Rotation_one_unit h
    | cons v n ih =>
      cases v
      change r173RotationUnit (ffArcSeed u (s n))
      rw [ff_arc_seed_step]
      exact r173Rotation_mul_unit _ _ r234_rotation_unit ih

def ffArcDot (x y : C) : F := x.1*y.1+x.2*y.2

theorem ff_arc_common_frequency_dot_fixed (u v : C) (n : TreeN) :
    ffArcDot (ffArcSeed u n) (ffArcSeed v n) = ffArcDot (ffArcSeed u o) (ffArcSeed v o) := by
    induction n with
    | nil => rfl
    | cons c n ih =>
      cases c
      change ffArcDot (ffArcSeed u (s n)) (ffArcSeed v (s n)) = _
      rw [ff_arc_seed_step,ff_arc_seed_step]
      unfold ffArcDot
      change ((q.1*(ffArcSeed u n).1 + -(q.2*(ffArcSeed u n).2))*
        (q.1*(ffArcSeed v n).1 + -(q.2*(ffArcSeed v n).2))+
        (q.2*(ffArcSeed u n).1+q.1*(ffArcSeed u n).2)*
        (q.2*(ffArcSeed v n).1+q.1*(ffArcSeed v n).2)) = _
      rw [r173Rotation_dot_identity,r234_rotation_unit,one_mul]
      exact ih

theorem ff_arc_weight_bounds_cross (l r ll lu rl ru : F)
    (hl : 𝟘 ≤ ll) (hr : 𝟘 ≤ rl)
    (hll : ll ≤ l) (hlu : l ≤ lu) (hrl : rl ≤ r) (hru : r ≤ ru) :
    ll*(l+r) ≤ l*(ll+ru) ∧ l*(lu+rl) ≤ lu*(l+r) := by
    have hln := TreeR.le_trans hl hll
    have hrn := TreeR.le_trans hr hrl
    have hrun := TreeR.le_trans hrn hru
    have hc₁ := TreeR.mul_le_mul_of_nonneg_left hl hru
    have hc₂ := TreeR.mul_le_mul_of_nonneg_left hrun hll
    rw [mul_comm ru ll,mul_comm ru l] at hc₂
    have hc₃ := TreeR.mul_le_mul_of_nonneg_left hln hrl
    have hc₄ := TreeR.mul_le_mul_of_nonneg_left hrn hlu
    rw [mul_comm r l,mul_comm r lu] at hc₄
    constructor
    · rw [left_distrib,left_distrib,mul_comm ll l]
      exact TreeR.add_le_add (TreeR.le_refl _) (TreeR.le_trans hc₁ hc₂)
    · rw [left_distrib,left_distrib,mul_comm l lu]
      exact TreeR.add_le_add (TreeR.le_refl _) (TreeR.le_trans hc₃ hc₄)

open LocalStar.PolyId

def ffArcPortCoordinate (a t : F) : C := (a,-(r234D*t))

private def xa : PE := PE.var o
private def xt : PE := PE.var (s o)
private def xc : PE := PE.var (s (s o))
private def xd : PE := PE.var (s (s (s o)))
private def xe : PE := PE.var (s (s (s (s o))))

private theorem ff_arc_port_real_cert :
    polyCheck (xa*xc+xt*(xe*(xd*xd))) (xc*xa + -((xe*xd)*(-(xd*xt)))) = true := by decide +kernel

private theorem ff_arc_port_imag_cert :
    polyCheck (-(xd*(xa*(-xe)+xt*xc))) ((xe*xd)*xa+xc*(-(xd*xt))) = true := by decide +kernel

theorem ff_arc_native_port_step (g : FFLateralSite) (h : g.arity = o) (a t : F) :
    ffArcPortCoordinate (ffDRPEmit g TreeN.one a t) (ffDRPNext g TreeN.one a t) =
      M q (ffArcPortCoordinate a t) := by
    have hl : ffRecordAngle g TreeN.one = r229L := ff_record_binary_ternary_angle g h
    have hc : ffRecordSelfAmplitude g TreeN.one = r234Cos := by unfold ffRecordSelfAmplitude; rw [hl]
    apply Prod.ext
    · change ffDRPEmit g TreeN.one a t = r234Cos*a + -(r234Sin*(-(r234D*t)))
      unfold ffDRPEmit
      rw [hl,hc,← r234_inverse_square]
      exact polyCheck_sound (ρ := lookup [a,t,r234Cos,r234D,omegaRealTwo]) ff_arc_port_real_cert
    · change -(r234D*ffDRPNext g TreeN.one a t) = r234Sin*a+r234Cos*(-(r234D*t))
      unfold ffDRPNext
      rw [hc]
      exact polyCheck_sound (ρ := lookup [a,t,r234Cos,r234D,omegaRealTwo]) ff_arc_port_imag_cert

theorem ff_arc_native_port_orbit (g : FFLateralSite) (h : g.arity = o) (a t : F) (n : TreeN) :
    let x := ffFoilSeedCoords g TreeN.one a t n
    ffArcPortCoordinate x.1 x.2 = ffArcSeed (ffArcPortCoordinate a t) n := by
    dsimp only
    induction n with
    | nil =>
      change ffArcPortCoordinate a t = M r173RotationOne (ffArcPortCoordinate a t)
      rw [r173Rotation_mul_comm,r173Rotation_mul_one]
    | cons hd n ih =>
      let x := ffFoilSeedCoords g TreeN.one a t n
      change ffArcPortCoordinate (ffDRPEmit g TreeN.one x.1 x.2) (ffDRPNext g TreeN.one x.1 x.2) =
        ffArcSeed (ffArcPortCoordinate a t) (s n)
      rw [ff_arc_native_port_step g h,ff_arc_seed_step]
      exact congrArg (M q) ih

theorem ff_arc_native_port_unit (p : N) (g : FFLateralSite) (h : g.arity = o)
    (a t : F) :
    omegaHaarCompletion_energy p (ffFoilSeedState p g TreeN.one a t) =
      r173RotationNorm (ffArcPortCoordinate a t) := by
    have hf : TreeN.PathLE g.arity TreeN.one := by rw [h]; decide
    rw [(ff_foil_rotation_native_energies p g TreeN.one hf a t).1]
    have hl : ffRecordAngle g TreeN.one = r229L := ff_record_binary_ternary_angle g h
    rw [hl,← r234_inverse_square]
    change a*a+(t*t)*(r234D*r234D) = a*a+(-(r234D*t))*(-(r234D*t))
    rw [neg_mul,mul_neg,neg_neg,mul_mul_mul_comm r234D t r234D t,mul_comm (r234D*r234D) (t*t)]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_arc_powers_agree
#print axioms LocalStar.Rootless.ff_arc_nonresonant
#print axioms LocalStar.Rootless.ff_arc_pow_mul
#print axioms LocalStar.Rootless.ff_arc_seed_step
#print axioms LocalStar.Rootless.ff_arc_native_seed
#print axioms LocalStar.Rootless.ff_arc_harmonic_step
#print axioms LocalStar.Rootless.ff_arc_native_harmonic_prefix
#print axioms LocalStar.Rootless.ff_arc_spectator_stays_outside
#print axioms LocalStar.Rootless.ff_arc_native_spectator_read
#print axioms LocalStar.Rootless.ff_arc_affine_weight_unique
#print axioms LocalStar.Rootless.ff_arc_native_seed_unit
#print axioms LocalStar.Rootless.ff_arc_common_frequency_dot_fixed
#print axioms LocalStar.Rootless.ff_arc_weight_bounds_cross
#print axioms LocalStar.Rootless.ff_arc_native_port_step
#print axioms LocalStar.Rootless.ff_arc_native_port_orbit
#print axioms LocalStar.Rootless.ff_arc_native_port_unit
