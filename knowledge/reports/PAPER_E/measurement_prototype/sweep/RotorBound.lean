import ActualReturns
import SampledBands

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
open CNNA.PaperEPrototype CNNA.PaperECalibration CNNA.IntrinsicCounter
namespace CNNA.PaperESweep

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "Q" => (ofQ quarterQ)
local notation "T" => ((𝟙 : F)+𝟙)
local notation "num" => (TreeR.natR : TreeN → F)
local notation "H" => c109Half
local notation "u" => TreeN.one
local notation "L" => TreeN.PathLE
local notation "S" => r162SqrtSevenReal
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

def seven := s (s (s (s (s TreeN.two))))

local notation "small" => (ofQ (eps (K := QStar) seven))
local notation "stepC" => (ofQ (eps (K := QStar) (s (s (s TreeN.two)))))
local notation "half" => (ofQ halfQ)
local notation "eighth" => (ofQ (eps (K := QStar) (s TreeN.two)))

theorem small_four : small+small+(small+small)=stepC := by
  rw [← ofQ_add,← ofQ_add,seven,eps_succ_add,eps_succ_add]

private theorem half_plus : half+half=(𝟙 : F) := by
  rw [← ofQ_add,half_double,ofQ_one]

private theorem step_quarter : stepC*T = Q*Q := by
  rw [left_distrib,mul_one,← ofQ_add,eps_succ_add,← ofQ_mul,quarterQ,← eps_add]
  rfl

private theorem step_eighth : stepC*(T*T) = eighth := by
  rw [← mul_assoc,step_quarter,left_distrib,mul_one,← ofQ_mul,← ofQ_add]
  rw [quarterQ,← eps_add]
  exact congrArg ofQ (eps_succ_add (s TreeN.two))

private theorem half_step : stepC ≤ half := by
  apply TreeR.ofQ_le_ofQ
  decide +kernel

private theorem scale_sub : (𝟙+half)*Q + -Q = eighth := by
  rw [right_distrib,one_mul,add_right_comm,add_neg_cancel,zero_add,← ofQ_mul]
  exact congrArg ofQ (eps_add TreeN.one TreeN.two).symm

private theorem qpos : (𝟘 : F) < Q := by
  rw [← ofQ_zero]
  exact TreeR.ofQ_lt_ofQ quarter_pos

private theorem mul_two {a b c d : F} (ha : 𝟘 ≤ a) (hd : 𝟘 ≤ d) (hac : a ≤ c) (hbd : b ≤ d) :
    a*b ≤ c*d := by
  refine TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left ha hbd) ?_
  rw [mul_comm a d,mul_comm c d]
  exact TreeR.mul_le_mul_of_nonneg_left hd hac

private theorem two_nonneg : (𝟘 : F) ≤ T := by
  have hh := TreeR.add_le_add (TreeR.le_of_lt (TreeR.zero_lt_one (K := QStar))) (TreeR.le_of_lt TreeR.zero_lt_one)
  rwa [zero_add] at hh

private theorem fst_bound {x y : F} (hu : x*x+y*y=𝟙) : x ≤ 𝟙 := by
  have hh := TreeR.add_le_add_left (x*x) (c109_mul_self_nonneg y)
  rw [add_zero,hu] at hh
  exact (r67C_abs_le_of_sq_le x 𝟙 (TreeR.le_of_lt TreeR.zero_lt_one) (by rwa [one_mul])).1

private theorem abs_snd {x y : F} (hu : x*x+y*y=𝟙) : y*y ≤ 𝟙 := by
  have hh := TreeR.add_le_add_right (y*y) (c109_mul_self_nonneg x)
  rwa [zero_add,hu] at hh

private theorem one_le {x : F} (hx : x ≤ 𝟙) : 𝟘 ≤ 𝟙+ -x := by
  have hh := TreeR.add_le_add_right (-x) hx
  rwa [add_neg_cancel] at hh

private theorem double_sub {x y : F} (hu : x*x+y*y=𝟙) :
    y*y=(𝟙+ -x)*(𝟙+x) := by
  rw [right_distrib,one_mul,left_distrib,neg_mul,mul_one,neg_mul,← add_assoc,add_assoc 𝟙 x,
    add_neg_cancel,add_zero,← hu,add_right_comm,add_neg_cancel,zero_add]

private theorem zadd (n m : TreeN) : z (n+m)=M (z n) (z m) := by
  induction n with
  | nil =>
    have hz : z o = r173RotationOne := phase_power apparatus.out o
    change z m = M (z o) (z m)
    rw [hz,r173Rotation_mul_comm,r173Rotation_mul_one]
  | cons d n ih =>
    cases d
    change z (s n + m) = M (z (s n)) (z m)
    rw [TreeN.succ_add,advance apparatus.out,advance apparatus.out,ih,r173Rotation_mul_assoc]

theorem twice (p : TreeN) (e : F) (h : 𝟙 + -(z p).1 ≤ e) :
    𝟙 + -(z (p+p)).1 ≤ e+e+(e+e) := by
  have hu : (z p).1*(z p).1+(z p).2*(z p).2=𝟙 := phase_unit apparatus.out p
  have hl := fst_bound hu
  have hh : (z p).2*(z p).2 ≤ e+e := by
    rw [double_sub hu]
    have hm := mul_two (one_le hl) two_nonneg h (TreeR.add_le_add_left 𝟙 hl)
    rwa [left_distrib e,mul_one] at hm
  have ha : z (p+p) = M (z p) (z p) := by
    exact zadd p p
  rw [ha]
  change 𝟙 + -((z p).1*(z p).1 + -((z p).2*(z p).2)) ≤ e+e+(e+e)
  rw [← hu,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]
  exact TreeR.add_le_add hh hh

private theorem axis {a b : F} (hu : a*a+b*b=𝟙) (h : 𝟙+ -a ≤ stepC) :
    half ≤ a ∧ b*b ≤ Q*Q := by
  have ha := fst_bound hu
  have ht := TreeR.add_le_add_right a (TreeR.le_trans h half_step)
  rw [add_assoc,neg_add_cancel,add_zero] at ht
  have ht' := TreeR.add_le_add_left (-half) ht
  rw [← half_plus,← add_assoc,neg_add_cancel,zero_add,← add_assoc,neg_add_cancel,zero_add] at ht'
  refine ⟨ht',?_⟩
  rw [double_sub hu,← step_quarter]
  exact mul_two (one_le ha) two_nonneg h (TreeR.add_le_add_left 𝟙 ha)

private theorem ybound {b x y : F} (hb : b*b ≤ Q*Q) (hu : x*x+y*y=𝟙) :
    b*y ≤ Q ∧ -(b*y) ≤ Q := by
  apply r67C_abs_le_of_sq_le _ _ (TreeR.le_of_lt qpos)
  rw [mul_mul_mul_comm]
  have hh := TreeR.mul_le_mul_of_nonneg_left (c109_mul_self_nonneg b) (abs_snd hu)
  rw [mul_one] at hh
  exact TreeR.le_trans hh hb

private theorem forward {a b x y : F} (ha : a*a+b*b=𝟙) (hx : x*x+y*y=𝟙) :
    (𝟙+x)*(b*(b*x+a*y)) + -((𝟙+(a*x+ -(b*y)))*(b*y)) =
      (𝟙+ -a)*((𝟙+a)*(𝟙+x)+ -(b*y)) := by
  rw [left_distrib (𝟙+ -a),← mul_assoc (𝟙+ -a),← double_sub ha]
  have he : b*b*(𝟙+x) = b*b*((x*x+y*y)+x) := by rw [hx]
  rw [he]
  let r := PE.var o
  let t := PE.var TreeN.one
  let m := PE.var TreeN.two
  let n := PE.var (s TreeN.two)
  let e := PE.one
  exact polyCheck_sound (lookup [a,b,x,y])
    (show polyCheck ((e+m)*(t*(t*m+r*n)) + -((e+(r*m + -(t*n)))*(t*n)))
      (t*t*((m*m+n*n)+m)+(e + -r)* -(t*n)) = true from by decide +kernel)

private theorem nonneg_step : (𝟘 : F) < stepC := by
  rw [← ofQ_zero]
  exact TreeR.ofQ_lt_ofQ (eps_pos _)

private theorem forward_bound {a b x y : F} (ha : a*a+b*b=𝟙) (hx : x*x+y*y=𝟙)
    (h : 𝟙+ -a ≤ stepC) (hs : Q ≤ 𝟙+x) :
    (𝟙+x)*((𝟙+(a*x + -(b*y)))*((𝟙+ -a)*stepC)) + (𝟙+(a*x + -(b*y)))*(b*y) ≤
    (𝟙+x)*(b*(b*x+a*y)) := by
  let w := 𝟙+x
  let w' := 𝟙+(a*x + -(b*y))
  have hm : w*w' ≤ T*T := by
    have hu : r173RotationNorm (M (a,b) (x,y)) = 𝟙 := by
      rw [r173Rotation_norm_mul,show r173RotationNorm (a,b) = 𝟙 from ha,
        show r173RotationNorm (x,y) = 𝟙 from hx,one_mul]
    have hr : (M (a,b) (x,y)).1 ≤ 𝟙 := fst_bound hu
    exact mul_two (TreeR.le_of_lt (TreeR.lt_of_lt_of_le qpos hs)) two_nonneg
      (TreeR.add_le_add_left 𝟙 (fst_bound hx)) (TreeR.add_le_add_left 𝟙 hr)
  have hc : stepC*(w*w') ≤ (𝟙+a)*(𝟙+x)+ -(b*y) := by
    obtain ⟨hl,hr⟩ := axis ha h
    refine TreeR.le_trans (TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt nonneg_step) hm) ?_
    rw [step_eighth,← scale_sub]
    apply TreeR.add_le_add _ (TreeR.neg_le_neg (ybound hr hx).1)
    have hh := TreeR.ofQ_lt_ofQ (eps_pos (K := QStar) TreeN.one)
    rw [ofQ_zero] at hh
    have hh' : 𝟘 ≤ 𝟙+half := by
      have hh' := TreeR.add_le_add (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt hh)
      rwa [zero_add] at hh'
    exact mul_two hh' (TreeR.le_of_lt (TreeR.lt_of_lt_of_le qpos hs)) (TreeR.add_le_add_left 𝟙 hl) hs
  have hd := TreeR.mul_le_mul_of_nonneg_left (one_le (fst_bound ha)) hc
  rw [← forward ha hx] at hd
  have hh := TreeR.add_le_add_right (w'*(b*y)) hd
  dsimp only [w,w'] at hh
  rw [add_assoc,neg_add_cancel,add_zero,← mul_assoc (𝟙+ -a),mul_comm ((𝟙+ -a)*stepC),mul_assoc] at hh
  exact hh

theorem znext (k p j : TreeN) :
    let orbit := fun n => M (z (k+n*p)) (z (s (k+n*p)))
    orbit (s j) = M (z (p+p)) (orbit j) := by
  dsimp only
  have hs : k+s j*p = p+(k+j*p) := by
    rw [TreeN.succ_mul,← TreeN.add_assoc,TreeN.add_comm k p,TreeN.add_assoc]
  rw [hs,← TreeN.add_succ,zadd p (k+j*p),zadd p (s (k+j*p)),zadd p p,
    r173Rotation_mul_assoc,r173Rotation_mul_assoc]
  rw [← r173Rotation_mul_assoc (z (k+j*p)),r173Rotation_mul_comm (z (k+j*p)) (z p),
    r173Rotation_mul_assoc]

theorem sweep_budget (p : TreeN) (h : 𝟙 + -(z p).1 ≤ small)
    (hg : 𝟘 < 𝟙 + -(z (p+p)).1) :
    ∃ B : TreeN, ∀ r : TreeN → C, (∀ j, r173RotationUnit (r j)) →
      (∀ j, r (s j) = M (z (p+p)) (r j)) →
      (∀ j, L j B → Q ≤ 𝟙 + (r j).1) → False := by
  let g := z (p+p)
  have hu : g.1*g.1+g.2*g.2=𝟙 := phase_unit apparatus.out _
  have ht := twice p _ h
  rw [small_four] at ht
  let δ := (𝟙+ -g.1)*stepC
  have hp : 𝟘 < δ := TreeR.mul_pos hg nonneg_step
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr hp : RApart δ 𝟘)
  obtain ⟨j,hj⟩ := TreeR.archimedean (d*T)
  have hc := TreeR.mul_lt_mul_of_pos_left hp hj
  rw [← mul_assoc,hd,one_mul,mul_comm δ] at hc
  have hv := TreeR.add_lt_add_right (-𝟙) hc
  rw [add_assoc 𝟙,add_neg_cancel,add_zero] at hv
  refine ⟨j,?_⟩
  intro r hr hm hb
  let w := fun n => 𝟙+(r n).1
  let Y := fun n => g.2*(r n).2
  have hw (n) (hn : L n j) : 𝟘 < w n := TreeR.lt_of_lt_of_le qpos (hb n hn)
  have hy (n) (hn : L n j) : Y n ≤ w n ∧ -(Y n) ≤ w n := by
    have hu' : (r n).1*(r n).1+(r n).2*(r n).2 = 𝟙 := hr n
    have ha := ybound (axis hu ht).2 hu'
    exact ⟨TreeR.le_trans ha.1 (hb n hn),TreeR.le_trans ha.2 (hb n hn)⟩
  have hs (n) (hn : L n j) : w n*(w (s n)*δ) + w (s n)*Y n ≤ w n*Y (s n) := by
    unfold w Y
    rw [hm]
    exact forward_bound hu (hr n) ht (hb n hn)
  have hh (n : TreeN) (hn : L n j) : w n*(num n*δ + -𝟙) ≤ Y n := by
    induction n with
    | nil =>
      change w o*((𝟘 : F)*δ + -𝟙) ≤ Y o
      rw [zero_mul,zero_add,mul_neg,mul_one]
      have h' := TreeR.neg_le_neg (hy o hn).2
      rwa [neg_neg] at h'
    | cons d n ih =>
      cases d
      change w (s n)*(num (s n)*δ + -𝟙) ≤ Y (s n)
      have hl := TreeN.le_trans (TreeN.le_succ n) hn
      have hh := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (hw (s n) hn)) (ih hl)
      have h' := TreeR.le_trans (TreeR.add_le_add_left (w n*(w (s n)*δ)) hh) (hs n hl)
      rw [mul_left_comm (w (s n)) (w n),← left_distrib,← left_distrib,
        ← add_assoc,add_comm δ] at h'
      apply TreeR.le_of_not_lt
      intro hx
      rw [← TreeN.add_one n,TreeR.natR_add,TreeR.natR_one,right_distrib (num n) 𝟙 δ,one_mul δ,TreeN.add_one] at hx
      exact TreeR.not_lt_of_le h' (TreeR.mul_lt_mul_of_pos_left (hw n hl) hx)
  have hj' := TreeN.le_refl j
  have h' := TreeR.mul_lt_mul_of_pos_left (hw j hj') hv
  rw [mul_one] at h'
  exact TreeR.not_lt_of_le (TreeR.le_trans (hh j hj') (hy j hj').1) h'

end CNNA.PaperESweep
