import Phase3_0270.TinyBounds

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype.Stereo

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "Q" => (ofQ quarterQ)
local notation "T" => ((𝟙 : F)+𝟙)
local notation "num" => (TreeR.natR : TreeN → F)

def seven := s (s (s (s (s TreeN.two))))

local notation "small" => (ofQ (eps (K := QStar) seven))
local notation "stepC" => (ofQ (eps (K := QStar) (s (s (s TreeN.two)))))
local notation "half" => (ofQ halfQ)
local notation "eighth" => (ofQ (eps (K := QStar) (s TreeN.two)))

private theorem small_four : small+small+(small+small)=stepC := by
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

private theorem near_turn (p : TreeN) (h : 𝟙 + -(z p).1 ≤ small) :
    𝟙 + -(z (p+p)).1 ≤ stepC := by
  have hu : (z p).1*(z p).1+(z p).2*(z p).2=𝟙 := phase_unit apparatus.out p
  have hl := fst_bound hu
  have hh : (z p).2*(z p).2 ≤ small+small := by
    rw [double_sub hu]
    have hm := mul_two (one_le hl) two_nonneg h (TreeR.add_le_add_left 𝟙 hl)
    rwa [left_distrib small,mul_one] at hm
  have ha : z (p+p) = M (z p) (z p) := by
    exact zadd p p
  rw [ha]
  change 𝟙 + -((z p).1*(z p).1 + -((z p).2*(z p).2)) ≤ stepC
  rw [← hu,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,← small_four]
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

private theorem no_ascent (w Y : TreeN → F) (δ : F) (hp : 𝟘 < δ)
    (hw : ∀ j, 𝟘 < w j) (hy : ∀ j, Y j ≤ w j ∧ -(Y j) ≤ w j)
    (hs : ∀ j, w j*(w (s j)*δ) + w (s j)*Y j ≤ w j*Y (s j)) : False := by
  have hh (j : TreeN) : w j*(num j*δ + -𝟙) ≤ Y j := by
    induction j with
    | nil =>
      change w o*((𝟘 : F)*δ + -𝟙) ≤ Y o
      rw [zero_mul,zero_add,mul_neg,mul_one]
      have h := TreeR.neg_le_neg (hy o).2
      rwa [neg_neg] at h
    | cons d j ih =>
      cases d
      change w (s j)*(num (s j)*δ + -𝟙) ≤ Y (s j)
      have h := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt (hw (s j))) ih
      have g := TreeR.le_trans (TreeR.add_le_add_left (w j*(w (s j)*δ)) h) (hs j)
      rw [mul_left_comm (w (s j)) (w j),← left_distrib,← left_distrib,
        ← add_assoc,add_comm δ] at g
      apply TreeR.le_of_not_lt
      intro hx
      rw [← TreeN.add_one j,TreeR.natR_add,TreeR.natR_one,right_distrib,one_mul,TreeN.add_one] at hx
      exact TreeR.not_lt_of_le g (TreeR.mul_lt_mul_of_pos_left (hw j) hx)
  obtain ⟨d,hd⟩ := TreeR.exists_inv_of_apart (Or.inr hp : RApart δ 𝟘)
  obtain ⟨j,hj⟩ := TreeR.archimedean (d*T)
  have hc := TreeR.mul_lt_mul_of_pos_left hp hj
  rw [← mul_assoc,hd,one_mul,mul_comm δ] at hc
  have hv := TreeR.add_lt_add_right (-𝟙) hc
  rw [add_assoc 𝟙,add_neg_cancel,add_zero] at hv
  have h := TreeR.mul_lt_mul_of_pos_left (hw j) hv
  rw [mul_one] at h
  exact TreeR.not_lt_of_le (TreeR.le_trans (hh j) (hy j).1) h

private theorem indep (p : TreeN) (hp : TreeN.PathLT o p) :
    (z (p+p)).1 ≠ 𝟙 := by
  cases p with
  | nil => exact False.elim (TreeN.lt_irrefl o hp)
  | cons d n =>
    cases d
    change (z (s n + s n)).1 ≠ 𝟙
    rw [TreeN.succ_add,z,phase_power apparatus.out]
    exact cr1aef_no_positive_return o _

private theorem znext (k p j : TreeN) :
    let orbit := fun n => M (z (k+n*p)) (z (s (k+n*p)))
    orbit (s j) = M (z (p+p)) (orbit j) := by
  dsimp only
  have hs : k+s j*p = p+(k+j*p) := by
    rw [TreeN.succ_mul,← TreeN.add_assoc,TreeN.add_comm k p,TreeN.add_assoc]
  rw [hs,← TreeN.add_succ,zadd p (k+j*p),zadd p (s (k+j*p)),zadd p p,
    r173Rotation_mul_assoc,r173Rotation_mul_assoc]
  rw [← r173Rotation_mul_assoc (z (k+j*p)),r173Rotation_mul_comm (z (k+j*p)) (z p),
    r173Rotation_mul_assoc]

private theorem left_limit {n : TreeN} (h : ElasticPort.shift n ≤ 𝟘) : Q ≤ 𝟙+v n := by
  have hm := TreeR.mul_le_mul_of_nonneg_left (TreeR.le_of_lt r162SqrtSevenReal_pos) h
  rw [ElasticPort.summed,mul_zero] at hm
  have ht := TreeR.add_le_add_right (v n) hm
  rw [add_assoc,neg_add_cancel,add_zero,zero_add] at ht
  have hc : cl104C o = ofQ phaseC := binary_first
  have hs : 𝟙+cl104C o = Q := by
    rw [hc,phaseC,ofQ_neg,← ofQ_one,← quarter_complement,ofQ_add,add_assoc,add_neg_cancel,add_zero]
  rw [← hs]
  exact TreeR.add_le_add_left 𝟙 ht

theorem escape_shift (k p : TreeN) (hp : TreeN.PathLT o p) (h : 𝟙 + -(z p).1 ≤ small) :
    ¬ (∀ j : TreeN, ElasticPort.shift (k+j*p) ≤ 𝟘) := by
  intro hc
  let g := z (p+p)
  let r := fun j => M (z (k+j*p)) (z (s (k+j*p)))
  have hu : g.1*g.1+g.2*g.2=𝟙 := phase_unit apparatus.out _
  have ht := near_turn p h
  have hh : 𝟘 < 𝟙 + -g.1 → False := by
    intro hp'
    let w := fun j => 𝟙+(r j).1
    let Y := fun j => g.2*(r j).2
    have hw (j) : Q ≤ w j := left_limit (hc j)
    have hr (j) : (r j).1*(r j).1+(r j).2*(r j).2 = 𝟙 := by
      change r173RotationNorm (r j) = 𝟙
      have ha (n : TreeN) : r173RotationNorm (z n) = 𝟙 := phase_unit apparatus.out _
      unfold r
      rw [r173Rotation_norm_mul,ha,ha,one_mul]
    apply no_ascent w Y _ (TreeR.mul_pos hp' nonneg_step)
      (fun j => TreeR.lt_of_lt_of_le qpos (hw j))
    · intro j
      have hb := ybound (axis hu ht).2 (hr j)
      exact ⟨TreeR.le_trans hb.1 (hw j),TreeR.le_trans hb.2 (hw j)⟩
    · intro j
      have hm : r (s j) = M g (r j) := znext k p j
      unfold w Y
      rw [hm]
      exact forward_bound hu (hr j) ht (hw j)
  have he := TreeR.le_antisymm (one_le (fst_bound hu)) (TreeR.le_of_not_lt hh)
  have hm := congrArg (fun x : F => x+g.1) he
  rw [zero_add,add_assoc,neg_add_cancel,add_zero] at hm
  exact indep p hp hm

def dev (k : TreeN) := increment false ideal (turn ideal k)

theorem shift_eq (k : TreeN) : ElasticPort.shift k = dev (s k) := by
  have hh := endpoints false ideal (s k)
  rw [ideal_history,ideal_unit,mul_one] at hh
  unfold ElasticPort.shift
  change eval (weightPrefix (feed false) (s k)) + -halfMeasure (s k) = _
  rw [hh,add_right_comm,add_neg_cancel,zero_add]
  rfl

theorem escape (k p : TreeN) (hp : TreeN.PathLT o p) (h : 𝟙 + -(z p).1 ≤ small) :
    ¬ (∀ j : TreeN, increment false ideal (turn ideal (s (k+j*p))) ≤ 𝟘) := by
  intro hz
  exact escape_shift k p hp h (fun j => by rw [shift_eq]; exact hz j)

open ReturnStep
local notation "R" => ffFoilAdjacentCoord o
local notation "O" => r173RotationOne
local notation "I" => r173RotationInv
local notation "S" => r162SqrtSevenReal

private def vector (k : TreeN) := M (I R) (z (k+k))

private theorem z_u (k : TreeN) : r173RotationUnit (z k) := phase_unit apparatus.out k

private theorem product_u {x y : C} (hx : r173RotationUnit x) (hy : r173RotationUnit y) :
    r173RotationUnit (M x y) := by
  change r173RotationNorm (M x y) = 𝟙
  rw [r173Rotation_norm_mul,show r173RotationNorm x = 𝟙 from hx,
    show r173RotationNorm y = 𝟙 from hy,mul_one]

private theorem vector_u (k : TreeN) : r173RotationUnit (vector k) :=
  product_u (r173Rotation_inv_unit R (c109_coord_unit o apparatus.out)) (z_u _)

private theorem vector_next (k : TreeN) : vector (s k) = z (k + s k) := by
  rw [vector,TreeN.succ_add,advance apparatus.out,← r173Rotation_mul_assoc,
    r173Rotation_mul_comm (I R),r173Rotation_mul_inv R (c109_coord_unit o apparatus.out),
    r173Rotation_mul_comm,r173Rotation_mul_one]

theorem projected (k : TreeN) :
    S*dev k = cl104C o + -(vector k).1 := by
  cases k with
  | nil =>
    have hz : z o = O := phase_power apparatus.out o
    change S*dev o = cl104C o + -(vector o).1
    rw [dev,turn_zero,increment,add_neg_cancel,mul_zero,vector,TreeN.zero_add,hz,r173Rotation_mul_one]
    exact (add_neg_cancel _).symm
  | cons t k =>
    cases t
    change S*dev (s k) = cl104C o + -(vector (s k)).1
    rw [← shift_eq,ElasticPort.summed,vector_next,zadd]
    rfl

private theorem vector_add (k p : TreeN) :
    vector (k+p)=M (z p) (M (z p) (vector k)) := by
  have ha : k+p+(k+p) = (k+k)+(p+p) := by
    rw [TreeN.add_assoc k p,← TreeN.add_assoc p k,TreeN.add_comm p k,TreeN.add_assoc k p,
      TreeN.add_assoc k k]
  unfold vector
  rw [ha,zadd (k+k) (p+p),← r173Rotation_mul_assoc,r173Rotation_mul_comm,zadd p p,
    r173Rotation_mul_assoc (z p)]

private theorem vector_pair (k : TreeN) :
    vector k = M (z (k+TreeN.two)) (M (z (k+TreeN.two)) (I (vector (s TreeN.two)))) := by
  let c := vector (s TreeN.two)
  have he : M (vector k) c = z ((k+TreeN.two)+(k+TreeN.two)) := by
    have ha : (k+TreeN.two)+(k+TreeN.two) = (k+k)+(TreeN.two+TreeN.two) := by
      rw [TreeN.add_assoc k TreeN.two,← TreeN.add_assoc TreeN.two k,TreeN.add_comm TreeN.two k,
        TreeN.add_assoc k TreeN.two,TreeN.add_assoc k k]
    unfold c
    rw [vector_next,TreeN.add_succ,vector,r173Rotation_mul_assoc,← zadd,TreeN.add_succ,
      advance apparatus.out,← r173Rotation_mul_assoc,r173Rotation_mul_comm (I R),
      r173Rotation_mul_inv R (c109_coord_unit o apparatus.out),
      r173Rotation_mul_comm,r173Rotation_mul_one,ha]
  have hs := congrArg (fun x => M x (I c)) he
  rw [r173Rotation_mul_assoc,r173Rotation_mul_inv c (vector_u _),r173Rotation_mul_one,
    zadd (k+TreeN.two),r173Rotation_mul_assoc] at hs
  exact hs

private theorem displacement {p : TreeN} {e : F} (h : Near p e) (u : C)
    (hu : r173RotationUnit u) : Tiny ((M (z p) u).1 + -u.1) (e+e) := by
  obtain ⟨hl,hr,ht,hb⟩ := CNNA.PaperFNativeSampling.unit_coord_bounds u hu
  have inv {x : F} (hx : -x ≤ 𝟙) : -(𝟙 : F) ≤ x := by
    have hh := TreeR.neg_le_neg hx
    rwa [neg_neg] at hh
  have hm := (h.1.times ⟨inv hr,hl⟩).minus (h.2.times ⟨inv hb,ht⟩)
  change Tiny ((z p).1*u.1 + -((z p).2*u.2) + -u.1) (e+e)
  rwa [right_distrib,neg_mul,one_mul,add_right_comm] at hm

private theorem scale_down {x y e : F} (he : 𝟘 ≤ e)
    (h : S*x + -(S*y) ≤ e+e) : x ≤ y+e := by
  have h1 := TreeR.mul_le_mul_of_nonneg_left he (TreeR.le_of_lt root_gt_two)
  rw [left_distrib,mul_one,mul_comm e] at h1
  have hm := TreeR.add_le_add_right (S*y) (TreeR.le_trans h h1)
  rw [add_assoc,neg_add_cancel,add_zero,add_comm (S*e),← left_distrib] at hm
  exact TreeR.le_of_not_lt (fun hf =>
    TreeR.not_lt_of_le hm (TreeR.mul_lt_mul_of_pos_left r162SqrtSevenReal_pos hf))

private theorem transfer (p : TreeN) (e : F)
    (h1 : 𝟙 + -(z p).1 ≤ e) (h2 : (z p).2 ≤ e) (h3 : -(z p).2 ≤ e)
    (k l : TreeN) (u : C) (hu : r173RotationUnit u)
    (hv : vector k = M (z p) (M (z p) u)) (hw : (vector l).1 = u.1) :
    dev k ≤ dev l + (e+e) ∧ dev l ≤ dev k + (e+e) := by
  have ht : Near p e := by
    have hh := TreeR.neg_le_neg h1
    rw [neg_add,neg_neg,add_comm (-𝟙)] at hh
    have hy := TreeR.neg_le_neg h3
    rw [neg_neg] at hy
    refine ⟨⟨hh,?_⟩,hy,h2⟩
    have hn := pos_of_tiny (x := (z p).2) (r := e) ⟨hy,h2⟩
    have hx := TreeR.add_le_add_right (-𝟙) (z_tiny p).1.2
    rw [add_neg_cancel] at hx
    exact TreeR.le_trans hx hn
  have hd := (displacement ht (M (z p) u) (product_u (z_u p) hu)).plus (displacement ht u hu)
  rw [← hv,← hw,add_assoc,← add_assoc (-_),neg_add_cancel,zero_add] at hd
  have hn := pos_of_tiny (displacement ht u hu)
  constructor
  · apply scale_down hn
    rw [projected,projected,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add]
    have hm := hd.negate.2
    rwa [neg_add,neg_neg] at hm
  · apply scale_down hn
    rw [projected,projected,neg_add,neg_neg,add_add_add_comm,add_neg_cancel,zero_add,add_comm (-_)]
    exact hd.2

theorem shift_bound (k p : TreeN) (e : F)
    (h1 : 𝟙 + -(z p).1 ≤ e) (h2 : (z p).2 ≤ e) (h3 : -(z p).2 ≤ e) :
    dev (k+p) ≤ dev k + (e+e) ∧ dev k ≤ dev (k+p) + (e+e) :=
  transfer p e h1 h2 h3 (k+p) k (vector k) (vector_u _) (vector_add k p) rfl

theorem minus_two (k : TreeN) (e : F)
    (h1 : 𝟙 + -(z (k+TreeN.two)).1 ≤ e)
    (h2 : (z (k+TreeN.two)).2 ≤ e) (h3 : -(z (k+TreeN.two)).2 ≤ e) :
    dev k ≤ dev (s TreeN.two) + (e+e) ∧ dev (s TreeN.two) ≤ dev k + (e+e) :=
  transfer (k+TreeN.two) e h1 h2 h3 k (s TreeN.two) (I (vector (s TreeN.two)))
    (r173Rotation_inv_unit _ (vector_u _)) (vector_pair k) rfl

end CNNA.PaperEPrototype.Stereo
