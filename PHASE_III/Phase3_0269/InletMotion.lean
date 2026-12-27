import Phase3_0269.SixArmInput

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.SixArm
namespace CNNA.InletMotion

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "U" => r173RotationOne
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "a" => cl104A
local notation "q" => cl104Beta
local notation "rot" => JointStep.rotor

def scaled (t : F) (z : C) := M (creal t) z
def free (b : TreeN) (u : C) := scaled (a b) u
def driven (b : TreeN) (u x w : C) := (JointStep.collision b u (x,w)).1

theorem scalar_norm (t : F) (z : C) : D (scaled t z) = (t*t)*D z := by
    rw [scaled,r173Rotation_norm_mul]
    exact congrArg (fun y => y * D z) (c106_scalar_norm t)

theorem sub_left (x y z : C) : M x (csub y z) = csub (M x y) (M x z) := by
    change M x (cadd y (cneg z)) = cadd (M x y) (cneg (M x z))
    rw [cmul_add,cmul_neg]

theorem sub_right (x y z : C) : M (csub x y) z = csub (M x z) (M y z) := by
    rw [r173Rotation_mul_comm,sub_left,r173Rotation_mul_comm z x,r173Rotation_mul_comm z y]

theorem form (b : TreeN) (u x w : C) :
        driven b u x w = M u (csub (scaled (a b) x) (scaled (q b) w)) := by
    unfold driven scaled
    rw [creal_scale,creal_scale]
    rfl

theorem deficit (b : TreeN) (u x w : C) :
        csub (M (free b u) x) (driven b u x w) = M u (scaled (q b) w) := by
    rw [form,free,scaled,r173Rotation_mul_comm (creal (a b)) u,r173Rotation_mul_assoc]
    rw [← sub_left]
    apply congrArg (M u)
    change csub (scaled (a b) x) (csub (scaled (a b) x) (scaled (q b) w)) = _
    generalize scaled (a b) x = v
    generalize scaled (q b) w = z
    apply Prod.ext
    · change v.1+ -(v.1+ -z.1) = z.1
      rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    · change v.2+ -(v.2+ -z.2) = z.2
      rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]

theorem effort (b : TreeN) (u x w : C) (hu : r173RotationUnit u) :
        D (csub (M (free b u) x) (driven b u x w)) = q b*q b*D w := by
    change D u = 𝟙 at hu
    rw [deficit,r173Rotation_norm_mul,hu,one_mul,scalar_norm]

theorem chord (t : F) (u v : C) (hu : r173RotationUnit u) (hv : r173RotationUnit v) :
        D (csub (scaled t u) v) = (𝟙+ -t)*(𝟙+ -t) + t*D (csub u v) := by
    have aux (x y : F) :
            (t*x+ -y)*(t*x+ -y) = (t*t+ -t)*(x*x)+(𝟙+ -t)*(y*y)+t*((x+ -y)*(x+ -y)) := by
        let T := PE.var o
        let X := PE.var (s o)
        let Y := PE.var (s (s o))
        exact polyCheck_sound (lookup [t,x,y]) (show polyCheck ((T*X+ -Y)*(T*X+ -Y))
            ((T*T+ -T)*(X*X)+(PE.one+ -T)*(Y*Y)+T*((X+ -Y)*(X+ -Y))) = true from by decide +kernel)
    rw [scaled,creal_scale]
    change (t*u.1+ -v.1)*(t*u.1+ -v.1)+(t*u.2+ -v.2)*(t*u.2+ -v.2) = _
    change u.1*u.1+u.2*u.2 = 𝟙 at hu
    change v.1*v.1+v.2*v.2 = 𝟙 at hv
    rw [aux,aux,add_add_add_comm,add_add_add_comm ((t*t+ -t)*(u.1*u.1)),← left_distrib,hu,
        ← left_distrib,hv,← left_distrib,mul_one,mul_one]
    have hn : (t*t+ -t)+(𝟙+ -t) = (𝟙+ -t)*(𝟙+ -t) := by
        let T := PE.var o
        exact polyCheck_sound (lookup [t]) (show polyCheck ((T*T+ -T)+(PE.one+ -T))
            ((PE.one+ -T)*(PE.one+ -T)) = true from by decide +kernel)
    rw [hn]
    rfl

theorem hold_cost (b : TreeN) (u v x w : C) (hu : r173RotationUnit u) (hv : r173RotationUnit v)
        (hh : driven b u x w = M v x) :
        q b*q b*D w = ((𝟙+ -a b)*(𝟙+ -a b)+a b*D (csub u v))*D x := by
    rw [← effort b u x w hu,hh,← sub_right,r173Rotation_norm_mul,free,chord _ _ _ hu hv]

variable (p : N) (c : Site) (b : TreeN) (u : C)

theorem native_cost (x : V p) (v : C) (hu : r173RotationUnit u) (hv : r173RotationUnit v)
        (hh : bank p c (step p c b u x) = M v (bank p c x)) :
        q b*q b*D (inlet p c x o) =
            ((𝟙+ -a b)*(𝟙+ -a b)+a b*D (csub u v))*D (bank p c x) := by
    rw [read_bank] at hh
    exact hold_cost b u v _ _ hu hv hh

theorem free_transfer (x : V p) (hu : r173RotationUnit u) (k j : TreeN) :
        tape p c (path p c b u x (j ++ s k)) j = tape p c (path p c b u x (s k)) o := by
    change (read p c (path p c b u x (j ++ s k))).stored j =
        (read p c (path p c b u x (s k))).stored o
    rw [read_path p c b u hu,read_path p c b u hu]
    exact JointStep.protected_pulse _ _ _ _ _

def quarter (x : C) : C := (-x.2,x.1)

theorem quarter_energy (x : C) : D (quarter x) = D x := by
    change -x.2 * -x.2+x.1*x.1 = x.1*x.1+x.2*x.2
    rw [r67C_id7,add_comm]

theorem stationary (x : C) : driven b (rot b) x (quarter x) = x := by
    rw [form]
    have h : csub (scaled (a b) x) (scaled (q b) (quarter x)) = M (r173RotationInv (rot b)) x := by
        rw [scaled,scaled,creal_scale,creal_scale]
        apply Prod.ext
        · change a b*x.1+ -(q b* -x.2) = a b*x.1+ -(-q b*x.2)
          rw [mul_neg,neg_mul]
        · change a b*x.2+ -(q b*x.1) = -q b*x.1+a b*x.2
          rw [neg_mul,add_comm]
    rw [h,JointStep.cancel_turn _ (JointStep.rotor_unit _)]

theorem cost_stationary (x w : C) (hx : driven b (rot b) x w = x) : D w = D x := by
    have hc := effort b (rot b) x w (JointStep.rotor_unit b)
    have hd := effort b (rot b) x (quarter x) (JointStep.rotor_unit b)
    rw [stationary,quarter_energy] at hd
    rw [hx,hd] at hc
    have hp : 𝟘 < q b*q b := by
        rw [cl104_beta_sq_rational,← ofQ_zero]
        exact ofQ_lt_ofQ (cl104_beta_sq_pos b)
    have hq : q b*q b*(D w+ -D x) = 𝟘 := by
        rw [left_distrib,mul_neg,hc,add_neg_cancel]
    have hz := (CNNA.PaperFO6Concurrent.positive_cancel _ _ hp).mp hq
    have h := congrArg (fun y => y+D x) hz
    rw [add_assoc,neg_add_cancel,add_zero,zero_add] at h
    exact h

def feed (x w : C) : V p := three p c x w czero czero

theorem feed_data (x w : C) :
        bank p c (feed p c x w) = x ∧ inlet p c (feed p c x w) o = w ∧
        tape p c (feed p c x w) = (fun _ => czero) := by
    have hh := read_three p c x w czero czero
    exact ⟨congrArg JointStep.State.x hh,congrArg (fun v => v.inlet o) hh,congrArg JointStep.State.stored hh⟩

theorem feed_step (x w : C) :
        bank p c (step p c b u (feed p c x w)) = driven b u x w := by
    rw [read_bank,(feed_data p c x w).1,(feed_data p c x w).2.1]
    rfl

theorem hold_first (x : C) :
        bank p c (step p c b (rot b) (feed p c x (quarter x))) = x := by
    rw [feed_step,stationary]

theorem native_stationary (x : V p) (hx : bank p c (step p c b (rot b) x) = bank p c x) :
        D (inlet p c x o) = D (bank p c x) := by
    rw [read_bank] at hx
    exact cost_stationary b _ _ hx

def aim (x y : C) : C := csub (scaled (a b) x) (M (r173RotationInv u) y)

theorem steer (x y : C) (hu : r173RotationUnit u) :
        driven b u (scaled (q b) x) (aim b u x y) = scaled (q b) y := by
    rw [form,aim]
    have ht (z w : C) : csub z (csub z w) = w := by
        apply Prod.ext
        · change z.1+ -(z.1+ -w.1) = w.1
          rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
        · change z.2+ -(z.2+ -w.2) = w.2
          rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
    unfold scaled
    rw [← r173Rotation_mul_assoc,r173Rotation_mul_comm (creal (a b)) (creal (q b)),
        r173Rotation_mul_assoc,← sub_left,ht,← r173Rotation_mul_assoc,
        r173Rotation_mul_comm u (creal (q b)),r173Rotation_mul_assoc,JointStep.cancel_turn u hu]

theorem native_steer (x y : C) (hu : r173RotationUnit u) :
        bank p c (step p c b u (feed p c (scaled (q b) x) (aim b u x y))) = scaled (q b) y := by
    rw [feed_step,steer _ _ _ _ hu]

theorem steering_turn (x v : C) (hu : r173RotationUnit u) (hv : r173RotationUnit v) :
        D (aim b u x (M v x)) = ((𝟙+ -a b)*(𝟙+ -a b)+a b*D (csub u v))*D x := by
    have hk : D u = 𝟙 := hu
    have he : M u (aim b u x (M v x)) = M (csub (free b u) v) x := by
        rw [aim,sub_left,JointStep.cancel_turn _ hu,sub_right,free,scaled,scaled,
            ← r173Rotation_mul_assoc,r173Rotation_mul_comm u (creal (a b))]
    have hh := congrArg r173RotationNorm he
    rw [r173Rotation_norm_mul,hk,one_mul,r173Rotation_norm_mul,free,chord _ _ _ hu hv] at hh
    exact hh

def twice (b : TreeN) : C := creal (a b+a b)

theorem opposite_energy : D (twice b) = D (cneg (twice b)) := by
    unfold r173RotationNorm cneg
    dsimp only
    rw [r67C_id7,r67C_id7]

theorem same_energy_kicks :
        bank p c (step p c b u (feed p c (creal (q b)) (twice b))) =
            M u (creal (-(a b*q b))) ∧
        bank p c (step p c b u (feed p c (creal (q b)) (cneg (twice b)))) =
            M u (creal (a b*q b+(a b*q b+a b*q b))) ∧
        bank p c (step p c b u (feed p c (creal (q b)) (creal (a b)))) = czero := by
    rw [feed_step,feed_step,feed_step,form,form,form]
    have h₁ : a b*q b+ -(q b*(a b+a b)) = -(a b*q b) := by
        rw [left_distrib,mul_comm (q b) (a b),neg_add,← add_assoc,add_neg_cancel,zero_add]
    have h₂ : a b*q b+ -(q b* -(a b+a b)) = a b*q b+(a b*q b+a b*q b) := by
        rw [mul_neg,neg_neg,left_distrib,mul_comm (q b) (a b)]
    have h₃ : a b*q b+ -(q b*a b) = 𝟘 := by
        rw [mul_comm (q b) (a b),add_neg_cancel]
    have hs (t : F) : csub (scaled (a b) (creal (q b))) (scaled (q b) (creal t)) =
            creal (a b*q b+ -(q b*t)) := by
        unfold scaled
        rw [← creal_mul,← creal_mul]
        apply Prod.ext
        · rfl
        · change (𝟘 : F)+ -𝟘 = 𝟘
          rw [add_neg_cancel]
    have hn : cneg (twice b) = creal (-(a b+a b)) := by
        unfold twice cneg creal
        dsimp only
        rw [neg_zero]
    rw [hn,twice,hs,hs,hs,h₁,h₂,h₃]
    exact ⟨rfl,rfl,cmul_zero _⟩

theorem over_after (x w : C) (hu : r173RotationUnit u) :
        JointStep.quiet (read p c (step p c b u (feed p c x w))) := by
    rw [read_step _ _ _ _ hu,feed,read_three]
    intro j
    rw [JointStep.approaching]
    cases j with
    | nil => rfl
    | cons h j =>
        cases h
        cases j with
        | nil => rfl
        | cons h j => cases h; rfl

theorem after_release (x w : C) (n : TreeN) (hu : r173RotationUnit u) :
        bank p c (path p c b u (step p c b u (feed p c x w)) n) =
            scaled (cl104Pow (a b) n) (outletPhase (driven b u x w) u n) := by
    let y := step p c b u (feed p c x w)
    change (read p c (path p c b u y n)).x = _
    have he : (read p c y).x = driven b u x w := feed_step p c b u x w
    rw [read_path p c b u hu,JointStep.orbit b u _ (over_after p c b u x w hu),he]
    rfl

end CNNA.InletMotion
