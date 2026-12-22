import BandLock
import EnclosingCut
import FixedOmega

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.JointStep CNNA.FiniteGain CNNA.EnclosingCut
namespace CNNA.ReadRigidity

local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => OmegaHaarAnchorIndex
local infix:50 " ≤ₚ " => TreeN.PathLE
set_option maxHeartbeats 800000
set_option maxRecDepth 8192

private theorem sq_zero {x : F} (h : x*x = 𝟘) : x = 𝟘 :=
    TreeR.eq_of_not_not_eq fun hx => TreeR.mul_ne_zero' hx hx h

def Unbounded (g : TreeN → Prop) : Prop :=
    ∀ j, ∃ i, j ≤ₚ i ∧ g i

variable {g : TreeN → Prop}

private theorem sampled {f : TreeN → F} {x y : F} (hl : ConvergesTo f x)
        (hg : Unbounded g) (he : ∀ b, g b → f b = y) : x = y := by
    refine TreeR.limit_unique ?_ (omegaRealConverges_constant y)
    intro k
    obtain ⟨j,hj⟩ := hl k
    obtain ⟨i,hi,hi'⟩ := hg j
    have hh := hj i hi
    rw [he i hi'] at hh
    exact ⟨o,fun _ _ => hh⟩

private theorem vanishing : ConvergesTo (fun b => cl104Beta b * cl104Beta b) (𝟘 : F) := by
    have e : (fun b => gain b (s o) * (𝟙 : F)) = (fun b => cl104Beta b * cl104Beta b) := by
        funext b
        rw [mul_one,gain_next,gain_zero,mul_zero,zero_add]
    rw [← e]
    exact FixedOmega.uniform_gain _ _

private theorem circle (q a x w : F) (hu : q*q+a*a=𝟙) :
        let t := q*q
        let d := (q*x+a*w)*(q*x+a*w) + -(w*w)
        let h := x*x + w*w
        let l := x*x + -(w*w)
        let z := x*w+x*w
        d*d = t*((d*l+d*l+z*z) + -(t*(h*h))) := by
    intro t d h l z
    have e : d + -(t*l) = q*a*z := by
        let i := PE.var o
        let j := PE.var (s o)
        let k := PE.var (s (s o))
        let r := PE.var (s (s (s o)))
        have g : d + -(t*l) = q*a*z + ((q*q+a*a)+ -𝟙)*(w*w) :=
            polyCheck_sound (lookup [q,a,x,w])
                (show polyCheck (((i*k+j*r)*(i*k+j*r)+ -(r*r))+ -((i*i)*(k*k+ -(r*r))))
                 (i*j*(k*r+k*r)+((i*i+j*j)+ -PE.one)*(r*r)) = true from by decide +kernel)
        rw [g,hu,add_neg_cancel,zero_mul,add_zero]
    have f : (d + -(t*l))*(d + -(t*l)) = t*(𝟙 + -t)*(z*z) := by
        have ha : 𝟙 + -t = a*a := by
            rw [← hu,add_comm (q*q),add_assoc,add_neg_cancel,add_zero]
        rw [e,ha,mul_mul_mul_comm,mul_mul_mul_comm q a q a]
    let i := PE.var o
    let j := PE.var (s o)
    let k := PE.var (s (s o))
    let r := PE.var (s (s (s o)))
    let z' := k*r+k*r
    let l' := k*k+ -(r*r)
    let h' := k*k+r*r
    have hh : d*d = t*((d*l+d*l+z*z) + -(t*(h*h))) +
            ((d + -(t*l))*(d + -(t*l)) + -(t*(𝟙 + -t)*(z*z))) :=
        polyCheck_sound (lookup [d,t,x,w])
            (show polyCheck (i*i)
                (j*((i*l'+i*l'+z'*z')+ -(j*(h'*h'))) +
                ((i+ -(j*l'))*(i+ -(j*l'))+ -(j*(PE.one+ -j)*(z'*z')))) = true from by decide +kernel)
    rw [hh,f,add_neg_cancel,add_zero]

theorem fixed_square (x w v : F) (hg : Unbounded g)
        (he : ∀ b, g b → (cl104Beta b*x+cl104A b*w)*(cl104Beta b*x+cl104A b*w) = v) :
        x = 𝟘 ∧ w = 𝟘 ∧ v = 𝟘 := by
    let t := fun b => cl104Beta b*cl104Beta b
    let d := v + -(w*w)
    let h := x*x+w*w
    let l := x*x+ -(w*w)
    let z := x*w+x*w
    let r := d*l+d*l+z*z
    have eq (b : TreeN) (hb : g b) : d*d = t b*(r + -(t b*(h*h))) := by
        unfold r d
        rw [← he b hb]
        exact circle _ _ _ _ (cl104_beta_sq b)
    have ht (b : TreeN) : t b ≠ 𝟘 := TreeR.mul_ne_zero' (cl104_beta_ne_zero b) (cl104_beta_ne_zero b)
    have hp := TreeR.converges_add (omegaRealConverges_constant r)
        (TreeR.converges_neg (TreeR.converges_mul vanishing (omegaRealConverges_constant (h*h))))
    rw [zero_mul,neg_zero,add_zero] at hp
    have hd := sampled (TreeR.converges_mul vanishing hp) hg (fun b hb => (eq b hb).symm)
    rw [zero_mul] at hd
    have hr := sampled hp hg (fun b hb =>
        TreeR.eq_zero_of_mul_eq_zero_of_ne (ht b) ((eq b hb).symm.trans hd.symm))
    obtain ⟨m,_,hm⟩ := hg o
    have heq := eq m hm
    rw [hr,zero_add,← hd] at heq
    have hn := TreeR.eq_zero_of_mul_eq_zero_of_ne (ht m) heq.symm
    have hn' := congrArg (fun z : F => -z) hn
    rw [neg_neg,neg_zero] at hn'
    have hh := sq_zero (TreeR.eq_zero_of_mul_eq_zero_of_ne (ht m) hn')
    have hu := TreeR.add_le_add_left (x*x) (omegaReal_square_nonneg w)
    have hv := TreeR.add_le_add_right (w*w) (omegaReal_square_nonneg x)
    change x*x+w*w = 𝟘 at hh
    rw [add_zero,hh] at hu
    rw [zero_add,hh] at hv
    have hw := sq_zero (TreeR.le_antisymm hv (omegaReal_square_nonneg w))
    refine ⟨sq_zero (TreeR.le_antisymm hu (omegaReal_square_nonneg x)),hw,?_⟩
    have hf := sq_zero hd.symm
    unfold d at hf
    rw [hw,mul_zero,neg_zero,add_zero] at hf
    exact hf

def Three (g : TreeN → Prop) : Prop :=
    ∃ i j k, g i ∧ g j ∧ g k ∧ i ≠ j ∧ i ≠ k ∧ j ≠ k

theorem unbounded_three (hg : Unbounded g) : Three g := by
    obtain ⟨i,_,hi⟩ := hg o
    obtain ⟨j,hij,hj⟩ := hg (s i)
    obtain ⟨k,hjk,hk⟩ := hg (s j)
    have h := TreeN.lt_of_succ_le hij
    have r := TreeN.lt_of_succ_le hjk
    exact ⟨i,j,k,hi,hj,hk,TreeN.ne_of_lt h,TreeN.ne_of_lt (TreeN.lt_trans h r),TreeN.ne_of_lt r⟩

theorem beta_distinct {i j : TreeN} (h : i ≠ j) :
        cl104Beta i*cl104Beta i ≠ cl104Beta j*cl104Beta j := by
    intro he
    have hh := (cl104_beta_sq i).trans (cl104_beta_sq j).symm
    rw [he] at hh
    exact h (BandLock.survival_injective (CRing.add_left_cancel hh))

private theorem chord {x y r z : F} (h : x ≠ y)
        (he : x*(r + -(x*z)) = y*(r + -(y*z))) : r = (x+y)*z := by
    have hn : x+ -y ≠ 𝟘 := fun hx => h (eq_of_add_neg_eq_zero hx)
    apply eq_of_add_neg_eq_zero
    apply TreeR.eq_zero_of_mul_eq_zero_of_ne hn
    have e : (x+ -y)*(r + -((x+y)*z)) = x*(r + -(x*z)) + -(y*(r + -(y*z))) := by
        let a := PE.var o
        let b := PE.var (s o)
        let c := PE.var (s (s o))
        let d := PE.var (s (s (s o)))
        exact polyCheck_sound (lookup [x,y,r,z])
            (show polyCheck ((a+ -b)*(c+ -((a+b)*d))) (a*(c+ -(a*d))+ -(b*(c+ -(b*d)))) =
                true from by decide +kernel)
    rw [e,he,add_neg_cancel]

theorem three_square (x w v : F) (hg : Three g)
        (he : ∀ b, g b → (cl104Beta b*x+cl104A b*w)*(cl104Beta b*x+cl104A b*w) = v) :
        x = 𝟘 ∧ w = 𝟘 ∧ v = 𝟘 := by
    let t := fun b => cl104Beta b*cl104Beta b
    let d := v + -(w*w)
    let h := x*x+w*w
    let l := x*x+ -(w*w)
    let z := x*w+x*w
    let r := d*l+d*l+z*z
    have eq (b : TreeN) (hb : g b) : d*d = t b*(r + -(t b*(h*h))) := by
        unfold r d
        rw [← he b hb]
        exact circle _ _ _ _ (cl104_beta_sq b)
    obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := hg
    have h1 := chord (beta_distinct hij) ((eq i hi).symm.trans (eq j hj))
    have h2 := chord (beta_distinct hik) ((eq i hi).symm.trans (eq k hk))
    have h3 := h1.symm.trans h2
    rw [right_distrib (t i) (t j) (h*h),right_distrib (t i) (t k) (h*h)] at h3
    have h4 := CRing.add_left_cancel h3
    have hn : t j + -t k ≠ 𝟘 := fun h0 => beta_distinct hjk (eq_of_add_neg_eq_zero h0)
    have hh : x*x+w*w = 𝟘 := by
        apply sq_zero
        apply TreeR.eq_zero_of_mul_eq_zero_of_ne hn
        rw [right_distrib,neg_mul]
        exact (congrArg (fun q : F => q + -(t k*(h*h))) h4).trans (add_neg_cancel _)
    have hu := TreeR.add_le_add_left (x*x) (omegaReal_square_nonneg w)
    have hv := TreeR.add_le_add_right (w*w) (omegaReal_square_nonneg x)
    rw [add_zero,hh] at hu
    rw [zero_add,hh] at hv
    have hx := sq_zero (TreeR.le_antisymm hu (omegaReal_square_nonneg x))
    have hw := sq_zero (TreeR.le_antisymm hv (omegaReal_square_nonneg w))
    have hv' := he i hi
    rw [hx,hw,mul_zero,mul_zero,add_zero,mul_zero] at hv'
    exact ⟨hx,hw,hv'.symm⟩

theorem two_can_match {i j : TreeN} (hij : i ≠ j) :
        ∃ x w : F, x ≠ 𝟘 ∧ cl104Beta i*x+cl104A i*w = cl104Beta j*x+cl104A j*w := by
    refine ⟨cl104A j + -cl104A i, cl104Beta i + -cl104Beta j,?_,?_⟩
    · exact fun hz => hij (BandLock.amplitude_injective (eq_of_add_neg_eq_zero hz).symm)
    · let a := PE.var o
      let b := PE.var (s o)
      let c := PE.var (s (s o))
      let d := PE.var (s (s (s o)))
      exact polyCheck_sound (lookup [cl104A i,cl104A j,cl104Beta i,cl104Beta j])
        (show polyCheck (c*(b+ -a)+a*(c+ -d)) (d*(b+ -a)+b*(c+ -d)) = true from by decide +kernel)

def axis (d : Bool) (x : C) : F := if d then x.1 + -x.2 else x.1+x.2

def output (d : Bool) (x : C) : F := if d then minus x else plus x

theorem doubled (d : Bool) (x : C) :
        output d x + output d x = axis d x * axis d x := by
    cases d
    · change _ * c109Half + _ * c109Half = (x.1+x.2)*(x.1+x.2)
      rw [← left_distrib,c109_half_double,mul_one]
    · change _ * c109Half + _ * c109Half = (x.1+ -x.2)*(x.1+ -x.2)
      rw [← left_distrib,c109_half_double,mul_one]

theorem component (b : TreeN) (u : C) (x w : C) (d : Bool) :
        axis d (collision b u (x,w)).2 = cl104Beta b * axis d x + cl104A b * axis d w := by
    let a := cl104A b
    let q := cl104Beta b
    cases d
    · change q*x.1+a*w.1+(q*x.2+a*w.2) = q*(x.1+x.2)+a*(w.1+w.2)
      rw [add_add_add_comm,← left_distrib,← left_distrib]
    · change q*x.1+a*w.1+ -(q*x.2+a*w.2) = q*(x.1+ -x.2)+a*(w.1+ -w.2)
      rw [neg_add,add_add_add_comm,← mul_neg,← mul_neg,← left_distrib,← left_distrib]

theorem common_axis (x w y : C) (u : TreeN → C) (d : Bool) (hg : Three g)
        (he : ∀ b, g b → output d (collision b (u b) (x,w)).2 = output d y) :
        axis d x = 𝟘 ∧ axis d w = 𝟘 ∧ axis d y = 𝟘 := by
    have hh := three_square (axis d x) (axis d w) (axis d y * axis d y) hg (by
        intro b hb
        rw [← component b (u b),← doubled,he b hb,doubled])
    exact ⟨hh.1,hh.2.1,sq_zero hh.2.2⟩

private theorem axes_zero (x : C) (h : axis false x = 𝟘) (g : axis true x = 𝟘) :
        x = (𝟘,𝟘) := by
    change x.1 + -x.2 = 𝟘 at g
    have he := eq_of_add_neg_eq_zero g
    change x.1+x.2 = 𝟘 at h
    rw [he] at h
    have hd := congrArg (fun z : F => x.2*z) c109_half_double
    change x.2*(c109Half+c109Half) = x.2*𝟙 at hd
    rw [left_distrib,← right_distrib,h,zero_mul,mul_one] at hd
    exact Prod.ext (he.trans hd.symm) hd.symm

theorem common_tick (p : N) (c : SixArm.Site) (x y : V p) (e f : TreeN → A)
        (u : TreeN → C) (hu : ∀ b, r173RotationUnit (u b)) (hg : Three g)
        (he : ∀ b, g b → OmegaHaarAnchorLE (home c) (e b))
        (hf : ∀ b, g b → OmegaHaarAnchorLE (home c) (f b))
        (hw : ∀ b, g b → ∀ d,
          output d (SixArm.tape p c (SixArm.step p c b (u b) (P p (e b) x)) o) =
          output d (SixArm.tape p c (P p (f b) y) o)) :
        SixArm.bank p c x = (𝟘,𝟘) ∧ SixArm.inlet p c x o = (𝟘,𝟘) ∧
        SixArm.tape p c y o = (𝟘,𝟘) := by
    have h (d : Bool) := common_axis (SixArm.bank p c x) (SixArm.inlet p c x o)
        (SixArm.tape p c y o) u d hg (by
            intro b hb
            have hi := congrArg (fun z : State => (z.x,z.inlet o)) (complete_read p c _ (he b hb) x)
            have ho := congrArg (fun z : State => z.stored o) (complete_read p c _ (hf b hb) y)
            change (SixArm.bank p c (P p (e b) x),SixArm.inlet p c (P p (e b) x) o) =
                (SixArm.bank p c x,SixArm.inlet p c x o) at hi
            change SixArm.tape p c (P p (f b) y) o = SixArm.tape p c y o at ho
            have ht := hw b hb d
            rw [SixArm.read_fresh p c b _ (hu b),hi,ho] at ht
            exact ht)
    exact ⟨axes_zero _ (h false).1 (h true).1,axes_zero _ (h false).2.1 (h true).2.1,
        axes_zero _ (h false).2.2 (h true).2.2⟩

theorem common_tick_iff (p : N) (c : SixArm.Site) (x y : V p) (e f : TreeN → A)
        (u : TreeN → C) (hu : ∀ b, r173RotationUnit (u b)) (hg : Three g)
        (he : ∀ b, g b → OmegaHaarAnchorLE (home c) (e b))
        (hf : ∀ b, g b → OmegaHaarAnchorLE (home c) (f b)) :
        (∀ b, g b → ∀ d,
          output d (SixArm.tape p c (SixArm.step p c b (u b) (P p (e b) x)) o) =
          output d (SixArm.tape p c (P p (f b) y) o)) ↔
        SixArm.bank p c x = (𝟘,𝟘) ∧ SixArm.inlet p c x o = (𝟘,𝟘) ∧
        SixArm.tape p c y o = (𝟘,𝟘) := by
    refine ⟨common_tick p c x y e f u hu hg he hf,?_⟩
    rintro ⟨hx,hw,hy⟩ b hb d
    have hi := congrArg (fun z : State => (z.x,z.inlet o)) (complete_read p c _ (he b hb) x)
    have ho := congrArg (fun z : State => z.stored o) (complete_read p c _ (hf b hb) y)
    change (SixArm.bank p c (P p (e b) x),SixArm.inlet p c (P p (e b) x) o) =
        (SixArm.bank p c x,SixArm.inlet p c x o) at hi
    change SixArm.tape p c (P p (f b) y) o = SixArm.tape p c y o at ho
    rw [SixArm.read_fresh p c b _ (hu b),hi,ho,hx,hw,hy]
    have hz : (collision b (u b) ((𝟘,𝟘),(𝟘,𝟘))).2 = (𝟘,𝟘) := by
        change (cl104Beta b*𝟘+cl104A b*𝟘,cl104Beta b*𝟘+cl104A b*𝟘) = (𝟘,𝟘)
        rw [mul_zero,mul_zero,add_zero]
    rw [hz]

end CNNA.ReadRigidity
