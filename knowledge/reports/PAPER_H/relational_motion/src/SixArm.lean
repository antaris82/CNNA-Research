import Phase3_0250.CL160NativeO6Concurrent
import Rootless_Global.G639HaarAmbientRotation

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent
namespace CNNA.SixArm
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "X" => ffLateralOut
local notation "Y" => ffLateralIn
local notation "T" => ewBridgeOutletStep
local notation "a" => cl104A
local notation "q" => cl104Beta
set_option maxHeartbeats 220000
set_option maxRecDepth 8192

structure Site extends Ports where
    l : Child (r248Arity g.first.arity)
    fo : l.idx ≠ g.first.out.idx
    fi : l.idx ≠ g.first.inlet.idx
    so : l.idx ≠ g.secondOut.idx
    si : l.idx ≠ g.secondIn.idx
    sep : k.idx ≠ l.idx

def six : Site where
    g := {
        first := ⟨TreeZ.zeroZ,s o,by decide +kernel,[],s (s (s (s o))),
            ⟨o, TreeN.zero_lt_succ _⟩,
            ⟨s o,TreeN.lt_trans (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))
                (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)))⟩,
            by decide +kernel⟩
        secondOut := ⟨s (s o),TreeN.lt_trans (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))
            (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _))⟩
        secondIn := ⟨s (s (s o)),TreeN.lt_trans (TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)) (TreeN.lt_succ_self _)⟩
        secondSeparate := by decide +kernel
        outOut := by decide +kernel
        outIn := by decide +kernel
        inOut := by decide +kernel
        inIn := by decide +kernel
    }
    k := ⟨s (s (s (s o))),TreeN.lt_trans (TreeN.lt_succ_self _) (TreeN.lt_succ_self _)⟩
    ko := by decide +kernel
    ki := by decide +kernel
    lo := by decide +kernel
    li := by decide +kernel
    l := ⟨s (s (s (s (s o)))),TreeN.lt_succ_self _⟩
    fo := by decide +kernel
    fi := by decide +kernel
    so := by decide +kernel
    si := by decide +kernel
    sep := by decide +kernel

section Word
variable (p : N) (c : Site) (b : TreeN) (z : C)
local notation "g" => c.g.first
local notation "h" => c.g.second
local notation "U" => cl104U p g c.k
local notation "W" => cl104U p h c.l
local notation "R" => T p g c.k b
local notation "L" => T p h c.l b
local notation "J" => r174AmbientRotation p U W z

def bank (x : V p) : C := (B p U x,B p W x)
def tape (x : V p) (j : TreeN) : C := (B p (X p g (s j)) x,B p (X p h (s j)) x)
def ready (x : V p) := clean p c.toPorts x ∧ emptySlots p c.toPorts x
def step (x : V p) := J (L (R x))
def back (x : V p) := ewBridgeOutletInv p g c.k b (ewBridgeOutletInv p h c.l b
    (r174AmbientRotation p U W (r173RotationInv z) x))
theorem separate : B p U W = 𝟘 :=
    ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity c.k c.l (fun e => c.sep (congrArg Child.idx e)) o o
theorem frame : r170OrthonormalFrame p U W :=
    ⟨cl104_gUU p g c.k,cl104_gUU p h c.l,(omegaHaarCompletion_pair_comm _ _ _).trans (separate p c)⟩

theorem pair (hz : r173RotationUnit z) (x y : V p) :
    B p (step p c b z x) (step p c b z y) = B p x y := by
    unfold step
    rw [r174AmbientRotation_pair p U W _ _ (frame p c) z hz,
        cl104_step_pair p h c.l c.so,cl104_step_pair p g c.k c.ko]

theorem reversible (hz : r173RotationUnit z) (x : V p) :
    back p c b z (step p c b z x) = x ∧ step p c b z (back p c b z x) = x := by
    unfold back step
    constructor
    · rw [r174AmbientRotation_inverse p U W _ (frame p c) z hz,
          cl104_inv_step p h c.l c.so,cl104_inv_step p g c.k c.ko]
    · rw [cl104_step_inv p g c.k c.ko,cl104_step_inv p h c.l c.so,
          r174AmbientRotation_comp p U W _ (frame p c),r173Rotation_mul_inv z hz,
          r174AmbientRotation_one]

theorem rotor_read (hz : r173RotationUnit z) (x : V p) (e : Child (r248Arity c.g.first.arity))
    (hk : c.k.idx ≠ e.idx) (hl : c.l.idx ≠ e.idx) (j : TreeN) :
    B p (mode p g e j) (J x) = B p (mode p g e j) x := by
    have hu : B p (mode p g e j) U = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity e c.k (fun d => hk (congrArg Child.idx d.symm)) j o
    have hw : B p (mode p g e j) W = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity e c.l (fun d => hl (congrArg Child.idx d.symm)) j o
    have hh := r174AmbientRotation_pair p U W (mode p g e j) x (frame p c) z hz
    rw [r174AmbientRotation_fixed_of_orthogonal p U W _ z hu hw] at hh
    exact hh

theorem bank_step (x : V p) (hx : ready p c x) :
    bank p c (step p c b z x) = r173RotationMul z (r179ComplexScale (a b) (bank p c x)) := by
    have hu := (single p g c.k c.ko c.ki b x).1
    have hw := (single p h c.l c.so c.si b (R x)).1
    have e₁ : B p U (L (R x)) = B p U (R x) :=
        cross_read p h c.l c.so b _ c.k c.lo c.li (Ne.symm c.sep) o
    have e₂ : B p W (R x) = B p W x :=
        cross_read p g c.k c.ko b _ c.l c.fo c.fi c.sep o
    have e₃ : B p (X p h o) (R x) = B p (X p h o) x :=
        cross_read p g c.k c.ko b _ c.g.secondOut (Ne.symm c.g.outOut) (Ne.symm c.g.inOut) c.lo o
    rw [hx.2.1,mul_zero,neg_zero,add_zero] at hu
    rw [e₂,e₃,hx.2.2,mul_zero,neg_zero,add_zero] at hw
    have hh := r174AmbientRotation_coord p U W (L (R x)) (frame p c) z
    rw [omegaHaarCompletion_pair_comm p _ U,omegaHaarCompletion_pair_comm p _ W,
        omegaHaarCompletion_pair_comm p (L (R x)) U,omegaHaarCompletion_pair_comm p (L (R x)) W,
        e₁,hu,hw] at hh
    exact hh

theorem fresh (hz : r173RotationUnit z) (x : V p) (hx : ready p c x) :
    tape p c (step p c b z x) o = r179ComplexScale (q b) (bank p c x) := by
    have hu := (single p g c.k c.ko c.ki b x).2
    have hw := (single p h c.l c.so c.si b (R x)).2
    have e₁ : B p (X p g (s o)) (L (R x)) = B p (X p g (s o)) (R x) :=
        cross_read p h c.l c.so b _ c.g.first.out c.g.outOut c.g.outIn c.fo (s o)
    have e₂ : B p W (R x) = B p W x :=
        cross_read p g c.k c.ko b _ c.l c.fo c.fi c.sep o
    have e₃ : B p (X p h o) (R x) = B p (X p h o) x :=
        cross_read p g c.k c.ko b _ c.g.secondOut (Ne.symm c.g.outOut) (Ne.symm c.g.inOut) c.lo o
    rw [hx.2.1,mul_zero,add_zero] at hu
    rw [e₂,e₃,hx.2.2,mul_zero,add_zero] at hw
    exact Prod.ext ((rotor_read p c z hz _ c.g.first.out c.ko c.fo (s o)).trans (e₁.trans hu))
        ((rotor_read p c z hz _ c.g.secondOut c.lo c.so (s o)).trans hw)

theorem retained (hz : r173RotationUnit z) (x : V p) (j : TreeN) :
    tape p c (step p c b z x) (s j) = tape p c x j := by
    have hu := cl104_step_pair p g c.k c.ko b (X p g (s j)) x
    have hw := cl104_step_pair p h c.l c.so b (X p h (s j)) (R x)
    rw [cl104_step_vs p g c.k c.ko] at hu
    rw [cl104_step_vs p h c.l c.so] at hw
    have e₁ := cross_read p h c.l c.so b (R x) c.g.first.out c.g.outOut c.g.outIn c.fo (s (s j))
    have e₂ := cross_read p g c.k c.ko b x c.g.secondOut (Ne.symm c.g.outOut) (Ne.symm c.g.inOut) c.lo (s j)
    exact Prod.ext ((rotor_read p c z hz _ c.g.first.out c.ko c.fo (s (s j))).trans (e₁.trans hu))
        ((rotor_read p c z hz _ c.g.secondOut c.lo c.so (s (s j))).trans (hw.trans e₂))

theorem advance (hz : r173RotationUnit z) (x : V p) (hx : ready p c x) :
    ready p c (step p c b z x) := by
    have e₂ (j : TreeN) : B p (Y p h j) (R x) = 𝟘 :=
        (cross_read p g c.k c.ko b x c.g.secondIn (Ne.symm c.g.outIn)
            (Ne.symm c.g.inIn) c.li j).trans (hx.1 j).2
    constructor
    · intro j
      have hu := cl104_step_pair p g c.k c.ko b (Y p g (s j)) x
      have hw := cl104_step_pair p h c.l c.so b (Y p h (s j)) (R x)
      rw [cl104_step_ws p g c.k c.ki,(hx.1 (s j)).1] at hu
      rw [cl104_step_ws p h c.l c.si,e₂] at hw
      have e₁ := cross_read p h c.l c.so b (R x) c.g.first.inlet c.g.inOut c.g.inIn c.fi j
      exact ⟨(rotor_read p c z hz _ c.g.first.inlet c.ki c.fi j).trans (e₁.trans hu),
          (rotor_read p c z hz _ c.g.secondIn c.li c.si j).trans hw⟩
    · have hu := cl104_step_pair p g c.k c.ko b (Y p g o) x
      have hw := cl104_step_pair p h c.l c.so b (Y p h o) (R x)
      rw [cl104_step_w0 p g c.k c.ki,(hx.1 o).1] at hu
      rw [cl104_step_w0 p h c.l c.si,e₂] at hw
      have e₁ := cross_read p h c.l c.so b (R x) c.g.first.out c.g.outOut c.g.outIn c.fo o
      exact ⟨(rotor_read p c z hz _ c.g.first.out c.ko c.fo o).trans (e₁.trans hu),
          (rotor_read p c z hz _ c.g.secondOut c.lo c.so o).trans hw⟩

def prepare (u : C) : V p := r169Frame p U W u.1 u.2

theorem prepared (u : C) : bank p c (prepare p c u) = u := by
    obtain ⟨hx,hy⟩ := r174Frame_coord p U W (frame p c) u.1 u.2
    exact Prod.ext ((omegaHaarCompletion_pair_comm _ _ _).trans hx)
        ((omegaHaarCompletion_pair_comm _ _ _).trans hy)

theorem initial_blank (u : C) (e : Child (r248Arity c.g.first.arity))
    (hk : c.k.idx ≠ e.idx) (hl : c.l.idx ≠ e.idx) (j : TreeN) :
    B p (mode p g e j) (prepare p c u) = 𝟘 := by
    have hu : B p (mode p g e j) U = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity e c.k (fun d => hk (congrArg Child.idx d.symm)) j o
    have hw : B p (mode p g e j) W = 𝟘 :=
        ff_buffer_arms_orthogonal p c.g.first.node c.g.first.arity e c.l (fun d => hl (congrArg Child.idx d.symm)) j o
    unfold prepare r169Frame
    rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
        omegaHaarCompletion_pair_scale_right,hu,hw,mul_zero,mul_zero,zero_add]

theorem initial (u : C) : ready p c (prepare p c u) ∧ ∀ j, tape p c (prepare p c u) j = (𝟘,𝟘) :=
    ⟨⟨fun j => ⟨initial_blank p c u _ c.ki c.fi j,initial_blank p c u _ c.li c.si j⟩,
      ⟨initial_blank p c u _ c.ko c.fo o,initial_blank p c u _ c.lo c.so o⟩⟩,
      fun j => Prod.ext (initial_blank p c u _ c.ko c.fo (s j)) (initial_blank p c u _ c.lo c.so (s j))⟩

end Word
end CNNA.SixArm
