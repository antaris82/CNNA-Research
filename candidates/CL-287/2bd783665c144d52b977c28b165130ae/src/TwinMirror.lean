import SixArmBridge

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFO6Concurrent CNNA.PaperFNativeSampling
namespace CNNA.TwinMirror

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "B" => omegaHaarCompletion_pair
local notation "I" => r173RotationInv
local notation "U" => r173RotationOne
local notation "T" => ewBridgeOutletStep
set_option maxHeartbeats 1000000

def width : TreeN := s (s (s (s (s (s (s (s (s (s (o))))))))))
def ca : Child (r248Arity width) := ⟨o,by decide +kernel⟩
def cb : Child (r248Arity width) := ⟨s (o),by decide +kernel⟩
def cc : Child (r248Arity width) := ⟨s (s (o)),by decide +kernel⟩
def cd : Child (r248Arity width) := ⟨s (s (s (o))),by decide +kernel⟩
def ce : Child (r248Arity width) := ⟨s (s (s (s (o)))),by decide +kernel⟩
def cf : Child (r248Arity width) := ⟨s (s (s (s (s (o))))),by decide +kernel⟩
def cg : Child (r248Arity width) := ⟨s (s (s (s (s (s (o)))))),by decide +kernel⟩
def ch : Child (r248Arity width) := ⟨s (s (s (s (s (s (s (o))))))),by decide +kernel⟩
def ci : Child (r248Arity width) := ⟨s (s (s (s (s (s (s (s (o)))))))),by decide +kernel⟩
def cj : Child (r248Arity width) := ⟨s (s (s (s (s (s (s (s (s (o))))))))),by decide +kernel⟩
def ck : Child (r248Arity width) := ⟨s (s (s (s (s (s (s (s (s (s (o)))))))))),by decide +kernel⟩
def cl : Child (r248Arity width) := ⟨s (s (s (s (s (s (s (s (s (s (s (o))))))))))),by decide +kernel⟩

def leftSite : CNNA.SixArm.Site where
    g := {
        first := ⟨TreeZ.zeroZ,s o,by decide +kernel,[],width,ca,cb,by decide +kernel⟩
        secondOut := cc
        secondIn := cd
        secondSeparate := by decide +kernel
        outOut := by decide +kernel
        outIn := by decide +kernel
        inOut := by decide +kernel
        inIn := by decide +kernel
    }
    k := ce
    ko := by decide +kernel
    ki := by decide +kernel
    lo := by decide +kernel
    li := by decide +kernel
    l := cf
    fo := by decide +kernel
    fi := by decide +kernel
    so := by decide +kernel
    si := by decide +kernel
    sep := by decide +kernel

def rightSite : CNNA.SixArm.Site where
    g := {
        first := ⟨TreeZ.zeroZ,s o,by decide +kernel,[],width,cg,ch,by decide +kernel⟩
        secondOut := ci
        secondIn := cj
        secondSeparate := by decide +kernel
        outOut := by decide +kernel
        outIn := by decide +kernel
        inOut := by decide +kernel
        inIn := by decide +kernel
    }
    k := ck
    ko := by decide +kernel
    ki := by decide +kernel
    lo := by decide +kernel
    li := by decide +kernel
    l := cl
    fo := by decide +kernel
    fi := by decide +kernel
    so := by decide +kernel
    si := by decide +kernel
    sep := by decide +kernel

def site (side : Bool) : CNNA.SixArm.Site := if side then rightSite else leftSite

theorem node_shared (side : Bool) : (site side).g.first.node = leftSite.g.first.node := by
    cases side <;> rfl

theorem width_shared (side : Bool) : (site side).g.first.arity = width := by
    cases side <;> rfl

variable (p : N) (b : TreeN) (z : C)

theorem left_other (hz : r173RotationUnit z) (x : V p)
        (e : Child (r248Arity width))
        (ha : e.idx ≠ ca.idx) (hb : e.idx ≠ cb.idx)
        (hc : e.idx ≠ cc.idx) (hd : e.idx ≠ cd.idx)
        (he : e.idx ≠ ce.idx) (hf : e.idx ≠ cf.idx) (j : TreeN) :
        B p (mode p leftSite.g.first e j) (SixArm.step p leftSite b z x) =
        B p (mode p leftSite.g.first e j) x := by
    unfold SixArm.step
    rw [SixArm.rotor_read p leftSite z hz _ e (Ne.symm he) (Ne.symm hf) j]
    have h₁ := cross_read p leftSite.g.second leftSite.l leftSite.so b
        (T p leftSite.g.first leftSite.k b x) e hc hd (Ne.symm hf) j
    have h₂ := cross_read p leftSite.g.first leftSite.k leftSite.ko b
        x e ha hb (Ne.symm he) j
    exact h₁.trans h₂

theorem right_other (hz : r173RotationUnit z) (x : V p)
        (e : Child (r248Arity width))
        (ha : e.idx ≠ cg.idx) (hb : e.idx ≠ ch.idx)
        (hc : e.idx ≠ ci.idx) (hd : e.idx ≠ cj.idx)
        (he : e.idx ≠ ck.idx) (hf : e.idx ≠ cl.idx) (j : TreeN) :
        B p (mode p leftSite.g.first e j) (SixArm.step p rightSite b z x) =
        B p (mode p leftSite.g.first e j) x := by
    unfold SixArm.step
    have h₀ := SixArm.rotor_read p rightSite z hz
        (T p rightSite.g.second rightSite.l b (T p rightSite.g.first rightSite.k b x))
        e (Ne.symm he) (Ne.symm hf) j
    have h₁ := cross_read p rightSite.g.second rightSite.l rightSite.so b
        (T p rightSite.g.first rightSite.k b x) e hc hd (Ne.symm hf) j
    have h₂ := cross_read p rightSite.g.first rightSite.k rightSite.ko b
        x e ha hb (Ne.symm he) j
    exact h₀.trans (h₁.trans h₂)

theorem other_left_read (hz : r173RotationUnit z) (x : V p) :
        SixArm.read p rightSite (SixArm.step p leftSite b z x) = SixArm.read p rightSite x := by
    have ha (j : TreeN) := left_other p b z hz x cg (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have hb (j : TreeN) := left_other p b z hz x ch (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have hc (j : TreeN) := left_other p b z hz x ci (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have hd (j : TreeN) := left_other p b z hz x cj (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have he (j : TreeN) := left_other p b z hz x ck (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have hf (j : TreeN) := left_other p b z hz x cl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have hBank : SixArm.bank p rightSite (SixArm.step p leftSite b z x) = SixArm.bank p rightSite x := Prod.ext (he o) (hf o)
    have hIn : SixArm.inlet p rightSite (SixArm.step p leftSite b z x) = SixArm.inlet p rightSite x := by
        funext j
        cases j with
        | nil => exact Prod.ext (ha o) (hc o)
        | cons d j => cases d; exact Prod.ext (hb j) (hd j)
    have hTape : SixArm.tape p rightSite (SixArm.step p leftSite b z x) = SixArm.tape p rightSite x := by
        funext j
        exact Prod.ext (ha (s j)) (hc (s j))
    unfold SixArm.read
    rw [hBank,hIn,hTape]

theorem other_right_read (hz : r173RotationUnit z) (x : V p) :
        SixArm.read p leftSite (SixArm.step p rightSite b z x) = SixArm.read p leftSite x := by
    have ha (j : TreeN) := right_other p b z hz x ca (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have hb (j : TreeN) := right_other p b z hz x cb (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have hc (j : TreeN) := right_other p b z hz x cc (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have hd (j : TreeN) := right_other p b z hz x cd (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have he (j : TreeN) := right_other p b z hz x ce (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have hf (j : TreeN) := right_other p b z hz x cf (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) j
    have hBank : SixArm.bank p leftSite (SixArm.step p rightSite b z x) = SixArm.bank p leftSite x := Prod.ext (he o) (hf o)
    have hIn : SixArm.inlet p leftSite (SixArm.step p rightSite b z x) = SixArm.inlet p leftSite x := by
        funext j
        cases j with
        | nil => exact Prod.ext (ha o) (hc o)
        | cons d j => cases d; exact Prod.ext (hb j) (hd j)
    have hTape : SixArm.tape p leftSite (SixArm.step p rightSite b z x) = SixArm.tape p leftSite x := by
        funext j
        exact Prod.ext (ha (s j)) (hc (s j))
    unfold SixArm.read
    rw [hBank,hIn,hTape]

def joint (x : V p) := SixArm.step p rightSite b (I z) (SixArm.step p leftSite b z x)

theorem joint_pair (hz : r173RotationUnit z) (x y : V p) :
        B p (joint p b z x) (joint p b z y) = B p x y := by
    unfold joint
    rw [SixArm.pair p rightSite b (I z) (r173Rotation_inv_unit z hz),SixArm.pair p leftSite b z hz]

theorem joint_left (hz : r173RotationUnit z) (x : V p) :
        SixArm.read p leftSite (joint p b z x) =
            JointStep.step b z (SixArm.read p leftSite x) := by
    unfold joint
    rw [other_right_read p b (I z) (r173Rotation_inv_unit z hz),SixArm.read_step p leftSite b z hz]

theorem joint_right (hz : r173RotationUnit z) (x : V p) :
        SixArm.read p rightSite (joint p b z x) =
            JointStep.step b (I z) (SixArm.read p rightSite x) := by
    unfold joint
    rw [SixArm.read_step p rightSite b (I z) (r173Rotation_inv_unit z hz),other_left_read p b z hz]

def orbit (x : V p) : TreeN → V p
    | [] => x
    | _::n => joint p b z (orbit x n)

theorem orbit_pair (hz : r173RotationUnit z) (x y : V p) (n : TreeN) :
        B p (orbit p b z x n) (orbit p b z y n) = B p x y := by
    induction n with
    | nil => rfl
    | cons d n ih => cases d; rw [orbit,orbit,joint_pair p b z hz,ih]

theorem orbit_left (hz : r173RotationUnit z) (x : V p) (n : TreeN) :
        SixArm.read p leftSite (orbit p b z x n) = JointStep.run b z (SixArm.read p leftSite x) n := by
    induction n with
    | nil => rfl
    | cons d n ih => cases d; rw [orbit,joint_left p b z hz,ih]; rfl

theorem orbit_right (hz : r173RotationUnit z) (x : V p) (n : TreeN) :
        SixArm.read p rightSite (orbit p b z x n) = JointStep.run b (I z) (SixArm.read p rightSite x) n := by
    induction n with
    | nil => rfl
    | cons d n ih => cases d; rw [orbit,joint_right p b z hz,ih]; rfl


def preparation (t : F) : V p :=
    omegaHaarCompletion_add p (SixArm.prepare p leftSite (t,𝟘)) (SixArm.prepare p rightSite (t,𝟘))

theorem prep_left (t : F) : SixArm.read p leftSite (preparation p t) = JointStep.prepare (t,𝟘) := by
    have ha (j : TreeN) : B p (mode p leftSite.g.first ca j) (SixArm.prepare p rightSite (t,𝟘)) = 𝟘 := SixArm.initial_blank p rightSite (t,𝟘) ca (by decide +kernel) (by decide +kernel) j
    have hb (j : TreeN) : B p (mode p leftSite.g.first cb j) (SixArm.prepare p rightSite (t,𝟘)) = 𝟘 := SixArm.initial_blank p rightSite (t,𝟘) cb (by decide +kernel) (by decide +kernel) j
    have hc (j : TreeN) : B p (mode p leftSite.g.first cc j) (SixArm.prepare p rightSite (t,𝟘)) = 𝟘 := SixArm.initial_blank p rightSite (t,𝟘) cc (by decide +kernel) (by decide +kernel) j
    have hd (j : TreeN) : B p (mode p leftSite.g.first cd j) (SixArm.prepare p rightSite (t,𝟘)) = 𝟘 := SixArm.initial_blank p rightSite (t,𝟘) cd (by decide +kernel) (by decide +kernel) j
    have he (j : TreeN) : B p (mode p leftSite.g.first ce j) (SixArm.prepare p rightSite (t,𝟘)) = 𝟘 := SixArm.initial_blank p rightSite (t,𝟘) ce (by decide +kernel) (by decide +kernel) j
    have hf (j : TreeN) : B p (mode p leftSite.g.first cf j) (SixArm.prepare p rightSite (t,𝟘)) = 𝟘 := SixArm.initial_blank p rightSite (t,𝟘) cf (by decide +kernel) (by decide +kernel) j
    have hb0 : SixArm.bank p leftSite (preparation p t) = SixArm.bank p leftSite (SixArm.prepare p leftSite (t,𝟘)) := by
        unfold SixArm.bank preparation
        change (B p (mode p leftSite.g.first ce o) _,B p (mode p leftSite.g.first cf o) _) = _
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,he o,hf o,add_zero,add_zero]
        rfl
    have hi0 : SixArm.inlet p leftSite (preparation p t) = SixArm.inlet p leftSite (SixArm.prepare p leftSite (t,𝟘)) := by
        funext j
        cases j with
        | nil =>
            change (B p (mode p leftSite.g.first ca o) _,B p (mode p leftSite.g.first cc o) _) = _
            unfold preparation
            rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,ha o,hc o,add_zero,add_zero]
            rfl
        | cons d j =>
            cases d
            change (B p (mode p leftSite.g.first cb j) _,B p (mode p leftSite.g.first cd j) _) = _
            unfold preparation
            rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hb j,hd j,add_zero,add_zero]
            rfl
    have ht0 : SixArm.tape p leftSite (preparation p t) = SixArm.tape p leftSite (SixArm.prepare p leftSite (t,𝟘)) := by
        funext j
        change (B p (mode p leftSite.g.first ca (s j)) _,B p (mode p leftSite.g.first cc (s j)) _) = _
        unfold preparation
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,ha (s j),hc (s j),add_zero,add_zero]
        rfl
    rw [← SixArm.read_prepare p leftSite (t,𝟘)]
    unfold SixArm.read
    rw [hb0,hi0,ht0]

theorem prep_right (t : F) : SixArm.read p rightSite (preparation p t) = JointStep.prepare (t,𝟘) := by
    have ha (j : TreeN) := SixArm.initial_blank p leftSite (t,𝟘) cg (by decide +kernel) (by decide +kernel) j
    have hb (j : TreeN) := SixArm.initial_blank p leftSite (t,𝟘) ch (by decide +kernel) (by decide +kernel) j
    have hc (j : TreeN) := SixArm.initial_blank p leftSite (t,𝟘) ci (by decide +kernel) (by decide +kernel) j
    have hd (j : TreeN) := SixArm.initial_blank p leftSite (t,𝟘) cj (by decide +kernel) (by decide +kernel) j
    have he (j : TreeN) := SixArm.initial_blank p leftSite (t,𝟘) ck (by decide +kernel) (by decide +kernel) j
    have hf (j : TreeN) := SixArm.initial_blank p leftSite (t,𝟘) cl (by decide +kernel) (by decide +kernel) j
    have hb0 : SixArm.bank p rightSite (preparation p t) = SixArm.bank p rightSite (SixArm.prepare p rightSite (t,𝟘)) := by
        unfold SixArm.bank preparation
        change (B p (mode p leftSite.g.first ck o) _,B p (mode p leftSite.g.first cl o) _) = _
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,he o,hf o,zero_add,zero_add]
        rfl
    have hi0 : SixArm.inlet p rightSite (preparation p t) = SixArm.inlet p rightSite (SixArm.prepare p rightSite (t,𝟘)) := by
        funext j
        cases j with
        | nil =>
            change (B p (mode p leftSite.g.first cg o) _,B p (mode p leftSite.g.first ci o) _) = _
            unfold preparation
            rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,ha o,hc o,zero_add,zero_add]
            rfl
        | cons d j =>
            cases d
            change (B p (mode p leftSite.g.first ch j) _,B p (mode p leftSite.g.first cj j) _) = _
            unfold preparation
            rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,hb j,hd j,zero_add,zero_add]
            rfl
    have ht0 : SixArm.tape p rightSite (preparation p t) = SixArm.tape p rightSite (SixArm.prepare p rightSite (t,𝟘)) := by
        funext j
        change (B p (mode p leftSite.g.first cg (s j)) _,B p (mode p leftSite.g.first ci (s j)) _) = _
        unfold preparation
        rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,ha (s j),hc (s j),zero_add,zero_add]
        rfl
    rw [← SixArm.read_prepare p rightSite (t,𝟘)]
    unfold SixArm.read
    rw [hb0,hi0,ht0]

theorem prepared_orbit_left (hz : r173RotationUnit z) (t : F) (n : TreeN) :
        SixArm.read p leftSite (orbit p b z (preparation p t) n) =
            JointStep.run b z (JointStep.prepare (t,𝟘)) n := by
    rw [orbit_left p b z hz,prep_left]

theorem prepared_orbit_right (hz : r173RotationUnit z) (t : F) (n : TreeN) :
        SixArm.read p rightSite (orbit p b z (preparation p t) n) =
            JointStep.run b (I z) (JointStep.prepare (t,𝟘)) n := by
    rw [orbit_right p b z hz,prep_right]

end CNNA.TwinMirror

