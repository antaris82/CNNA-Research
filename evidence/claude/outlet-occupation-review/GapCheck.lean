import Occupation
import RESEARCH_R227_ANGLE_CLASSIFICATION.R227_AngleEndpoints
open CNNA.Powered CNNA.Powered.Arm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit)
namespace CNNA.Occupation.GapCheck
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "M" => r173RotationMul
open CNNA.Wave CNNA.Traces
open Source (Live Genuine direct transverse)
variable (p : N) (k : F) (d : Bool → F)

/-! A conserved quantity that is sharp on the modes has one value on all modes that the step connects. -/
def Sharp (G : H p → H p) (x : H p) (a : F) := G x = S p a x
theorem apartCancel {a b t : F} (h : Live t) (e : a*t = b*t) : a = b := by
    have z : t*(a + -b) = 𝟘 := by
        rw [left_distrib,mul_comm t a,mul_comm t (-b),neg_mul,e,add_neg_cancel]
    have n : t ≠ 𝟘 := by
        intro q
        have f := Source.positive h
        rw [q,zero_mul] at f
        exact TreeR.lt_irrefl _ f
    have f : a + -b = 𝟘 := TreeR.eq_of_not_not_eq (fun m => m (TreeR.eq_zero_of_mul_eq_zero_of_ne n z))
    exact LayerCheck.even f
theorem resonance {U G : H p → H p} {u v : H p} {a b : F}
      (self : ∀ x y, B p (G x) y = B p x (G y)) (comm : ∀ x, G (U x) = U (G x))
      (scale : ∀ r x, U (S p r x) = S p r (U x))
      (hu : Sharp p G u a) (hv : Sharp p G v b) (h : Live (B p v (U u))) : a = b := by
    apply apartCancel h
    rw [← omegaHaarCompletion_pair_scale_right,← scale,← hu,← comm,← self,hv,omegaHaarCompletion_pair_scale_left]
theorem tickScale (r : F) (x : H p) : tick p k d (S p r x) = S p r (tick p k d x) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    have e (v : H p) : B p u (tick p k d v) = B p (reverseTick p k d u) v := by
        have f := iso p k d (reverseTick p k d u) v
        rw [(Wave.inverse p k d u).2] at f
        exact f
    rw [omegaHaarCompletion_pair_scale_right,e,e,omegaHaarCompletion_pair_scale_right]

theorem negLive {z : F} (h : Live z) : Live (-z) := by
    have n : Live (-𝟙) := TreeR.apart_of_mul_eq_one (show (-𝟙 : F)*(-𝟙) = 𝟙 by rw [neg_mul,one_mul,neg_neg])
    have e := TreeR.apart_mul n h
    rw [neg_mul,one_mul] at e
    exact e
theorem zeroAt {i j : Channel} (h : i ≠ j) (m n : TreeN) : val p i m (basis p j n) = 𝟘 := orth p h m n
theorem oneAt (i : Channel) (n : TreeN) : val p i n (basis p i n) = 𝟙 := (gram p i).1 n
/-- Light of either port reaches both contacts in one step. -/
theorem lightToRail (hk : Genuine k) (hd : ∀ a, Live (d a)) (a b : Bool) :
    Live (val p (a,line) o (tick p k d (basis p (b,light) o))) := by
    have e := (Prod.mk.inj (fresh p k d a (basis p (b,light) o))).2
    rw [e,zeroAt p (by intro h; cases h)]
    have f : ∀ u : F, ((turn (d a)).2*u + (turn (d a)).1*𝟘) = (turn (d a)).2*u := fun u => by rw [mul_zero,add_zero]
    change Live ((turn (d a)).2*val p (a,light) o (mix p k (basis p (b,light) o)) + (turn (d a)).1*𝟘)
    rw [f]
    apply TreeR.apart_mul (transverse (hd a))
    have q := readSpin p split k (basis p (b,light) o)
    cases b
    · rw [oneAt,zeroAt p (by decide : (true,light) ≠ (false,light)),Source.fromEmpty,mul_one,mul_one] at q
      cases a
      · exact (Prod.mk.inj q).1 ▸ direct hk.2
      · exact (Prod.mk.inj q).2 ▸ transverse hk.1
    · rw [oneAt,zeroAt p (by decide : (false,light) ≠ (true,light))] at q
      simp only [r173RotationMul,mul_zero,mul_one,zero_add] at q
      cases a
      · exact (Prod.mk.inj q).1 ▸ negLive (transverse hk.1)
      · exact (Prod.mk.inj q).2 ▸ direct hk.2
theorem inletToLight (hd : ∀ a, Live (d a)) (a : Bool) :
    Live (val p (a,light) o (tick p k d (basis p (a,vac) o))) := by
    have m : val p (a,light) o (mix p k (basis p (a,vac) o)) = 𝟘 := by
        have q := readSpin p split k (basis p (a,vac) o)
        rw [zeroAt p (by intro h; cases h),zeroAt p (by intro h; cases h),Source.still] at q
        cases a
        · exact (Prod.mk.inj q).1
        · exact (Prod.mk.inj q).2
    have e := (Prod.mk.inj (fresh p k d a (basis p (a,vac) o))).1
    rw [e,m,oneAt]
    change Live ((turn (d a)).1*𝟘 + -((turn (d a)).2*𝟙))
    rw [mul_zero,zero_add,mul_one]
    exact negLive (transverse (hd a))
/-- With real splitting and real contacts, no conserved mode-wise level tells light from record. -/
theorem noGap (hk : Genuine k) (hd : ∀ a, Live (d a)) {G : H p → H p} {g : Channel → TreeN → F}
      (self : ∀ x y, B p (G x) y = B p x (G y)) (comm : ∀ x, G (tick p k d x) = tick p k d (G x))
      (sharp : ∀ j n, Sharp p G (basis p j n) (g j n)) (a : Bool) :
    g (a,light) o = g (false,light) o ∧
    ∀ n, g (a,line) n = g (false,light) o ∧ g (a,vac) n = g (false,light) o := by
    have r {i j : Channel} {m n : TreeN} (h : Live (val p j n (tick p k d (basis p i m)))) : g i m = g j n :=
        resonance p self comm (tickScale p k d) (sharp i m) (sharp j n) h
    have l : g (a,light) o = g (false,light) o :=
        (r (lightToRail p k d hk hd false a)).trans (r (lightToRail p k d hk hd false false)).symm
    refine ⟨l,fun n => ?_⟩
    induction n with
    | nil => exact ⟨(r (lightToRail p k d hk hd a false)).symm,(r (inletToLight p k d hd a)).trans l⟩
    | cons i n ih =>
        cases i
        constructor
        · refine (r (i := (a,line)) (j := (a,line)) (m := n) (n := s n) ?_).symm.trans ih.1
          rw [travels,oneAt]; exact Source.unity
        · refine (r (i := (a,vac)) (j := (a,vac)) (m := s n) (n := n) ?_).trans ih.2
          rw [feed,oneAt]; exact Source.unity

/-! What the apparatus does determine: an exact transfer rate into the outlet. -/
theorem rate (a : Bool) {x : H p} (h : Clean p x) :
    sq (val p (a,light) o (tick p 𝟘 d x)) = sq (turn (d a)).1 * sq (val p (a,light) o x) ∧
    mass p a (tick p 𝟘 d x) = mass p a x + sq (turn (d a)).2 * sq (val p (a,light) o x) := by
    have q := readSpin p split 𝟘 x
    rw [turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one] at q
    have m : val p (a,light) o (mix p 𝟘 x) = val p (a,light) o x := by
        cases a
        · exact (Prod.mk.inj q).1
        · exact (Prod.mk.inj q).2
    have e := fresh p 𝟘 d a x
    rw [m,h,Source.fromEmpty] at e
    constructor
    · rw [(Prod.mk.inj e).1]
      exact mul_mul_mul_comm _ _ _ _
    · refine (entry p 𝟘 d a x).trans ?_
      rw [show mouth p a (tick p 𝟘 d x) = _ from (Prod.mk.inj e).2]
      exact congrArg (mass p a x + ·) (mul_mul_mul_comm _ _ _ _)
theorem rates (a : Bool) {x : H p} (h : Clean p x) (n : TreeN) :
    let y := Wave.run p 𝟘 d x n
    let z := Wave.run p 𝟘 d x (s n)
    sq (val p (a,light) o z) = sq (turn (d a)).1 * sq (val p (a,light) o y) ∧
    mass p a z = mass p a y + sq (turn (d a)).2 * sq (val p (a,light) o y) := by
    have c : Clean p (Wave.run p 𝟘 d x n) := by
        induction n with
        | nil => exact h
        | cons i n ih => cases i; exact cleanStep p 𝟘 d ih
    exact rate p d a c

/-! Two unit inputs on opposite ports: the weight for no arrival at a station. -/
theorem noArrival (a : Bool) :
    empty p a (tick p k full (source p false)) (tick p k full (source p true)) = sq (turn k).1 * sq (turn k).2 := by
    have u := splitPorts p k false
    have v := splitPorts p k true
    dsimp only [Bool.false_eq_true,ite_false,ite_true] at u v
    have f (b : Bool) := massAt p k a b
    dsimp only at f
    have t (b : Bool) : wt p (rest p a (tick p k full (source p b))) + mass p a (tick p k full (source p b)) = 𝟙 :=
        (complement p a _).trans ((iso p k full _ _).trans (sourceUnit p b))
    have g : sq (turn k).1 + sq (turn k).2 = 𝟙 := turn_unit k
    have j : sq (-(turn k).2) = sq (turn k).2 := by rw [sq,neg_mul,mul_neg,neg_neg]; rfl
    have r {w c e : F} (h : w + c = 𝟙) (i : e + c = 𝟙) : w = e := add_right_cancel (h.trans i.symm)
    change wt p (rest p a _) * wt p (rest p a _) = _
    have x := t false
    have y := t true
    rw [f] at x y
    cases a
    · rw [(Prod.mk.inj u).1] at x
      rw [(Prod.mk.inj v).1] at y
      change _ + sq (-(turn k).2) = _ at y
      rw [j] at y
      rw [r x ((add_comm _ _).trans g),r y g,mul_comm]
    · rw [(Prod.mk.inj u).2] at x
      rw [(Prod.mk.inj v).2] at y
      rw [r x g,r y ((add_comm _ _).trans g)]

/-! Levels that the response itself supplies. -/
local notation "W" => omegaHaarCompletion_responseStep
def levelOp (a b : OmegaHaarAnchorIndex) (x : H p) := omegaHaarCompletion_add p (W p a b x) (W p b a x)
theorem levelSelf (a b : OmegaHaarAnchorIndex) (x y : H p) : B p (levelOp p a b x) y = B p x (levelOp p a b y) := by
    rw [levelOp,levelOp,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
      omegaHaarCompletion_responseStep_reverseAdjoint,omegaHaarCompletion_responseStep_reverseAdjoint,add_comm]
theorem levelComm (a b : OmegaHaarAnchorIndex) (x : H p) :
    levelOp p a b (W p a b x) = W p a b (levelOp p a b x) := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [levelOp,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_responseStep_inverse,
      ← omegaHaarCompletion_responseStep_reverseAdjoint p b a u,← omegaHaarCompletion_responseStep_reverseAdjoint p b a u,
      levelOp,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_responseStep_pair]
def level (l : F) : F := (omegaRealTwo*omegaRealTwo)*l + -omegaRealTwo
open Energy Zorn PolyId in
theorem level_cert : polyCheck
    ((((PE.one+PE.one)*(PE.one+PE.one))*(vv i0*vv i1) + (-((PE.one+PE.one)*vv i1) + (-((PE.one+PE.one)*vv i2) + vv i1))) +
      (((PE.one+PE.one)*(PE.one+PE.one))*vv i2 + (-((PE.one+PE.one)*vv i2) + (-((PE.one+PE.one)*vv i1) + vv i1))))
    (((((PE.one+PE.one)*(PE.one+PE.one))*vv i0) + -(PE.one+PE.one))*vv i1) = true := by decide +kernel
/-- An angle mode has the sharp level 4l − 2, twice the cosine of the native rotation angle. -/
theorem responseLevel {a b : OmegaHaarAnchorIndex} {l : F} {x : H p} (h : OmegaHaarAngleMode p a b l x) :
    Sharp p (levelOp p a b) x (level l) := by
    have e := h.2
    unfold omegaHaarAngle at e
    rw [h.1] at e
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [levelOp,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_responseStep_pair_expand,
      omegaHaarCompletion_responseStep_pair_expand,h.1,e,omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_scale_right]
    exact PolyId.polyCheck_sound (PolyId.lookup [l,B p u x,B p u (omegaHaarCompletion_reminimize p b x)]) level_cert
/-- One native response step has three different sharp levels: 2, −2 and 4/8 − 2. -/
theorem threeLevels (v : N) :
    let a := omegaHaarWitnessBinaryIndex v
    let b := omegaHaarWitnessTernaryIndex v
    (∃ x, x ≠ omegaHaarCompletion_zero v ∧ Sharp v (levelOp v a b) x (level 𝟙)) ∧
    (∃ x, x ≠ omegaHaarCompletion_zero v ∧ Sharp v (levelOp v a b) x (level 𝟘)) ∧
    (∃ x, x ≠ omegaHaarCompletion_zero v ∧ Sharp v (levelOp v a b) x (level omegaHaarBinarySpectralLambda)) :=
    ⟨⟨_,(r227_angle_mode_one v).2,responseLevel v (r227_angle_mode_one v).1⟩,
     ⟨_,(r227_angle_mode_zero v).2,responseLevel v (r227_angle_mode_zero v).1⟩,
     ⟨_,(r96E_P55 v).2,responseLevel v (r96E_P55 v).1⟩⟩
theorem levelValues : level 𝟙 = omegaRealTwo ∧ level 𝟘 = -omegaRealTwo := by
    unfold level
    constructor
    · rw [mul_one,omegaRealTwo,left_distrib,mul_one,add_assoc,add_neg_cancel,add_zero]
    · rw [mul_zero,zero_add]
/-- A coupling that conserves the level cannot move an amplitude between different levels. -/
theorem selection {U : H p → H p} {a b : OmegaHaarAnchorIndex} {l m : F} {x y : H p}
      (comm : ∀ z, levelOp p a b (U z) = U (levelOp p a b z)) (scale : ∀ r z, U (S p r z) = S p r (U z))
      (hx : OmegaHaarAngleMode p a b l x) (hy : OmegaHaarAngleMode p a b m y)
      (h : Live (B p y (U x))) : level l = level m :=
    resonance p (levelSelf p a b) comm scale (responseLevel p hx) (responseLevel p hy) h
end CNNA.Occupation.GapCheck
