import Powered
open CNNA.Powered CNNA.Powered.Arm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit denominator recip recip_spec)
namespace CNNA.Source
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "M" => r173RotationMul
local notation "C" => r173RotationCoord
local notation "L" => ffLateralLimit


structure Sensor where
    optical : F
    drive : F
abbrev Pair := Bool → Sensor
variable (p : N) (d : Pair)
def localStep (a : Bool) (x : H p) :=
    spin p (a,heat) (a,atom) (d a).optical
        (spin p (a,cell) (a,line) ((d a).drive * val p (a,atom) o x)
            (shift p (output a) (shift p (photo a) x)))
def pairStep (x : H p) := localStep p d true (localStep p d false x)
theorem energyOne (a : Bool) (x : H p) :
    B p (localStep p d a x) (localStep p d a x) = B p x x := by
    unfold localStep spin shift
    rw [r174AmbientRotation_pair p _ _ _ _ (frame p (capture a)) _ (turn_unit _),
        r174AmbientRotation_pair p _ _ _ _ (frame p (tap a)) _ (turn_unit _),
        ff_lateral_limit_pair,ff_lateral_limit_pair]
theorem remote {a b : Bool} (h : a ≠ b) (k : Arm) (n : TreeN) (x : H p) :
    val p (a,k) n (localStep p d b x) = val p (a,k) n x := by
    have d (r : Arm) : (a,k) ≠ (b,r) := fun e => h (congrArg Prod.fst e)
    rw [localStep,outside p (capture b) (d _) (d _),outside p (tap b) (d _) (d _),
        off p (output b) (d _) (d _),off p (photo b) (d _) (d _)]
theorem injectOne (a : Bool) (x : H p) :
    (val p (a,heat) o (localStep p d a x),val p (a,atom) o (localStep p d a x)) =
    M (turn (d a).optical) (val p (a,light) o x,val p (a,atom) o x) := by
    rw [localStep,readSpin p (capture a),
        outside p (tap a) (by intro e; cases e) (by intro e; cases e),
        outside p (tap a) (by intro e; cases e) (by intro e; cases e),
        off p (output a) (by intro e; cases e) (by intro e; cases e),
        off p (output a) (by intro e; cases e) (by intro e; cases e),
        (flow p (photo a) x o).2.1,off p (photo a) (by intro e; cases e) (by intro e; cases e)]
theorem supplyOne (a : Bool) (x : H p) :
    (val p (a,cell) o (localStep p d a x),val p (a,line) o (localStep p d a x)) =
    M (turn ((d a).drive * val p (a,atom) o x)) (val p (a,cell) o x,val p (a,vac) o x) := by
    rw [localStep,outside p (capture a) (by intro e; cases e) (by intro e; cases e),
        outside p (capture a) (by intro e; cases e) (by intro e; cases e),readSpin p (tap a),
        (flow p (output a) _ o).2.1,
        off p (output a) (by intro e; cases e) (by intro e; cases e),
        off p (photo a) (by intro e; cases e) (by intro e; cases e),
        off p (photo a) (by intro e; cases e) (by intro e; cases e)]
theorem incomingOne (a : Bool) (x : H p) (n : TreeN) :
    val p (a,light) n (localStep p d a x) = val p (a,light) (s n) x ∧
    val p (a,vac) n (localStep p d a x) = val p (a,vac) (s n) x := by
    constructor
    · rw [localStep,outside p (capture a) (by intro e; cases e) (by intro e; cases e),
          outside p (tap a) (by intro e; cases e) (by intro e; cases e),
          off p (output a) (by intro e; cases e) (by intro e; cases e),(flow p (photo a) _ n).1]
    · rw [localStep,outside p (capture a) (by intro e; cases e) (by intro e; cases e),
          outside p (tap a) (by intro e; cases e) (by intro e; cases e),
          (flow p (output a) _ n).1,off p (photo a) (by intro e; cases e) (by intro e; cases e)]
theorem outgoingOne (a : Bool) (x : H p) (n : TreeN) :
    val p (a,heat) (s n) (localStep p d a x) = val p (a,heat) n x ∧
    val p (a,line) (s n) (localStep p d a x) = val p (a,line) n x := by
    constructor
    · rw [localStep,older p (capture a),older p (tap a),
          off p (output a) (by intro e; cases e) (by intro e; cases e),(flow p (photo a) _ n).2.2]
    · rw [localStep,older p (capture a),older p (tap a),
          (flow p (output a) _ n).2.2,off p (photo a) (by intro e; cases e) (by intro e; cases e)]
theorem absorption (a : Bool) (x : H p) :
    (val p (a,heat) o (pairStep p d x),val p (a,atom) o (pairStep p d x)) =
    M (turn (d a).optical) (val p (a,light) o x,val p (a,atom) o x) := by
    cases a
    · simp only [pairStep,remote p d (a:=false) (b:=true) (by decide)]
      exact injectOne p d false x
    · have h := injectOne p d true (localStep p d false x)
      simp only [remote p d (a:=true) (b:=false) (by decide)] at h
      exact h
theorem readout (a : Bool) (x : H p) :
    (val p (a,cell) o (pairStep p d x),val p (a,line) o (pairStep p d x)) =
    M (turn ((d a).drive * val p (a,atom) o x)) (val p (a,cell) o x,val p (a,vac) o x) := by
    cases a
    · simp only [pairStep,remote p d (a:=false) (b:=true) (by decide)]
      exact supplyOne p d false x
    · have h := supplyOne p d true (localStep p d false x)
      simp only [remote p d (a:=true) (b:=false) (by decide)] at h
      exact h
theorem feed (a : Bool) (x : H p) (n : TreeN) :
    val p (a,light) n (pairStep p d x) = val p (a,light) (s n) x ∧
    val p (a,vac) n (pairStep p d x) = val p (a,vac) (s n) x := by
    cases a
    · simp only [pairStep,remote p d (a:=false) (b:=true) (by decide)]
      exact incomingOne p d false x n
    · have h := incomingOne p d true (localStep p d false x) n
      simp only [remote p d (a:=true) (b:=false) (by decide)] at h
      exact h
theorem exitRail (a : Bool) (x : H p) (n : TreeN) :
    val p (a,heat) (s n) (pairStep p d x) = val p (a,heat) n x ∧
    val p (a,line) (s n) (pairStep p d x) = val p (a,line) n x := by
    cases a
    · simp only [pairStep,remote p d (a:=false) (b:=true) (by decide)]
      exact outgoingOne p d false x n
    · have h := outgoingOne p d true (localStep p d false x) n
      simp only [remote p d (a:=true) (b:=false) (by decide)] at h
      exact h

local notation "i1" => s o
local notation "i2" => s (s o)
local notation "i3" => s (s (s o))
local notation "i4" => s (s (s (s o)))
local notation "X" => (false,light)
local notation "Y" => (true,light)
variable (k : F)
def splitter := r174AmbientRotation p (basis p X i1) (basis p Y i2) (turn k)
theorem portFrame : r170OrthonormalFrame p (basis p X i1) (basis p Y i2) :=
    ⟨(gram p X).1 _,(gram p Y).1 _,orth p (by decide) _ _⟩
theorem scatter (x : H p) :
    (val p X i1 (splitter p k x),val p Y i2 (splitter p k x)) =
    M (turn k) (val p X i1 x,val p Y i2 x) := by
    unfold val
    rw [omegaHaarCompletion_pair_comm p (basis p X i1),omegaHaarCompletion_pair_comm p (basis p Y i2),
        omegaHaarCompletion_pair_comm p (basis p X i1) x,omegaHaarCompletion_pair_comm p (basis p Y i2) x]
    exact r174AmbientRotation_coord p _ _ _ (portFrame p) _
theorem untouched (x : H p) (j : Channel) (n : TreeN)
        (f : j ≠ X ∨ n ≠ i1) (g : j ≠ Y ∨ n ≠ i2) :
        val p j n (splitter p k x) = val p j n x := by
    have q (l : Channel) (m : TreeN) (h : j ≠ l ∨ n ≠ m) :
            B p (basis p j n) (basis p l m) = 𝟘 := by
        by_cases e : j = l
        · subst l
          exact (gram p j).2 _ _ (h.resolve_left (fun z => z rfl))
        exact orth p e _ _
    have e := r174AmbientRotation_pair p _ _ (basis p j n) x (portFrame p) _ (turn_unit k)
    rwa [r174AmbientRotation_fixed_of_orthogonal p _ _ _ _ (q _ _ f) (q _ _ g)] at e
theorem mouth (x : H p) (j : Channel) : val p j o (splitter p k x) = val p j o x :=
    untouched p k x j o (.inr (by decide)) (.inr (by decide))
def tick (x : H p) := pairStep p d (splitter p k x)
def run (x : H p) (n : TreeN) := UnaryPath.iterate (tick p d k) n x
theorem conservation (x : H p) (n : TreeN) :
    B p (run p d k x n) (run p d k x n) = B p x x := by
    induction n with
    | nil => rfl
    | cons h n ih =>
        cases h
        change B p (tick p d k (run p d k x n)) (tick p d k (run p d k x n)) = _
        rw [tick,pairStep,energyOne,energyOne,splitter,
            r174AmbientRotation_pair p _ _ _ _ (portFrame p) _ (turn_unit k),ih]
theorem material (x : H p) (a : Bool) :
    (val p (a,heat) o (tick p d k x),val p (a,atom) o (tick p d k x)) =
    M (turn (d a).optical) (val p (a,light) o x,val p (a,atom) o x) := by
    rw [tick,absorption,mouth,mouth]
theorem power (x : H p) (a : Bool) :
    (val p (a,cell) o (tick p d k x),val p (a,line) o (tick p d k x)) =
    M (turn ((d a).drive * val p (a,atom) o x)) (val p (a,cell) o x,val p (a,vac) o x) := by
    rw [tick,readout,mouth,mouth,mouth]
theorem cable (x : H p) (a : Bool) (n : TreeN) :
    val p (a,vac) n (tick p d k x) = val p (a,vac) (s n) x := by
    rw [tick,(feed p d a _ n).2]
    exact untouched p k _ _ _ (.inl (by intro h; cases h)) (.inl (by intro h; cases h))
theorem paths (x : H p) :
    (val p X o (tick p d k x),val p Y i1 (tick p d k x)) =
    M (turn k) (val p X i1 x,val p Y i2 x) ∧
    val p Y o (tick p d k x) = val p Y i1 x := by
    rw [tick,(feed p d false _ o).1,(feed p d true _ i1).1,(feed p d true _ o).1]
    exact ⟨scatter p k x,untouched p k _ _ _ (.inl (by decide)) (.inr (by decide))⟩
theorem upstream (x : H p) (n : TreeN) :
    val p X (s n) (tick p d k x) = val p X (s (s n)) x ∧
    val p Y (s (s n)) (tick p d k x) = val p Y (s (s (s n))) x := by
    rw [tick,(feed p d false _ (s n)).1,(feed p d true _ (s (s n))).1]
    exact ⟨untouched p k _ _ _ (.inr (by intro e; cases e)) (.inl (by decide)),
        untouched p k _ _ _ (.inl (by decide)) (.inr (by intro e; cases e))⟩
def Live (z : F) := RApart z 𝟘
theorem positive {z : F} (h : Live z) : 𝟘 < z*z := by
    rcases h with l|l
    · have f := TreeR.add_lt_add_right (-z) l
      rw [add_neg_cancel,zero_add] at f
      rw [← neg_mul_neg]
      exact TreeR.mul_pos f f
    exact TreeR.mul_pos l l
theorem unity : Live 𝟙 := TreeR.apart_of_mul_eq_one (one_mul _)
theorem twice : Live (𝟙+𝟙) := by
    right
    rw [← ofQ_one,← ofQ_add,← ofQ_zero]
    exact ofQ_lt_ofQ (by decide +kernel)
theorem transverse {z : F} (h : Live z) : Live (turn z).2 := by
    have e : Live (z+z) := by
        have f := TreeR.apart_mul twice h
        rw [right_distrib,one_mul] at f
        exact f
    exact TreeR.apart_mul e (TreeR.apart_of_mul_eq_one ((mul_comm _ _).trans (recip_spec z)))
theorem direct {z : F} (h : Live (𝟙 + -(z*z))) : Live (turn z).1 :=
    TreeR.apart_mul h (TreeR.apart_of_mul_eq_one ((mul_comm _ _).trans (recip_spec z)))
theorem fromEmpty (z t : F) : M (turn z) (t,𝟘) = ((turn z).1*t,(turn z).2*t) := by
    simp only [r173RotationMul,mul_zero,neg_zero,add_zero]
theorem still (z : F) : M (turn z) (𝟘,𝟘) = (𝟘,𝟘) := by
    rw [fromEmpty,mul_zero,mul_zero]

structure Rest (x : H p) (a : Bool) (r : F) : Prop where
    mat : val p (a,atom) o x = 𝟘
    supply : val p (a,cell) o x = r
    quiet : ∀ n, val p (a,vac) n x = 𝟘

variable {x : H p} {a : Bool} {r : F}
theorem charge (h : Rest p x a r) :
    (val p (a,cell) o (tick p d k x),val p (a,line) o (tick p d k x)) = (r,𝟘) := by
    rw [power,h.mat,mul_zero,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one,h.supply,h.quiet]
theorem waitStep (h : Rest p x a r) (f : val p (a,light) o x = 𝟘) :
    Rest p (tick p d k x) a r := by
    have g := material p d k x a
    rw [f,h.mat,still] at g
    exact ⟨congrArg Prod.snd g,congrArg Prod.fst (charge p d k h),
        fun n => (cable p d k _ _ _).trans (h.quiet _)⟩

def Funded (x : H p) (a : Bool) : Prop :=
    let y := val p (a,line) o (tick p d k x)
    let u := val p (a,cell) o x
    let v := val p (a,cell) o (tick p d k x)
    val p (a,vac) o x = 𝟘 ∧ 𝟘 < y*y ∧ v*v + y*y = u*u ∧ v*v < u*u

theorem ledger (x : H p) (a : Bool) (e : val p (a,vac) o x = 𝟘)
        (f : Live (val p (a,line) o (tick p d k x))) : Funded p d k x a := by
    have g := congrArg r173RotationNorm (power p d k x a)
    rw [r173Rotation_norm_mul,show r173RotationNorm _ = 𝟙 from
        turn_unit ((d a).drive * val p (a,atom) o x),one_mul,e] at g
    unfold r173RotationNorm at g
    dsimp only at g
    rw [mul_zero,add_zero] at g
    refine ⟨e,positive f,g,?_⟩
    have u := TreeR.add_lt_add_right (val p (a,cell) o (tick p d k x) *
        val p (a,cell) o (tick p d k x)) (positive f)
    rw [zero_add,add_comm,g] at u
    exact u

def Active (j : Sensor) := Live j.optical ∧ Live j.drive
theorem fires (h : Rest p x a r) (hr : Live r) (u : Active (d a))
        (f : Live (val p (a,light) o x)) :
    Funded p d k (tick p d k x) a ∧ Live (val p (a,atom) o (tick p d k x)) := by
    have g := material p d k x a
    rw [h.mat,fromEmpty] at g
    have m : Live (val p (a,atom) o (tick p d k x)) := by
        rw [show val p (a,atom) o (tick p d k x) = _ from congrArg Prod.snd g]
        exact TreeR.apart_mul (transverse u.1) f
    have e := (cable p d k x a o).trans (h.quiet i1)
    refine ⟨ledger p d k _ _ e ?_,m⟩
    have b := power p d k (tick p d k x) a
    have z : val p (a,cell) o (tick p d k x) = r := congrArg Prod.fst (charge p d k h)
    rw [z,e,fromEmpty] at b
    rw [show val p (a,line) o (tick p d k (tick p d k x)) = _ from congrArg Prod.snd b]
    exact TreeR.apart_mul (transverse (TreeR.apart_mul u.2 m)) hr

def pulse (u v t : F) := omegaHaarCompletion_add p (lab p u v 𝟘 𝟘)
    (omegaHaarCompletion_scale p t (basis p X i1))
theorem prep (u v t : F) :
    Rest p (pulse p u v t) false u ∧ Rest p (pulse p u v t) true v ∧
    val p X o (pulse p u v t) = 𝟘 ∧ val p Y o (pulse p u v t) = 𝟘 ∧
    val p Y i1 (pulse p u v t) = 𝟘 ∧ val p X i1 (pulse p u v t) = t ∧
    val p Y i2 (pulse p u v t) = 𝟘 := by
    have f (j : Channel) (n : TreeN) :
        val p j n (pulse p u v t) = val p j n (lab p u v 𝟘 𝟘) + t * B p (basis p j n) (basis p X i1) := by
        rw [pulse,val,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
        rfl
    obtain ⟨l,r'⟩ := both p u v 𝟘 𝟘
    have q (b : Bool) (z : F) (e : Prepared p b (lab p u v 𝟘 𝟘) z 𝟘) :
        Rest p (pulse p u v t) b z := by
        constructor
        · rw [f,orth p (by intro h; cases h),mul_zero,add_zero,e.1]
        · rw [f,orth p (by intro h; cases h),mul_zero,add_zero,e.2.1]
        · intro n
          rw [f,orth p (by intro h; cases h),mul_zero,add_zero,e.2.2.2.2]
    refine ⟨q _ _ l,q _ _ r',?_,?_,?_,?_,?_⟩
    · rw [f,(gram p X).2 o i1 (by decide),mul_zero,add_zero,l.2.2.1]
    · rw [f,orth p (show Y ≠ X by decide),mul_zero,add_zero,r'.2.2.1]
    · rw [f,orth p (show Y ≠ X by decide),mul_zero,add_zero,r'.2.2.2.1]
    · rw [f,(gram p X).1,l.2.2.2.1,mul_one,zero_add]
    · rw [f,orth p (show Y ≠ X by decide),mul_zero,add_zero,r'.2.2.2.1]
def Detection (x : H p) (a : Bool) : Prop :=
    let w := tick p d k x
    let m := val p (a,atom) o w
    let l := val p (a,light) o x
    let h := val p (a,heat) o w
    val p (a,atom) o x = 𝟘 ∧ 𝟘 < m*m ∧ h*h+m*m = l*l ∧
        h*h < l*l ∧ Funded p d k w a

theorem detect (h : Rest p x a r) (hr : Live r) (u : Active (d a))
        (f : Live (val p (a,light) o x)) : Detection p d k x a := by
    obtain ⟨debit',m⟩ := fires p d k h hr u f
    have g := congrArg r173RotationNorm (material p d k x a)
    rw [r173Rotation_norm_mul,show r173RotationNorm _ = 𝟙 from
        turn_unit (d a).optical,one_mul,h.mat] at g
    unfold r173RotationNorm at g
    dsimp only at g
    rw [mul_zero,add_zero] at g
    refine ⟨h.mat,positive m,g,?_,debit'⟩
    have b := TreeR.add_lt_add_right (val p (a,heat) o (tick p d k x) *
        val p (a,heat) o (tick p d k x)) (positive m)
    rw [zero_add,add_comm,g] at b
    exact b

def Genuine (k : F) := Live k ∧ Live (𝟙 + -(k*k))
def ExactlyOne (x : H p) := ∃ a n, Detection p d k (run p d k x n) a ∧
    ∀ b j, Detection p d k (run p d k x j) b → b = a ∧ j = n

theorem splitEnergy (u v t : F) :
    let w := tick p d k (pulse p u v t)
    val p X o w * val p X o w + val p Y i1 w * val p Y i1 w = t*t := by
    obtain ⟨_,_,_,_,_,e,f⟩ := prep p u v t
    have h := congrArg r173RotationNorm (paths p d k (pulse p u v t)).1
    rw [r173Rotation_norm_mul,show r173RotationNorm _ = 𝟙 from turn_unit k,one_mul,e,f] at h
    unfold r173RotationNorm at h
    dsimp only at h
    rw [mul_zero,add_zero] at h
    exact h

theorem twoSites {u v t : F} (hu : Live u) (hv : Live v) (ht : Live t)
        (hs : Genuine k) (hd : ∀ a, Active (d a)) :
    let z := pulse p u v t
    Detection p d k (run p d k z i1) false ∧
    Detection p d k (run p d k z i2) true := by
    obtain ⟨l,r',e,f,g,j,q⟩ := prep p u v t
    have h := paths p d k (pulse p u v t)
    have w := h.1
    rw [j,q,fromEmpty] at w
    have r₁ := waitStep p d k r' f
    have r₂ := waitStep p d k r₁ (h.2.trans g)
    refine ⟨detect p d k (waitStep p d k l e) hu (hd false) ?_,
        detect p d k r₂ hv (hd true) ?_⟩
    · have y : val p X o (tick p d k (pulse p u v t)) = (turn k).1 * t := congrArg Prod.fst w
      change Live (val p X o (tick p d k (pulse p u v t)))
      rw [y]
      exact TreeR.apart_mul (direct hs.2) ht
    · have y : val p Y i1 (tick p d k (pulse p u v t)) = (turn k).2 * t := congrArg Prod.snd w
      change Live (val p Y o (tick p d k (tick p d k (pulse p u v t))))
      rw [(paths p d k _).2,y]
      exact TreeR.apart_mul (transverse hs.1) ht

theorem obstruction {u v t : F} (hu : Live u) (hv : Live v) (ht : Live t)
        (hs : Genuine k) (hd : ∀ a, Active (d a)) :
    ¬ ExactlyOne p d k (pulse p u v t) := by
    intro h
    obtain ⟨b,n,_,unique⟩ := h
    obtain ⟨l,r'⟩ := twoSites p d k hu hv ht hs hd
    have e := (unique false i1 l).1.trans (unique true i2 r').1.symm
    cases e

def two : F := 𝟙+𝟙
def sensors : Pair
    | false => ⟨two,𝟙⟩
    | true => ⟨Powered.three,two⟩
theorem working : ∀ a, Active (sensors a) := by
    intro a
    cases a
    · exact ⟨twice,unity⟩
    · refine ⟨?_,twice⟩
      change Live Powered.three
      right
      rw [Powered.three,← ofQ_zero]
      exact ofQ_lt_ofQ (by decide +kernel)
theorem branching : Genuine two := by
    refine ⟨twice,?_⟩
    left
    rw [two,← ofQ_one,← ofQ_add,← ofQ_mul,← ofQ_neg,← ofQ_add,← ofQ_zero]
    exact ofQ_lt_ofQ (by decide +kernel)
theorem oneSource :
    ¬ ExactlyOne p sensors two (pulse p 𝟙 two 𝟙) :=
    obstruction p sensors two unity twice unity branching working
theorem necessary {u v t : F} (hu : Live u) (hv : Live v) (ht : Live t)
        (hd : ∀ a, Active (d a)) (e : ExactlyOne p d k (pulse p u v t)) :
    k*(𝟙 + -(k*k)) = 𝟘 := by
    apply TreeR.eq_of_not_apart
    intro f
    exact obstruction p d k hu hv ht
        ⟨TreeR.apart_of_apart_mul_left f,TreeR.apart_of_apart_mul_right f⟩ hd e
theorem requiresLight (h : Detection p d k x a) : val p (a,light) o x ≠ 𝟘 := by
    intro e
    have f := material p d k x a
    rw [e,h.1,still] at f
    have g : val p (a,atom) o (tick p d k x) = 𝟘 := congrArg Prod.snd f
    have z := h.2.1
    rw [g,mul_zero] at z
    exact TreeR.lt_irrefl _ z

def Clear (x : H p) := (∀ n, val p X (s n) x = 𝟘) ∧ (∀ n, val p Y (s (s n)) x = 𝟘)
theorem gone (u v t : F) : Clear p (tick p d k (pulse p u v t)) := by
    have f (j : Channel) (n : TreeN) :
        val p j n (pulse p u v t) = val p j n (lab p u v 𝟘 𝟘) + t * B p (basis p j n) (basis p X i1) := by
        rw [pulse,val,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
        rfl
    obtain ⟨l,r'⟩ := both p u v 𝟘 𝟘
    constructor
    · intro n
      rw [(upstream p d k _ n).1,f,(gram p X).2 (s (s n)) i1 (by intro e; cases e),
          mul_zero,add_zero,l.2.2.2.1]
    · intro n
      rw [(upstream p d k _ n).2,f,orth p (show Y ≠ X by decide),mul_zero,add_zero,r'.2.2.2.1]
theorem after (u v t : F) (n : TreeN) : Clear p (run p d k (pulse p u v t) (s n)) := by
    induction n with
    | nil => exact gone p d k _ _ _
    | cons h n ih =>
        cases h
        exact ⟨fun j => (upstream p d k (run p d k (pulse p u v t) (s n)) j).1.trans (ih.1 (s j)),
            fun j => (upstream p d k (run p d k (pulse p u v t) (s n)) j).2.trans (ih.2 (s j))⟩

theorem late (u v t : F) (n : TreeN) :
    val p X o (run p d k (pulse p u v t) (s (s n))) = 𝟘 ∧
    val p Y o (run p d k (pulse p u v t) (s (s (s n)))) = 𝟘 := by
    have f := after p d k u v t n
    have e := (paths p d k (run p d k (pulse p u v t) (s n))).1
    rw [f.1 o,f.2 o,still] at e
    exact ⟨congrArg Prod.fst e, (paths p d k (run p d k (pulse p u v t) (s (s n)))).2.trans
        (congrArg Prod.snd e)⟩

def arrival : Bool → TreeN
    | false => i1
    | true => i2
def ray (t : F) : Bool → F
    | false => (turn k).1 * t
    | true => (turn k).2 * t
theorem window (u v t : F) (b : Bool) :
    val p (b,light) o (run p d k (pulse p u v t) (arrival b)) = ray k t b ∧
    Rest p (run p d k (pulse p u v t) (arrival b)) b (if b then v else u) := by
    obtain ⟨l,r',e,f,g,j,q⟩ := prep p u v t
    have h := paths p d k (pulse p u v t)
    have w := h.1
    rw [j,q,fromEmpty] at w
    cases b
    · exact ⟨congrArg Prod.fst w,waitStep p d k l e⟩
    · exact ⟨(paths p d k (tick p d k (pulse p u v t))).2.trans (congrArg Prod.snd w),
          waitStep p d k (waitStep p d k r' f) (h.2.trans g)⟩

theorem onlyTime {u v t : F} {n : TreeN}
        (h : Detection p d k (run p d k (pulse p u v t) n) a) : n = arrival a := by
    have f := requiresLight p d k h
    obtain ⟨_,_,l,r',e,_,_⟩ := prep p u v t
    cases n with
    | nil =>
        cases a
        · exact False.elim (f l)
        · exact False.elim (f r')
    | cons j n =>
        cases j
        cases a
        · cases n with
          | nil => rfl
          | cons m n => cases m; exact False.elim (f (late p d k u v t n).1)
        · cases n with
          | nil => exact False.elim (f ((paths p d k _).2.trans e))
          | cons m n =>
              cases m
              cases n with
              | nil => rfl
              | cons z n => cases z; exact False.elim (f (late p d k u v t n).2)

theorem oneIf {u v t : F} (b : Bool) (hr : Live (if b then v else u))
        (hd : Active (d b)) (f : Live (ray k t b)) (g : ray k t (!b) = 𝟘) :
    ExactlyOne p d k (pulse p u v t) := by
    obtain ⟨e,h⟩ := window p d k u v t b
    refine ⟨b,arrival b,detect p d k h hr hd (by rw [e]; exact f),?_⟩
    intro j n w
    have z := onlyTime p d k w
    subst n
    by_cases q : j = b
    · subst j; exact ⟨rfl,rfl⟩
    have y : j = !b := by cases b <;> cases j <;> first | rfl | exact False.elim (q rfl)
    exact False.elim (requiresLight p d k w ((window p d k u v t j).1.trans
        ((congrArg (ray k t) y).trans g)))
theorem dichotomy : Live k ∨ Live (𝟙 + -(k*k)) := by
    have e := positive unity
    rw [one_mul] at e
    rcases TreeR.lt_cotrans (k*k) e with f|f
    · exact .inl (TreeR.apart_of_apart_mul_left (Or.inr f))
    · have h := TreeR.add_lt_add_right (-(k*k)) f
      rw [add_neg_cancel] at h
      exact .inr (.inr h)
theorem classification {u v t : F} (hu : Live u) (hv : Live v) (ht : Live t)
        (hd : ∀ a, Active (d a)) :
    ExactlyOne p d k (pulse p u v t) ↔ k = 𝟘 ∨ k*k = 𝟙 := by
    constructor
    · intro w
      have e := necessary p d k hu hv ht hd w
      rcases dichotomy k with f|f
      · exact .inr (eq_of_add_neg_eq_zero (TreeR.eq_zero_of_mul_eq_zero_of_apart f e)).symm
      · rw [mul_comm] at e
        exact .inl (TreeR.eq_zero_of_mul_eq_zero_of_apart f e)
    · intro e
      rcases e with f|f
      · subst k
        apply oneIf p d 𝟘 false hu (hd false)
        · simp only [ray,turn_zero,r173RotationOne,one_mul]
          exact ht
        · simp only [Bool.not_false,ray,turn_zero,r173RotationOne,zero_mul]
      · have q : Live k := TreeR.apart_of_mul_eq_one f
        apply oneIf p d k true hv (hd true)
        · exact TreeR.apart_mul (transverse q) ht
        · simp only [Bool.not_true,ray,turn,f,add_neg_cancel,zero_mul]
theorem darkPort {u v t : F} (hu : Live u) (hv : Live v) (ht : Live t)
        (hd : ∀ a, Active (d a)) :
    ExactlyOne p d k (pulse p u v t) ↔ ray k t false = 𝟘 ∨ ray k t true = 𝟘 := by
    rw [classification p d k hu hv ht hd]
    constructor
    · rintro (e|e)
      · right
        simp only [ray,e,turn_zero,r173RotationOne,zero_mul]
      · left
        simp only [ray,turn,e,add_neg_cancel,zero_mul]
    · rintro (e|e)
      · right
        symm
        apply eq_of_add_neg_eq_zero
        apply TreeR.eq_of_not_apart
        intro h
        exact TreeR.ne_of_apart (TreeR.apart_mul (direct h) ht) e
      · left
        apply TreeR.eq_of_not_apart
        intro h
        exact TreeR.ne_of_apart (TreeR.apart_mul (transverse h) ht) e

structure SharedFeed (x y : H p) : Prop where
    left : ∀ n, val p X (s n) x = val p X (s n) y
    right : ∀ n, val p Y n x = val p Y n y
    wire : ∀ n, val p (true,vac) n x = val p (true,vac) n y
    store : val p (true,cell) o x = val p (true,cell) o y
    matter : val p (true,atom) o x = val p (true,atom) o y
theorem independent {x y : H p} {d' : Pair} (q : d true = d' true) (h : SharedFeed p x y) :
    SharedFeed p (tick p d k x) (tick p d' k y) ∧
    val p (true,line) o (tick p d k x) = val p (true,line) o (tick p d' k y) ∧
    val p (true,heat) o (tick p d k x) = val p (true,heat) o (tick p d' k y) := by
    have m : (val p (true,heat) o (tick p d k x),val p (true,atom) o (tick p d k x)) =
         (val p (true,heat) o (tick p d' k y),val p (true,atom) o (tick p d' k y)) := by
        rw [material,material,q,h.right,h.matter]
    have b : (val p (true,cell) o (tick p d k x),val p (true,line) o (tick p d k x)) =
         (val p (true,cell) o (tick p d' k y),val p (true,line) o (tick p d' k y)) := by
        rw [power,power,q,h.matter,h.store,h.wire]
    refine ⟨⟨?_,?_,?_,congrArg Prod.fst b,congrArg Prod.snd m⟩,
        congrArg Prod.snd b,congrArg Prod.fst m⟩
    · intro n
      rw [(upstream p d k x n).1,(upstream p d' k y n).1,h.left]
    · intro n
      cases n with
      | nil => exact (paths p d k x).2.trans ((h.right i1).trans (paths p d' k y).2.symm)
      | cons j n =>
        cases j
        cases n with
        | nil =>
            have e := (paths p d k x).1
            rw [h.left,h.right,← (paths p d' k y).1] at e
            exact congrArg Prod.snd e
        | cons i n =>
            cases i
            exact (upstream p d k x n).2.trans ((h.right _).trans (upstream p d' k y n).2.symm)
    · intro n
      rw [cable,cable,h.wire]
theorem noRemote {x y : H p} {d' : Pair} (q : d true = d' true)
        (h : SharedFeed p x y) (n : TreeN) :
    SharedFeed p (run p d k x n) (run p d' k y n) ∧
    val p (true,line) o (run p d k x (s n)) = val p (true,line) o (run p d' k y (s n)) ∧
    val p (true,heat) o (run p d k x (s n)) = val p (true,heat) o (run p d' k y (s n)) := by
    have e : SharedFeed p (run p d k x n) (run p d' k y n) := by
        induction n with
        | nil => exact h
        | cons j n ih => cases j; exact (independent p d k q ih).1
    exact ⟨e,(independent p d k q e).2⟩
theorem initialEnergy (u v t : F) :
    B p (pulse p u v t) (pulse p u v t) = (u*u+v*v)+t*t := by
    obtain ⟨l,r',_,_,_,j,_⟩ := prep p u v t
    have e : B p (basis p (false,cell) o) (pulse p u v t) = u := l.supply
    have f : B p (basis p (true,cell) o) (pulse p u v t) = v := r'.supply
    unfold val at j
    conv => lhs; arg 2; unfold pulse lab packet
    simp only [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        e,f,j,zero_mul,add_zero]
theorem noLight (u v : F) (b : Bool) (n : TreeN) :
    ¬ Detection p d k (run p d k (pulse p u v 𝟘) n) b := by
    intro h
    have e := onlyTime p d k h
    subst n
    apply requiresLight p d k h
    rw [(window p d k u v 𝟘 b).1]
    cases b <;> exact mul_zero _
theorem fullBalance (a : Bool) (x : H p) :
    let w := tick p d k x
    let r := val p (a,cell) o
    let y := val p (a,line) o w
    let v := val p (a,vac) o x
    r w*r w+y*y = r x*r x+v*v := by
    have e := congrArg r173RotationNorm (power p d k x a)
    rw [r173Rotation_norm_mul,show r173RotationNorm _ = 𝟙 from
        turn_unit ((d a).drive * val p (a,atom) o x),one_mul] at e
    exact e
end CNNA.Source
