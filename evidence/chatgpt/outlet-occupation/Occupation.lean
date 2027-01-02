import CountCheck
open CNNA.Powered CNNA.Powered.Arm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit denominator recip recip_spec)
namespace CNNA.Occupation
set_option maxHeartbeats 450000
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
open CNNA.Wave CNNA.Traces
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
variable (p : N) (k : F) (d : Bool → F)
theorem idem (a : Bool) (x : H p) : cut p a (cut p a x) = cut p a x :=
    omegaHaarCompletion_reminimize_idem p _ _
theorem adj (a : Bool) (x y : H p) : B p (cut p a x) y = B p x (cut p a y) :=
    omegaHaarCompletion_reminimize_selfAdjoint p _ _ _
theorem away {a b : Bool} (g : a ≠ b) {x : H p} (h : cut p a x = x) :
    station p d b x = x := by
    have e : shift p (output b) x = x := by
        apply ff_lateral_limit_off_bank
        intro n
        exact ⟨foreign p h (j := (b,line)) (fun v => g (congrArg Prod.fst v)) n,
            foreign p h (j := (b,vac)) (by intro v; cases v) n⟩
    rw [station,e]
    exact unchanged p (foreign p h (by intro v; cases v) o)
        (foreign p h (fun v => g (congrArg Prod.fst v)) o) _
theorem onRail {a : Bool} {x : H p} (h : cut p a x = x) :
    tick p k d x = shift p (output a) x := by
    have m : mix p k x = x :=
        unchanged p (foreign p h (by intro v; cases v) o) (foreign p h (by intro v; cases v) o) k
    have w : val p (a,line) o (shift p (output a) x) = 𝟘 :=
        (flow p (output a) x o).2.1.trans (foreign p h (by intro v; cases v) o)
    have z : cut p a (shift p (output a) x) = shift p (output a) x :=
        ff_lateral_limit_outgoing p _ x h
    have r : station p d a x = shift p (output a) x :=
        unchanged p (foreign p z (by intro v; cases v) o) w _
    rw [tick,m]
    cases a
    · rw [r,away p d (by decide : false ≠ true) z]
    · rw [away p d (by decide : true ≠ false) h,r]
theorem entry (a : Bool) (x : H p) :
    wt p (cut p a (tick p k d x)) =
    wt p (cut p a x) + mouth p a (tick p k d x) * mouth p a (tick p k d x) := by
    let g := pipe _ _ (output a)
    let v := L p g true (tick p k d x)
    have e : L p g false v = tick p k d x := ff_lateral_limit_inverse p g true _
    have c : cut p a v = cut p a x := by
        apply omegaHaarCompletion_pair_ext p
        intro u
        rw [← adj,← adj p a u x,← ff_lateral_limit_pair p g false (cut p a u) v,e]
        change B p (shift p (output a) (cut p a u)) _ = _
        rw [← onRail p k d (idem p a u),iso]
    have m : B p (ffLateralIn p g o) v = mouth p a (tick p k d x) := by
        rw [← ff_lateral_limit_pair p g false _ v,e,(ff_lateral_limit_arrows p g o).1]
        rfl
    have f := ff_lateral_limit_capture_energy p g v
    rw [e,m] at f
    unfold wt
    rw [← c,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    exact f

def mass (a : Bool) (x : H p) := wt p (cut p a x)
def rest (a : Bool) (x : H p) := omegaHaarCompletion_difference p x (cut p a x)
theorem complement (a : Bool) (x : H p) :
    wt p (rest p a x) + mass p a x = wt p x := by
    unfold mass wt rest
    have e : B p (cut p a x) x = B p (cut p a x) (cut p a x) := by
        rw [← adj p a (cut p a x),idem]
    rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right,e,← adj p a x x,e,add_neg_cancel,neg_zero,
        add_zero,add_assoc,add_comm (-_),add_neg_cancel,add_zero]
theorem transfer (a : Bool) (x : H p) :
    wt p (rest p a (tick p k d x)) +
        mouth p a (tick p k d x) * mouth p a (tick p k d x) = wt p (rest p a x) := by
    have e := complement p a (tick p k d x)
    unfold mass at e
    rw [entry,add_comm (wt p (cut p a x)),← add_assoc,show wt p (tick p k d x) = wt p x from iso p k d x x,
        ← complement p a x] at e
    exact add_right_cancel e

theorem cumulative (a : Bool) (x : H p) (n : TreeN) :
    mass p a (Wave.run p k d x n) = mass p a x + historySum (signal p k d x a) n := by
    induction n with
    | nil => exact (add_zero _).symm
    | cons i n ih =>
        cases i
        change wt p (cut p a (tick p k d (Wave.run p k d x n))) =
            mass p a x + historySum _ (s n)
        rw [entry,sumNext,readSignal,← add_assoc,← ih]
        rfl

def channel (a inside : Bool) (x : H p) := if inside then cut p a x else rest p a x
def sector (a i j : Bool) (x y : H p) :=
    wt p (channel p a i x) * wt p (channel p a j y)
def empty (a : Bool) (x y : H p) := sector p a false false x y
def one (a : Bool) (x y : H p) := sector p a true false x y + sector p a false true x y
def two (a : Bool) (x y : H p) := sector p a true true x y
theorem partition (a : Bool) (x y : H p) :
    empty p a x y + one p a x y + two p a x y = wt p x * wt p y := by
    unfold empty one two sector
    rw [← add_assoc,add_assoc (_ + _),← right_distrib,← right_distrib,← left_distrib]
    exact congrArg (fun z => z * (wt p (rest p a y) + mass p a y)) (complement p a x) |>.trans
        (congrArg (fun z => wt p x * z) (complement p a y))
theorem orthogonal (a : Bool) (x y : H p) : B p (cut p a x) (rest p a y) = 𝟘 := by
    rw [rest,omegaHaarCompletion_pair_difference_right,← adj p a (cut p a x) y,idem,add_neg_cancel]
theorem separateCuts (x : H p) :
    cut p true (cut p false x) = Z p ∧ cut p false (cut p true x) = Z p :=
    ⟨history p 𝟘 full (by decide : true ≠ false) x o,history p 𝟘 full (by decide : false ≠ true) x o⟩
def coincidence (x y : H p) :=
    mass p false x * mass p true y + mass p true x * mass p false y

structure Bench where
    left : H p
    right : H p
    supplyState : H p
def drive (a : Bool) (x y : H p) := mouth p a x * mouth p a x + mouth p a y * mouth p a y
def pulse (a : Bool) (x y : H p) :=
    spin p (a,cell) (a,atom) (drive p a x y)
def unpulse (a : Bool) (x y : H p) :=
    back p (a,cell) (a,atom) (drive p a x y)
def advance (b : Bench p) : Bench p :=
    let x := tick p k d b.left
    let y := tick p k d b.right
    ⟨x,y,pulse p true x y (pulse p false x y b.supplyState)⟩
def undo (b : Bench p) : Bench p :=
    ⟨reverseTick p k d b.left,reverseTick p k d b.right,
        unpulse p false b.left b.right (unpulse p true b.left b.right b.supplyState)⟩
theorem reverse (b : Bench p) :
    undo p k d (advance p k d b) = b ∧ advance p k d (undo p k d b) = b := by
    have e (a : Bool) (x y z : H p) : unpulse p a x y (pulse p a x y z) = z :=
        r174AmbientRotation_inverse p _ _ _ (frame p (terminals a)) _ (turn_unit _)
    have f (a : Bool) (x y z : H p) : pulse p a x y (unpulse p a x y z) = z :=
        backwards p (terminals a) _ _
    cases b with
    | mk x y z =>
        dsimp only [advance,undo]
        rw [e,e,(Wave.inverse p k d x).1,(Wave.inverse p k d y).1,
            (Wave.inverse p k d x).2,(Wave.inverse p k d y).2,f,f]
        exact ⟨rfl,rfl⟩

def mean (a : Bool) (x y : H p) := one p a x y + (two p a x y + two p a x y)
theorem normalized (a : Bool) {x y : H p} (hx : wt p x = 𝟙) (hy : wt p y = 𝟙) :
    mean p a x y = mass p a x + mass p a y := by
    unfold mean one two sector
    rw [rearrange,← left_distrib,← right_distrib]
    change mass p a x * (wt p (rest p a y) + mass p a y) +
        (wt p (rest p a x) + mass p a x) * mass p a y = _
    rw [complement,complement,hx,hy,one_mul,mul_one]
theorem gainCount (a : Bool) (b : Bench p) (hx : wt p b.left = 𝟙) (hy : wt p b.right = 𝟙) :
    let c := advance p k d b
    mean p a c.left c.right = mean p a b.left b.right + drive p a c.left c.right := by
    have e (x : H p) (h : wt p x = 𝟙) : wt p (tick p k d x) = 𝟙 :=
        (iso p k d x x).trans h
    dsimp only [advance]
    rw [normalized p a (e _ hx) (e _ hy),normalized p a hx hy]
    unfold mass drive
    rw [entry,entry,rearrange]
theorem shared (a : Bool) (b : Bench p) :
    let c := advance p k d b
    (reserve p a c.supplyState,outputLevel p a c.supplyState) =
        M (turn (drive p a c.left c.right)) (reserve p a b.supplyState,outputLevel p a b.supplyState) := by
    dsimp only [advance,pulse,reserve,outputLevel]
    cases a
    · rw [outside p (terminals true) (by decide) (by decide),
          outside p (terminals true) (by decide) (by decide),readSpin p (terminals false)]
    · rw [readSpin p (terminals true),outside p (terminals false) (by decide) (by decide),
          outside p (terminals false) (by decide) (by decide)]
def localEnergy (a : Bool) (u : H p) := r173RotationNorm (reserve p a u,outputLevel p a u)
theorem localBalance (a : Bool) (b : Bench p) :
    localEnergy p a (advance p k d b).supplyState = localEnergy p a b.supplyState := by
    have e := shared p k d a b
    dsimp only at e
    unfold localEnergy
    rw [e,r173Rotation_norm_mul,show r173RotationNorm _ = 𝟙 from
        turn_unit (drive p a (advance p k d b).left (advance p k d b).right),one_mul]
theorem globalBalance (b : Bench p) :
    let c := advance p k d b
    wt p c.left = wt p b.left ∧ wt p c.right = wt p b.right ∧
        wt p c.supplyState = wt p b.supplyState := by
    refine ⟨iso p k d _ _,iso p k d _ _,?_⟩
    dsimp only [advance,wt,pulse,spin]
    rw [r174AmbientRotation_pair p _ _ _ _ (frame p (terminals true)) _ (turn_unit _),
        r174AmbientRotation_pair p _ _ _ _ (frame p (terminals false)) _ (turn_unit _)]
def source (a : Bool) := basis p (a,light) o
theorem sourceUnit (a : Bool) : wt p (source p a) = 𝟙 := (gram p _).1 _
theorem sourceReady (a : Bool) : Clean p (source p a) :=
    fun _ _ => orth p (by intro h; cases h) _ _
theorem clear (a b : Bool) : mass p a (source p b) = 𝟘 := by
    have e : cut p a (source p b) = Z p :=
        ff_buffer_read_cross p (.side TreeZ.zeroZ (s o) (by decide) []) width (pin (a,line))
            (pin (b,light)) (fun v => distinct (by intro h; cases h) (Child.ext v)) o
    rw [mass,e,wt,omegaHaarCompletion_pair_zero_right]
theorem splitPorts (a : Bool) :
    let x := tick p k full (source p a)
    (mouth p false x,mouth p true x) =
        if a then (-(turn k).2,(turn k).1) else ((turn k).1,(turn k).2) := by
    dsimp only [mouth]
    rw [(matched p k false (sourceReady p a)).2,(matched p k true (sourceReady p a)).2,
        mix,readSpin p split]
    cases a
    · rw [show val p (false,light) o (source p false) = 𝟙 from (gram p _).1 _,
          show val p (true,light) o (source p false) = 𝟘 from orth p (by decide) _ _,Source.fromEmpty,
          mul_one,mul_one]
      rfl
    · rw [show val p (true,light) o (source p true) = 𝟙 from (gram p _).1 _,
          show val p (false,light) o (source p true) = 𝟘 from orth p (by decide) _ _]
      simp only [r173RotationMul,mul_zero,mul_one,zero_add,ite_true]
theorem massAt (a b : Bool) :
    let x := tick p k full (source p b)
    mass p a x = mouth p a x * mouth p a x := by
    dsimp only [mass]
    rw [entry,show wt p (cut p a (source p b)) = 𝟘 from clear p a b,zero_add]
theorem equalDrive (a : Bool) :
    drive p a (tick p k full (source p false)) (tick p k full (source p true)) = 𝟙 := by
    have x := splitPorts p k false
    have y := splitPorts p k true
    dsimp only [Bool.false_eq_true,ite_false,ite_true] at x y
    unfold drive
    cases a
    · rw [(Prod.mk.inj x).1,(Prod.mk.inj y).1,neg_mul,mul_neg,neg_neg]
      exact turn_unit k
    · rw [(Prod.mk.inj x).2,(Prod.mk.inj y).2,add_comm]
      exact turn_unit k

def prepared (u v : F) : Bench p := ⟨source p false,source p true,lab p u v 𝟘 𝟘⟩
theorem response (u v : F) (a : Bool) :
    let z := (advance p k full (prepared p u v)).supplyState
    (reserve p a z,outputLevel p a z) = (𝟘,if a then v else u) := by
    have e := shared p k full a (prepared p u v)
    dsimp only [advance,prepared,reserve,outputLevel] at e ⊢
    rw [equalDrive,turn_one] at e
    obtain ⟨h,g⟩ := Powered.both p u v 𝟘 𝟘
    cases a
    · rw [e,h.2.1,h.1]
      simp only [OmegaCellTreeN.quarter,r173RotationMul,zero_mul,one_mul,neg_zero,add_zero,
          Bool.false_eq_true,ite_false]
    · rw [e,g.2.1,g.1]
      simp only [OmegaCellTreeN.quarter,r173RotationMul,zero_mul,one_mul,neg_zero,add_zero,ite_true]
def sq (u : F) := u*u
theorem jointWeights :
    let x := tick p k full (source p false)
    let y := tick p k full (source p true)
    coincidence p x y = sq (sq (turn k).1) + sq (sq (turn k).2) ∧
        ∀ a, two p a x y = sq (turn k).1 * sq (turn k).2 := by
    have u := splitPorts p k false
    have v := splitPorts p k true
    dsimp only [Bool.false_eq_true,ite_false,ite_true] at u v
    have f (i j : Bool) := massAt p k i j
    dsimp only at f
    dsimp only [coincidence]
    constructor
    · rw [f,f,f,f,(Prod.mk.inj u).1,(Prod.mk.inj u).2,(Prod.mk.inj v).1,(Prod.mk.inj v).2,
          neg_mul,mul_neg (turn k).2,neg_neg]
      rfl
    intro a
    change mass p a (tick p k full (source p false)) * mass p a (tick p k full (source p true)) = _
    rw [f,f]
    cases a
    · rw [(Prod.mk.inj u).1,(Prod.mk.inj v).1,neg_mul,mul_neg (turn k).2,neg_neg]
      rfl
    · rw [(Prod.mk.inj u).2,(Prod.mk.inj v).2,mul_comm]
      rfl
theorem overlap (hk : Source.Genuine k) (a : Bool) :
    𝟘 < two p a (tick p k full (source p false)) (tick p k full (source p true)) := by
    rw [(jointWeights p k).2]
    have h := Source.positive (TreeR.apart_mul (Source.direct hk.2) (Source.transverse hk.1))
    rw [mul_mul_mul_comm] at h
    exact h
def train (a : Bool) := A p (basis p (a,vac) o) (basis p (a,vac) (s o))
def openIn : Bool → F := fun _ => 𝟘
theorem straight (a : Bool) (x : H p) :
    mouth p a (tick p k openIn x) = val p (a,vac) o x := by
    have h := fresh p k openIn a x
    rw [openIn,turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one] at h
    exact (Prod.mk.inj h).2
theorem successive (a : Bool) :
    let x := train p a
    let y := tick p k openIn x
    let z := tick p k openIn y
    mouth p a y = 𝟙 ∧ mouth p a z = 𝟙 ∧
    ∀ n, CountCheck.counted p k openIn x n (TreeZ.oneZ + TreeZ.oneZ) = Z p := by
    dsimp only
    rw [straight p k a (tick p k openIn _),feed,straight]
    refine ⟨?_,?_,fun n => (CountCheck.countAgrees p k openIn _ n).2.2 _ (by decide +kernel) (by decide +kernel)⟩
    · rw [val,train,omegaHaarCompletion_pair_add_right,(gram p _).1,(gram p _).2 _ _ (by decide),add_zero]
    · rw [val,train,omegaHaarCompletion_pair_add_right,(gram p _).1,(gram p _).2 _ _ (by decide),zero_add]

def visit (a active : Bool) (x : H p) :=
    if active then spin p (a,cell) (a,atom) 𝟙 x else x
def erase (a active : Bool) (x : H p) :=
    if active then back p (a,cell) (a,atom) 𝟙 x else x
theorem recoverVisit (a i : Bool) (x : H p) :
    erase p a i (visit p a i x) = x ∧ visit p a i (erase p a i x) = x := by
    cases i
    · exact ⟨rfl,rfl⟩
    exact ⟨r174AmbientRotation_inverse p _ _ _ (frame p (terminals a)) _ (turn_unit 𝟙),
        backwards p (terminals a) _ _⟩
theorem click (a : Bool) (x : H p) :
    reserve p a (visit p a true x) = -outputLevel p a x ∧
    outputLevel p a (visit p a true x) = reserve p a x := by
    have e := readSpin p (terminals a) 𝟙 x
    rw [turn_one] at e
    simp only [OmegaCellTreeN.quarter,r173RotationMul,zero_mul,one_mul,zero_add,add_zero] at e
    exact Prod.mk.inj e
theorem perVisit (a i : Bool) (x : H p) :
    localEnergy p a (visit p a i x) = localEnergy p a x := by
    cases i
    · rfl
    unfold localEnergy r173RotationNorm
    dsimp only
    rw [(click p a x).1,(click p a x).2,neg_mul,mul_neg,neg_neg,add_comm]
def conditional (a i j : Bool) (x : H p) := visit p a j (visit p a i x)
theorem twoVisits (a : Bool) (x : H p) :
    reserve p a (conditional p a true true x) = -reserve p a x ∧
    outputLevel p a (conditional p a true true x) = -outputLevel p a x := by
    unfold conditional
    rw [(click p a _).1,(click p a (visit p a true x)).2,(click p a x).1,(click p a x).2]
    exact ⟨rfl,rfl⟩
def atMouth (a : Bool) (x : H p) := sq (mouth p a x)
def conditionedSignal (a : Bool) (x y z : H p) :=
    let u := atMouth p a x
    let v := atMouth p a y
    let energy := fun i j => sq (outputLevel p a (conditional p a i j z))
    (wt p x + -u)*(wt p y + -v)*energy false false +
    (u*(wt p y + -v)*energy true false + (wt p x + -u)*v*energy false true) +
    u*v*energy true true
theorem singleSector (a : Bool) (x y z : H p) (e : outputLevel p a z = 𝟘)
        (h : wt p x = 𝟙) (g : wt p y = 𝟙) :
    conditionedSignal p a x y z =
        (atMouth p a x * (𝟙 + -atMouth p a y) + (𝟙 + -atMouth p a x) * atMouth p a y) *
            sq (reserve p a z) := by
    have f : outputLevel p a (conditional p a true false z) = reserve p a z := (click p a z).2
    have j : outputLevel p a (conditional p a false true z) = reserve p a z := (click p a z).2
    have m : outputLevel p a (conditional p a false false z) = 𝟘 := e
    dsimp only [conditionedSignal]
    rw [m,f,j,(twoVisits p a z).2,e,neg_zero,show sq 𝟘 = 𝟘 from zero_mul _,mul_zero,mul_zero,
        zero_add,add_zero,h,g,← right_distrib]
theorem conditionalWeight (a : Bool) (z : H p) (e : outputLevel p a z = 𝟘) :
    let x := tick p k full (source p false)
    let y := tick p k full (source p true)
    conditionedSignal p a x y z = coincidence p x y * sq (reserve p a z) := by
    have u := splitPorts p k false
    have v := splitPorts p k true
    dsimp only [Bool.false_eq_true,ite_false,ite_true] at u v
    have h (b : Bool) : wt p (tick p k full (source p b)) = 𝟙 :=
        (iso p k full _ _).trans (sourceUnit p b)
    have g : sq (turn k).1 + sq (turn k).2 = 𝟙 := turn_unit k
    have c : 𝟙 + -sq (turn k).2 = sq (turn k).1 := by
        rw [← g,add_assoc,add_neg_cancel,add_zero]
    have t : 𝟙 + -sq (turn k).1 = sq (turn k).2 := by
        rw [← g,add_comm (sq (turn k).1),add_assoc,add_neg_cancel,add_zero]
    have j : sq (-(turn k).2) = sq (turn k).2 := by
        rw [sq,neg_mul,mul_neg,neg_neg]; rfl
    dsimp only
    rw [singleSector p a _ _ z e (h false) (h true),(jointWeights p k).1]
    unfold atMouth
    cases a
    · rw [(Prod.mk.inj u).1,(Prod.mk.inj v).1,j,c,t]; rfl
    · rw [(Prod.mk.inj u).2,(Prod.mk.inj v).2,c,t,add_comm]; rfl
end CNNA.Occupation
