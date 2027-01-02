import RegisterCheck
import Phase3_0244.CL205GCount
open CNNA.Powered CNNA.Powered.Arm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit denominator recip recip_spec)
namespace CNNA.Traces
set_option maxHeartbeats 180000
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
open CNNA.Wave CNNA.Wave.RegisterCheck CNNA.Wave.RegisterCheck.Mark
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
variable (p : N) (k : F) (d : Bool → F)
abbrev Layers := Mark → H p
def mouth (a : Bool) := val p (a,line) o
def changeAt (a : Bool) (x y : H p) :=
    A p x (S p (mouth p a y + -mouth p a x) (basis p (a,line) o))
theorem evaluation (a : Bool) (x y u : H p) :
    B p u (changeAt p a x y) = B p u x +
        (mouth p a y + -mouth p a x) * B p u (basis p (a,line) o) := by
    rw [changeAt,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right]
theorem hit (a : Bool) (x y : H p) : mouth p a (changeAt p a x y) = mouth p a y := by
    change B p _ (changeAt p a x y) = _
    rw [evaluation,(gram p (a,line)).1,mul_one]
    change mouth p a x + _ = _
    rw [add_comm,add_assoc,add_comm (-mouth p a x),add_neg_cancel,add_zero]
theorem miss (a : Bool) (x y : H p) {j : Channel} (g : j ≠ (a,line)) (n : TreeN) :
    val p j n (changeAt p a x y) = val p j n x := by
    unfold val
    rw [evaluation,orth p g,mul_zero,add_zero]
theorem same (a : Bool) {x y : H p} (h : mouth p a y = mouth p a x) :
    changeAt p a x y = x := by
    rw [changeAt,h,add_neg_cancel,omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]
theorem twice (a : Bool) (x y : H p) :
    changeAt p a (changeAt p a x y) (changeAt p a y x) = x := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    rw [evaluation,hit,hit,evaluation,add_assoc,← right_distrib]
    rw [add_assoc,← add_assoc (-mouth p a x),add_comm (-mouth p a x),add_neg_cancel,
        zero_add,add_neg_cancel,zero_mul,add_zero]
def toggle : Bool → Mark → Mark
    | false,idle => onlyA
    | false,onlyA => idle
    | false,onlyB => Mark.both
    | false,Mark.both => onlyB
    | true,idle => onlyB
    | true,onlyB => idle
    | true,onlyA => Mark.both
    | true,Mark.both => onlyA
def gate (a : Bool) (x : Layers p) : Layers p := fun r => changeAt p a (x r) (x (toggle a r))
theorem cancelGate (a : Bool) (x : Layers p) : gate p a (gate p a x) = x := by
    funext r
    have e : toggle a (toggle a r) = r := by cases a <;> cases r <;> rfl
    unfold gate
    rw [e,twice]
def advance (x : Layers p) : Layers p := fun r => tick p k d (x r)
def step (x : Layers p) := gate p true (gate p false (advance p k d x))
def backStep (x : Layers p) : Layers p :=
    fun r => reverseTick p k d (gate p false (gate p true x) r)
theorem undoStep (x : Layers p) : backStep p k d (step p k d x) = x := by
    funext r
    rw [backStep,step,cancelGate,cancelGate]
    exact (inverse p k d (x r)).1
theorem redoStep (x : Layers p) : step p k d (backStep p k d x) = x := by
    have e : advance p k d (backStep p k d x) = gate p false (gate p true x) :=
        funext fun r => (inverse p k d _).2
    rw [step,e,cancelGate,cancelGate]

theorem confined {a : Bool} {x : H p} (h : cut p a x = x) :
    cut p a (tick p k d x) = tick p k d x ∧ ∀ b, mouth p b (tick p k d x) = 𝟘 := by
    have e : mix p k x = x :=
        unchanged p (foreign p h (by intro v; cases v) o) (foreign p h (by intro v; cases v) o) k
    constructor
    · rw [tick,e]
      exact localKeep p d (localKeep p d h)
    intro b
    have q := fresh p k d b x
    rw [e,foreign p h (j := (b,light)) (by intro v; cases v),
        foreign p h (j := (b,vac)) (by intro v; cases v),Source.still] at q
    exact (Prod.mk.inj q).2
theorem attached {a : Bool} {x : H p} (h : cut p a x = x) (y : H p) :
    cut p a (changeAt p a x y) = changeAt p a x y := by
    have e : cut p a (basis p (a,line) o) = basis p (a,line) o :=
        ff_buffer_read_same p (.side TreeZ.zeroZ (s o) (by decide) []) width (pin (a,line)) o
    unfold cut at *
    rw [changeAt,omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_scale,h,e]
theorem vacuum : tick p k d (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro u
    have e := iso p k d (reverseTick p k d u) (Z p)
    rw [(inverse p k d u).2,omegaHaarCompletion_pair_zero_right] at e
    rw [e,omegaHaarCompletion_pair_zero_right]
def Safe (x : Layers p) :=
    cut p false (x onlyA) = x onlyA ∧ cut p true (x onlyB) = x onlyB ∧ x Mark.both = Z p
def seed (x : H p) : Layers p
    | idle => x
    | _ => Z p
theorem start (x : H p) : Safe p (seed p x) := by
    refine ⟨?_,?_,rfl⟩ <;> unfold cut <;> exact omegaHaarCompletion_reminimize_zero p _
theorem preserve {x : Layers p} (h : Safe p x) : Safe p (step p k d x) := by
    let y := advance p k d x
    have a := confined p k d h.1
    have b := confined p k d h.2.1
    have z : y Mark.both = Z p := by
        change tick p k d (x Mark.both) = _
        rw [h.2.2,vacuum]
    have w (i : Bool) : mouth p i (y Mark.both) = 𝟘 := by
        rw [z]; exact omegaHaarCompletion_pair_zero_right p _
    have f : gate p false y Mark.both = y Mark.both := same p false ((b.2 false).trans (w false).symm)
    have g : gate p false y onlyB = y onlyB := same p false ((w false).trans (b.2 false).symm)
    have j : mouth p true (gate p false y onlyA) = 𝟘 :=
        (miss p false (y onlyA) (y idle) (j := (true,line)) (by decide) o).trans (a.2 true)
    have t : mouth p true (gate p false y Mark.both) = 𝟘 := by rw [f,w]
    refine ⟨?_,?_,?_⟩
    · have e : step p k d x onlyA = gate p false y onlyA := same p true (t.trans j.symm)
      rw [e]
      exact attached p a.1 (y idle)
    · apply attached
      change cut p true (gate p false y onlyB) = gate p false y onlyB
      rw [g]
      exact b.1
    · have e : step p k d x Mark.both = gate p false y Mark.both := same p true (j.trans t.symm)
      rw [e,f,z]
def orbit (x : H p) (n : TreeN) := UnaryPath.iterate (step p k d) n (seed p x)
theorem allTimes (x : H p) (n : TreeN) : Safe p (orbit p k d x n) := by
    induction n with
    | nil => exact start p x
    | cons i n ih => cases i; exact preserve p k d ih

def total (f : Mark → F) := (f idle + f onlyA) + (f onlyB + f Mark.both)
theorem rearrange (a b c d : F) : a+b+(c+d) = a+c+(b+d) := by
    rw [add_assoc,← add_assoc b c,add_comm b c,add_assoc c b,← add_assoc]
theorem regroup {f g : Mark → F} (a : Bool)
        (e : ∀ r, f r + f (toggle a r) = g r + g (toggle a r)) : total f = total g := by
    unfold total
    cases a
    · change f idle + f (toggle false idle) + (f onlyB + f (toggle false onlyB)) = _
      rw [e,e]; rfl
    · rw [rearrange,rearrange (g idle)]
      change f idle + f (toggle true idle) + (f onlyA + f (toggle true onlyA)) = _
      rw [e,e]; rfl
theorem scatterSum (a : Bool) (x y u : H p) :
    B p u (changeAt p a x y) + B p u (changeAt p a y x) = B p u x + B p u y := by
    rw [evaluation,evaluation,rearrange,← right_distrib]
    rw [add_assoc (mouth p a y),← add_assoc (-mouth p a x),add_comm (-mouth p a x),
        add_neg_cancel,zero_add,add_neg_cancel,zero_mul,add_zero]
def observe (u : H p) (x : Layers p) := total fun r => B p u (x r)
theorem sumGate (a : Bool) (u : H p) (x : Layers p) :
    observe p u (gate p a x) = observe p u x := by
    apply regroup a
    intro r
    have e : toggle a (toggle a r) = r := by cases a <;> cases r <;> rfl
    unfold gate
    rw [e,scatterSum]
theorem reconstruction (x u : H p) (n : TreeN) :
    observe p u (orbit p k d x n) = B p u (Wave.run p k d x n) := by
    induction n generalizing u with
    | nil =>
        change observe p u (seed p x) = B p u x
        simp only [observe,total,seed,omegaHaarCompletion_pair_zero_right,add_zero]
    | cons i n ih =>
        cases i
        change observe p u (gate p true (gate p false (advance p k d (orbit p k d x n)))) =
            B p u (tick p k d (Wave.run p k d x n))
        have e (y : H p) : B p u (tick p k d y) = B p (reverseTick p k d u) y := by
            have f := iso p k d (reverseTick p k d u) y
            rw [(inverse p k d u).2] at f
            exact f
        rw [sumGate,sumGate,e,← ih]
        unfold observe advance
        exact congrArg total (funext fun r => e _)

def wt (x : H p) := B p x x
theorem replaceWeight (a : Bool) (x y : H p) :
    wt p (changeAt p a x y) = wt p x +
        (mouth p a y * mouth p a y + -(mouth p a x * mouth p a x)) := by
    unfold wt
    rw [evaluation,omegaHaarCompletion_pair_comm p (changeAt p a x y) x,evaluation,
        omegaHaarCompletion_pair_comm p x (basis p (a,line) o),
        omegaHaarCompletion_pair_comm p (changeAt p a x y) (basis p (a,line) o)]
    change B p x x + (_ * mouth p a x) + (_ * mouth p a (changeAt p a x y)) = _
    rw [hit,add_assoc,right_distrib,right_distrib,neg_mul,neg_mul,mul_comm (mouth p a x) (mouth p a y),
        rearrange (mouth p a y * mouth p a x)]
    rw [add_comm (mouth p a y * mouth p a x),add_assoc,← add_assoc (mouth p a y * mouth p a x),
        add_comm (mouth p a y * mouth p a x) (-(mouth p a x * mouth p a x)),add_assoc (-(mouth p a x * mouth p a x)),add_neg_cancel,add_zero]
theorem gateWeight (a : Bool) (x : Layers p) :
    total (fun r => wt p (gate p a x r)) = total (fun r => wt p (x r)) := by
    apply regroup a
    intro r
    have e : toggle a (toggle a r) = r := by cases a <;> cases r <;> rfl
    unfold gate
    rw [e,replaceWeight,replaceWeight,rearrange]
    generalize mouth p a (x r) * mouth p a (x r) = u
    generalize mouth p a (x (toggle a r)) * mouth p a (x (toggle a r)) = v
    rw [add_assoc v,← add_assoc (-u),add_comm (-u),add_neg_cancel,zero_add,add_neg_cancel,add_zero]
theorem weight (x : H p) (n : TreeN) :
    total (fun r => wt p (orbit p k d x n r)) = wt p x := by
    induction n with
    | nil =>
        change total (fun r => wt p (seed p x r)) = _
        simp only [total,seed,wt,omegaHaarCompletion_pair_zero_right,add_zero]
    | cons i n ih =>
        cases i
        change total (fun r => wt p (gate p true (gate p false (advance p k d (orbit p k d x n))) r)) = _
        rw [gateWeight,gateWeight]
        simp only [advance,wt,iso]
        exact ih

def flag (a : Bool) := toggle a idle
theorem branch (x : H p) (n : TreeN) (a : Bool) :
    let y := advance p k d (orbit p k d x n)
    orbit p k d x (s n) (flag a) = changeAt p a (y (flag a)) (y idle) := by
    let y := advance p k d (orbit p k d x n)
    have h := allTimes p k d x n
    have e : y Mark.both = Z p := by
        change tick p k d _ = _
        rw [h.2.2,vacuum]
    have w (i : Bool) : mouth p i (y Mark.both) = 𝟘 := by
        rw [e]; exact omegaHaarCompletion_pair_zero_right p _
    have b := (confined p k d h.2.1).2 false
    have g : gate p false y onlyB = y onlyB := same p false ((w false).trans b.symm)
    cases a
    · have f : gate p false y Mark.both = y Mark.both := same p false (b.trans (w false).symm)
      have j : mouth p true (gate p false y onlyA) = 𝟘 :=
          (miss p false (y onlyA) (y idle) (j := (true,line)) (by decide) o).trans
            ((confined p k d h.1).2 true)
      change changeAt p true (gate p false y onlyA) (gate p false y Mark.both) = gate p false y onlyA
      rw [f,same p true ((w true).trans j.symm)]
    · change changeAt p true (gate p false y onlyB) (gate p false y idle) =
          changeAt p true (y onlyB) (y idle)
      rw [g,changeAt,changeAt]
      have m : mouth p true (gate p false y idle) = mouth p true (y idle) :=
          miss p false _ _ (by decide) o
      rw [m]

theorem incoming (x : H p) (n : TreeN) (a : Bool) :
    mouth p a (advance p k d (orbit p k d x n) idle) =
    mouth p a (Wave.run p k d x (s n)) := by
    let u := basis p (a,line) o
    have h := allTimes p k d x n
    have e (v : H p) : B p (reverseTick p k d u) v = mouth p a (tick p k d v) := by
        have f := iso p k d (reverseTick p k d u) v
        rw [(inverse p k d u).2] at f
        exact f.symm
    have q := reconstruction p k d x (reverseTick p k d u) n
    unfold observe total at q
    dsimp only at q
    rw [h.2.2,omegaHaarCompletion_pair_zero_right,e,e,e,e,
        (confined p k d h.1).2,(confined p k d h.2.1).2,add_zero,add_zero,add_zero] at q
    exact q

def signal (x : H p) (a : Bool) (n : TreeN) :=
    mouth p a (orbit p k d x (s n) (flag a))
theorem readSignal (x : H p) (a : Bool) (n : TreeN) :
    signal p k d x a n = mouth p a (Wave.run p k d x (s n)) := by
    rw [signal,branch,hit,incoming]
theorem increment (x : H p) (a : Bool) (n : TreeN) :
    wt p (orbit p k d x (s n) (flag a)) =
    wt p (orbit p k d x n (flag a)) + signal p k d x a n * signal p k d x a n := by
    have h := allTimes p k d x n
    have e : mouth p a (advance p k d (orbit p k d x n) (flag a)) = 𝟘 := by
        cases a
        · exact (confined p k d h.1).2 false
        · exact (confined p k d h.2.1).2 true
    rw [branch,replaceWeight,e,zero_mul,neg_zero,add_zero,incoming,readSignal]
    unfold advance wt
    rw [iso]
def running (f : TreeN → F) (n : TreeN) : TreeN × F :=
    n.foldr (fun _ z => (s z.1,z.2 + f z.1 * f z.1)) (o,𝟘)
def historySum (f : TreeN → F) (n : TreeN) := (running f n).2
theorem lengthIndex (f : TreeN → F) (n : TreeN) : (running f n).1 = n := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        exact congrArg TreeN.succ ih
theorem sumNext (f : TreeN → F) (n : TreeN) :
    historySum f (s n) = historySum f n + f n * f n := by
    change (running f n).2 + f (running f n).1 * f (running f n).1 = _
    rw [lengthIndex]
    rfl
theorem accumulated (x : H p) (a : Bool) (n : TreeN) :
    wt p (orbit p k d x n (flag a)) = historySum (signal p k d x a) n := by
    induction n with
    | nil =>
        cases a <;> exact omegaHaarCompletion_pair_zero_right p (Z p)
    | cons i n ih =>
        cases i
        change wt p (orbit p k d x (s n) (flag a)) = _
        rw [increment,ih]
        exact (sumNext _ n).symm

theorem travels (a : Bool) (n : TreeN) :
    tick p k d (basis p (a,line) n) = basis p (a,line) (s n) := by
    have e := archive p k d a (basis p (a,line) n) n
    unfold val at e
    apply Joint.uniqueVector p
    · rw [iso,e]
    · rw [omegaHaarCompletion_pair_comm,e,(gram p _).1,(gram p _).1]
theorem numberAfter (a : Bool) (n : TreeN) :
    PaperG.read (PaperG.number (PaperG.mode p (pipe _ _ (output a)) (s n))) =
    S p (𝟙 + ffO6LadderCount n) (tick p k d (basis p (a,line) n)) := by
    have h : ffO6LadderCount (s n) = 𝟙 + ffO6LadderCount n := by
        change ofQ ((𝟙 : QStar)+natCast n) = _
        rw [ofQ_add,ofQ_one]
        rfl
    rw [PaperG.number_mode,travels,h]
    rfl

def Data (x y : H p) :=
    (∀ a, val p (a,light) o x = val p (a,light) o y) ∧
    ∀ a n, val p (a,vac) n x = val p (a,vac) n y
theorem agree {x y : H p} (h : Data p x y) (a : Bool) :
    val p (a,light) o (tick p k d x) = val p (a,light) o (tick p k d y) ∧
    mouth p a (tick p k d x) = mouth p a (tick p k d y) := by
    have e := readSpin p split k x
    rw [h.1,h.1,← readSpin p split k y] at e
    have m : val p (a,light) o (mix p k x) = val p (a,light) o (mix p k y) := by
        cases a
        · exact (Prod.mk.inj e).1
        · exact (Prod.mk.inj e).2
    have q := fresh p k d a x
    rw [m,h.2,← fresh p k d a y] at q
    exact Prod.mk.inj q
theorem feed (x : H p) (a : Bool) (n : TreeN) :
    val p (a,vac) n (tick p k d x) = val p (a,vac) (s n) x := by
    have e (b : Bool) (y : H p) :
            val p (b,vac) n (station p d b y) = val p (b,vac) (s n) y := by
        rw [station,outside p (port b) (by intro z; cases z) (output b),(flow p (output b) y n).1]
    unfold tick mix
    cases a
    · rw [far p d (by decide : false ≠ true),e,older p split]
    · rw [e,far p d (by decide : true ≠ false),older p split]
def actual (x : H p) (n : TreeN) := UnaryPath.iterate (device p k d) n x
theorem sameData (x : H p) (n : TreeN) : Data p (Wave.run p k d x n) (actual p k d x n) := by
    induction n with
    | nil => change Data p x x; exact ⟨fun _ => rfl,fun _ _ => rfl⟩
    | cons i n ih =>
        cases i
        change Data p (tick p k d (Wave.run p k d x n)) (power p (tick p k d (actual p k d x n)))
        constructor
        · intro a
          rw [intact p _ (by intro b e; cases e) (by intro b e; cases e)]
          exact (agree p k d ih a).1
        intro a j
        rw [intact p _ (by intro b e; cases e) (by intro b e; cases e),feed,feed,ih.2]
theorem control (x : H p) (a : Bool) (n : TreeN) :
    signal p k d x a n = mouth p a (tick p k d (actual p k d x n)) := by
    rw [readSignal]
    exact (agree p k d (sameData p k d x n) a).2
def reserve (a : Bool) := val p (a,cell) o
def outputLevel (a : Bool) := val p (a,atom) o
theorem supply (x : H p) (a : Bool) (n : TreeN) :
    let y := actual p k d x n
    let z := actual p k d x (s n)
    (reserve p a z,outputLevel p a z) =
    M (turn (signal p k d x a n)) (reserve p a y,outputLevel p a y) := by
    rw [control]
    exact gain p k d a _
theorem ledger (x : H p) (a : Bool) (n : TreeN) :
    r173RotationNorm (reserve p a (actual p k d x n),outputLevel p a (actual p k d x n)) =
    r173RotationNorm (reserve p a x,outputLevel p a x) := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        have e := supply p k d x a n
        dsimp only at e
        change r173RotationNorm (reserve p a (actual p k d x (s n)),outputLevel p a (actual p k d x (s n))) = _
        rw [e,r173Rotation_norm_mul,show r173RotationNorm _ = 𝟙 from turn_unit (signal p k d x a n),
            one_mul,ih]

abbrev Probe := Layers p → F
abbrev Kernel := Probe p → Probe p → F
def independent (x y : H p) : Kernel p := fun f g => f (seed p x) * g (seed p y)
def pullback (U : Layers p → Layers p) (K : Kernel p) : Kernel p :=
    fun f g => K (fun x => f (U x)) (fun y => g (U y))
theorem reversePair (K : Kernel p) :
    pullback p (backStep p k d) (pullback p (step p k d) K) = K ∧
    pullback p (step p k d) (pullback p (backStep p k d) K) = K := by
    constructor <;> funext f g <;> simp only [pullback,undoStep,redoStep]
def together (x y : H p) (n : TreeN) :=
    UnaryPath.iterate (pullback p (step p k d)) n (independent p x y)
theorem productOrbit (x y : H p) (n : TreeN) (f g : Probe p) :
    together p k d x y n f g = f (orbit p k d x n) * g (orbit p k d y n) := by
    induction n generalizing f g with
    | nil => rfl
    | cons i n ih =>
        cases i
        exact ih (fun z => f (step p k d z)) (fun z => g (step p k d z))
def test (a : Bool) : Probe p := fun z => mouth p a (z (flag a))
theorem distinctSources (x y : H p) (n : TreeN) :
    together p k d x y (s n) (test p false) (test p true) =
        signal p k d x false n * signal p k d y true n :=
    productOrbit p k d x y (s n) _ _
theorem directPorts (u v t r : F) (a : Bool) :
    signal p 𝟘 full (lab p u v t r) a o = if a then r else t := by
    rw [readSignal]
    change val p (a,line) o (tick p 𝟘 full (lab p u v t r)) = _
    rw [(matched p 𝟘 a (ready p _ _ _ _)).2]
    have e := readSpin p split 𝟘 (lab p u v t r)
    obtain ⟨f,g⟩ := Powered.both p u v t r
    rw [turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one,f.2.2.1,g.2.2.1] at e
    cases a
    · exact (Prod.mk.inj e).1
    · exact (Prod.mk.inj e).2
theorem contrast :
    let x := lab p 𝟘 𝟘 𝟙 𝟘
    let y := lab p 𝟘 𝟘 𝟘 𝟙
    let z := lab p 𝟘 𝟘 𝟙 𝟙
    together p 𝟘 full x y (s o) (test p false) (test p true) = 𝟙 ∧
    signal p 𝟘 full z false o = 𝟙 ∧ signal p 𝟘 full z true o = 𝟙 ∧
    orbit p 𝟘 full z (s o) Mark.both = Z p := by
    dsimp only
    rw [distinctSources,directPorts,directPorts,directPorts,directPorts]
    exact ⟨one_mul _,rfl,rfl,(allTimes p _ _ _ _).2.2⟩
theorem twoDebits :
    let x := lab p 𝟙 𝟙 𝟙 𝟘
    let t := partialB Source.two
    let y := device p 𝟙 t x
    let z := device p 𝟙 t y
    Paid p x y true ∧ Paid p y z false ∧
        ∀ n, orbit p 𝟙 t x n Mark.both = Z p := by
    have e := delayed p Source.branching
    exact ⟨e.1,e.2.1,fun n => (allTimes p _ _ _ n).2.2⟩
end CNNA.Traces
