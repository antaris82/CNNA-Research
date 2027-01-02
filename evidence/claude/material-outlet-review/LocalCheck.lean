import Outlet
open CNNA.Powered CNNA.Powered.Arm
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.ContactTreeN (turn turn_zero turn_one turn_unit)
namespace CNNA.Outlet.LocalCheck
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
open CNNA.Wave CNNA.Traces CNNA.Occupation CNNA.Wave.RegisterCheck CNNA.Wave.RegisterCheck.Mark
variable (p : N) (k : F) (d : Bool → F)

/-! Two stations with arbitrary local electronics. A rule may use the whole history of its own mouth. -/
abbrev Rule := (TreeN → F) → Prop
theorem runAdd (x y : H p) (n : TreeN) : Wave.run p k d (A p x y) n = A p (Wave.run p k d x n) (Wave.run p k d y n) := by
    induction n with
    | nil => rfl
    | cons i n ih =>
        cases i
        exact (congrArg (Wave.tick p k d) ih).trans (CountCheck.tickAdd p k d _ _)
theorem readAdd (x y : H p) (a : Bool) (n : TreeN) :
    Traces.signal p k d (A p x y) a n = Traces.signal p k d x a n + Traces.signal p k d y a n := by
    rw [readSignal,readSignal,readSignal,runAdd]
    exact omegaHaarCompletion_pair_add_right p _ _ _
/-- Inputs that each reach one station only: their sum makes both stations respond, whatever the rules. -/
theorem anyRules (P Q : Rule) {x y : H p} (hx : ∀ n, Traces.signal p k d x true n = 𝟘)
      (hy : ∀ n, Traces.signal p k d y false n = 𝟘)
      (e : P (Traces.signal p k d x false)) (f : Q (Traces.signal p k d y true)) :
    P (Traces.signal p k d (A p x y) false) ∧ Q (Traces.signal p k d (A p x y) true) := by
    have g : Traces.signal p k d (A p x y) false = Traces.signal p k d x false :=
        funext fun n => by rw [readAdd,hy,add_zero]
    have h : Traces.signal p k d (A p x y) true = Traces.signal p k d y true :=
        funext fun n => by rw [readAdd,hx,zero_add]
    rw [g,h]
    exact ⟨e,f⟩
def pulse (t : F) : TreeN → F
    | [] => t
    | _ => 𝟘
theorem single {x : H p} (h : Clean p x) (a : Bool) :
    Traces.signal p k full x a = pulse (val p (a,light) o (mix p k x)) := by
    funext n
    rw [readSignal]
    cases n with
    | nil => exact (matched p k a h).2
    | cons i n => cases i; exact noSecond p k h n a
theorem scaledReady (t : F) (a : Bool) : Clean p (S p t (source p a)) := by
    intro b n
    unfold val
    rw [omegaHaarCompletion_pair_scale_right]
    exact (congrArg (t * ·) (sourceReady p a b n)).trans (mul_zero t)
/-- Without the splitter an amplitude t on port a gives the history t,0,0,… at station a. -/
theorem direct (t : F) (a : Bool) : Traces.signal p 𝟘 full (S p t (source p a)) a = pulse t := by
    rw [single p 𝟘 (scaledReady p t a)]
    have q := readSpin p split 𝟘 (S p t (source p a))
    rw [turn_zero,r173Rotation_mul_comm,r173Rotation_mul_one] at q
    have e : val p (a,light) o (S p t (source p a)) = t := by
        unfold val
        rw [omegaHaarCompletion_pair_scale_right]
        exact (congrArg (t * ·) ((gram p (a,light)).1 o)).trans (mul_one t)
    have m : val p (a,light) o (mix p 𝟘 (S p t (source p a))) = val p (a,light) o (S p t (source p a)) := by
        cases a
        · exact (Prod.mk.inj q).1
        · exact (Prod.mk.inj q).2
    rw [m,e]
/-- One unit input behind the splitter gives the two histories C,0,0,… and S,0,0,…. -/
theorem both (a : Bool) : Traces.signal p k full (source p false) a =
    pulse (if a then (turn k).2 else (turn k).1) := by
    rw [single p k (sourceReady p false)]
    have q := splitPorts p k false
    dsimp only [Bool.false_eq_true,ite_false] at q
    cases a
    · rw [← (matched p k false (sourceReady p false)).2]; exact congrArg pulse (Prod.mk.inj q).1
    · rw [← (matched p k true (sourceReady p false)).2]; exact congrArg pulse (Prod.mk.inj q).2
/-- If each station alone responds to its own share, one input behind the splitter makes both respond.
This covers thresholds, pulse formation, quenching and recovery times, as long as they are local. -/
theorem localElectronics (P Q : Rule)
      (e : P (Traces.signal p 𝟘 full (S p (turn k).1 (source p false)) false))
      (f : Q (Traces.signal p 𝟘 full (S p (turn k).2 (source p true)) true)) :
    P (Traces.signal p k full (source p false) false) ∧ Q (Traces.signal p k full (source p false) true) := by
    rw [direct] at e f
    rw [both,both]
    exact ⟨e,f⟩

/-- A station with an internal state that reacts back on every later amplitude it receives. -/
def device {σ : Type} (f : σ → F → σ) (i : σ) (u : TreeN → F) : TreeN → σ
    | [] => i
    | _ :: n => f (device f i u n) (u n)
/-- Saturation, quenching and recovery are included: two such stations, in any initial states i and j,
both reach their event when each reaches it on its own share. -/
theorem adaptive {σ τ : Type} (f : σ → F → σ) (g : τ → F → τ) (i : σ) (j : τ)
      (P : σ → Prop) (Q : τ → Prop) (m n : TreeN)
      (e : P (device f i (Traces.signal p 𝟘 full (S p (turn k).1 (source p false)) false) m))
      (h : Q (device g j (Traces.signal p 𝟘 full (S p (turn k).2 (source p true)) true) n)) :
    P (device f i (Traces.signal p k full (source p false) false) m) ∧
    Q (device g j (Traces.signal p k full (source p false) true) n) :=
    localElectronics p k (fun u => P (device f i u m)) (fun u => Q (device g j u n)) e h

/-! Correlated stations. Two can share the response without communication, three cannot. -/
theorem complementary (u : F) : 𝟙 + -u ≤ sq (turn k).2 ↔ ¬ u < sq (turn k).1 := by
    have e : sq (turn k).1 + sq (turn k).2 = 𝟙 := turn_unit k
    constructor
    · intro h l
      have a := TreeR.add_lt_add_right (sq (turn k).2) l
      rw [e] at a
      have b := TreeR.add_le_add_left u h
      rw [← add_assoc,add_comm u 𝟙,add_assoc,add_neg_cancel,add_zero] at b
      exact TreeR.lt_irrefl _ (TreeR.lt_of_le_of_lt b a)
    · intro h
      have a := TreeR.add_le_add_right (sq (turn k).2 + -u) (TreeR.le_of_not_lt h)
      rw [← add_assoc,e,add_comm (sq (turn k).2) (-u),← add_assoc,add_neg_cancel,zero_add] at a
      exact a
def One (a b c : Prop) := (a ∨ b ∨ c) ∧ ¬(a ∧ b) ∧ ¬(a ∧ c) ∧ ¬(b ∧ c)
/-- P, Q, R may be any rules of one shared preparation, each reading only its own amplitude. -/
theorem threeStations (P Q R : F → Prop) (h : F) (a : ¬P 𝟘) (b : ¬Q 𝟘) (c : ¬R 𝟘) :
    ¬(One (P h) (Q h) (R 𝟘) ∧ One (P h) (Q 𝟘) (R h) ∧ One (P 𝟘) (Q h) (R h)) := by
    rintro ⟨⟨x,u,_,_⟩,⟨y,_,v,_⟩,⟨z,_,_,w⟩⟩
    rcases x with x | x | x
    · rcases z with z | z | z
      · exact a z
      · exact u ⟨x,z⟩
      · exact v ⟨x,z⟩
    · rcases y with y | y | y
      · exact u ⟨y,x⟩
      · exact b y
      · exact w ⟨x,y⟩
    · exact c x

/-! The register already groups all entries of one station into one record. -/
theorem grouped (x : H p) (n : TreeN) :
    orbit p k d x n Mark.both = Z p ∧
    ∀ a, wt p (orbit p k d x n (flag a)) = historySum (Traces.signal p k d x a) n :=
    ⟨(allTimes p k d x n).2.2,fun a => accumulated p k d x a n⟩
theorem pulseSum (t : F) (n : TreeN) : historySum (pulse t) (s n) = t*t := by
    induction n with
    | nil => exact (sumNext (pulse t) o).trans (zero_add _)
    | cons i n ih =>
        cases i
        change historySum (pulse t) (s (s n)) = t*t
        rw [sumNext,ih]
        change t*t + 𝟘*𝟘 = t*t
        rw [mul_zero,add_zero]
theorem sameInput (n : TreeN) :
    orbit p k full (source p false) (s n) Mark.both = Z p ∧
    wt p (orbit p k full (source p false) (s n) onlyA) = sq (turn k).1 ∧
    wt p (orbit p k full (source p false) (s n) onlyB) = sq (turn k).2 := by
    have g := grouped p k full (source p false) (s n)
    refine ⟨g.1,(g.2 false).trans ?_,(g.2 true).trans ?_⟩
    · rw [both]; exact pulseSum _ n
    · rw [both]; exact pulseSum _ n
end CNNA.Outlet.LocalCheck
