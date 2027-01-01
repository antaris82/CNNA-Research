import DriveCheck
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.Wave
open CNNA.Cascade CNNA.Propagation CNNA.Contact CNNA.Lab CNNA.TransferCheck CNNA.AutoPhase CNNA.DriveCheck
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode o
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "D" => omegaHaarCompletion_difference
local notation "R" => TreeR QStar
local notation "L" => ffLateralLimit
local notation "T" => ffDRPTrain
local notation "F" => ffDRPTrainPair
variable (p : N)

def train (xs : List R) := T p rail o xs
def wave : Nat → R → List R
    | 0, _ => []
    | n+1, a => a :: 𝟘 :: wave n (-a)

def total : Nat → R → R
    | 0, _ => 𝟘
    | n+1, a => a + total n a

theorem delay (xs : List R) :
    L p rail true (train p xs) = train p (𝟘 :: xs) := by
    have e (i : TreeN) : L p rail false (T p rail (s i) xs) = T p rail i xs := by
        induction xs generalizing i with
        | nil =>
            rw [ffDRPTrain,ffDRPTrain]
            exact silent p false _ (quietZero p)
        | cons a xs ih =>
            rw [ffDRPTrain,ffDRPTrain,ff_lateral_limit_add,ff_lateral_limit_scale,
                (ff_lateral_limit_arrows p rail i).2.2.1,ih]
    unfold train
    rw [ffDRPTrain,omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add,← e o]
    exact ff_lateral_limit_inverse p rail false _

theorem energy (n : Nat) (a : R) :
    B p (train p (wave n a)) (train p (wave n a)) = total n (a*a) := by
    unfold train
    rw [ff_drp_train_pair]
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
        rw [wave,ffDRPTrainPair,ffDRPTrainPair,zero_mul,zero_add,ih,neg_mul_neg,total]

theorem overlap (n : Nat) (a : R) :
    F (wave n (-a)) (wave (n+1) a) = -(total n (a*a)) := by
    induction n generalizing a with
    | zero => exact (neg_zero).symm
    | succ n ih =>
        change F (-a :: 𝟘 :: wave n (- -a)) (a :: 𝟘 :: wave (n+1) (-a)) = _
        rw [ffDRPTrainPair,ffDRPTrainPair,zero_mul,zero_add,
            ih,neg_mul_neg,neg_mul,total,neg_add]

def packet (n : Nat) (a : R) := train p (wave (n+1) a)
def K (x : H p) := D p (L p rail true x) (L p rail false x)
def defect (x : H p) := A p (L p rail true x) (L p rail false x)

theorem adj (x y : H p) :
    B p x (L p rail false y) = B p (L p rail true x) y := by
    rw [← ff_lateral_limit_pair p rail true x (L p rail false y)]
    rw [show L p rail true (L p rail false y) = y from ff_lateral_limit_inverse p rail false y]

theorem correlation (n : Nat) (a : R) :
    B p (L p rail true (packet p n a)) (L p rail false (packet p n a)) =
        -(total n (a*a)) := by
    rw [adj,packet,delay,delay]
    unfold train
    rw [ff_drp_train_pair]
    rw [show F (𝟘 :: 𝟘 :: wave (n+1) a) (wave (n+1) a) = F (wave (n+1) a) (wave n (-a)) by
            rw [wave,ffDRPTrainPair,ffDRPTrainPair,zero_mul,zero_mul,zero_add,zero_add]]
    rw [← ff_drp_train_pair p rail o,omegaHaarCompletion_pair_comm,ff_drp_train_pair,overlap]

open LocalStar.PolyId
local notation "u" => PE.var o
local notation "v" => PE.var (s o)
local notation "w" => PE.var (s (s o))

theorem endpoint (n : Nat) (a : R) :
    let x := packet p n a
    B p (defect p x) (defect p x) = a*a + a*a := by
    dsimp only [defect]
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,ff_lateral_limit_pair,ff_lateral_limit_pair,
        omegaHaarCompletion_pair_comm p (L p rail false _) (L p rail true _),
        correlation,packet,energy,total]
    have e : polyCheck (((u+v)+ -v)+(-v+(u+v))) (u+u) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [a*a,total n (a*a)]) e

theorem sharp (x : H p) :
    B p (K p x) (K p x) + B p (defect p x) (defect p x) =
        (B p x x + B p x x) + (B p x x + B p x x) := by
    unfold K defect
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        ff_lateral_limit_pair,ff_lateral_limit_pair]
    have e : polyCheck (((u + -v) + -(w + -u)) + ((u+v)+(w+u))) ((u+u)+(u+u)) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [B p x x,B p (L p rail true x) (L p rail false x),
        B p (L p rail false x) (L p rail true x)]) e

theorem finiteLaw (n : Nat) (a : R) :
    let x := packet p n a
    let e := total (n+1) (a*a)
    B p (K p x) (K p x) + (a*a+a*a) = (e+e)+(e+e) := by
    have h := sharp p (packet p n a)
    rw [endpoint,packet,energy] at h
    exact h

def sees (x : H p) (xs : List R) : Prop :=
    ∀ ys : List R, B p (train p ys) x = F ys xs
def probe (x : H p) := B p (train p [𝟙]) x
def tick (x : H p) := L p rail false x
def advance (x : H p) := tick p (tick p x)

theorem initial (xs : List R) : sees p (train p xs) xs :=
    fun ys => ff_drp_train_pair p rail o ys xs

theorem headRead {x : H p} {a : R} {xs : List R} (h : sees p x (a :: xs)) :
    probe p x = a := by
    rw [probe,h,ffDRPTrainPair,one_mul]
    change a + 𝟘 = a
    exact add_zero _

theorem step {x : H p} {a : R} {xs : List R} (h : sees p x (a :: xs)) :
    sees p (tick p x) xs := by
    intro ys
    rw [tick,adj,delay,h,ffDRPTrainPair,zero_mul,zero_add]

theorem quietAfter {x : H p} (h : sees p x []) :
    probe p x = 𝟘 ∧ sees p (tick p x) [] := by
    constructor
    · rw [probe,h]
      rfl
    · intro ys
      rw [tick,adj,delay,h]
      cases ys <;> rfl

theorem window {x : H p} {a : R} {n : Nat} (h : sees p x (wave (n+1) a)) :
    probe p x = a ∧ probe p (tick p x) = 𝟘 ∧ sees p (advance p x) (wave n (-a)) := by
    rw [wave] at h
    exact ⟨headRead p h,headRead p (step p h),step p (step p h)⟩

def route (d : TreeN) (x : H p) (b : R) := roundTrip p d (state p (probe p x) b)
def load (d : TreeN) (x : H p) (b : R) := B p (V p) (route p d x b)*gain
def reading (d : TreeN) (x : H p) (b : R) := B p (Contact.U p) (route p d x b)

def traceOK (d : TreeN) : Nat → H p → R → Prop
    | 0, x, _ => sees p x []
    | n+1, x, b =>
        denominator * reading p d x b = -(numerator * probe p x) ∧
        probe p (tick p x) = 𝟘 ∧
        traceOK d n (advance p x) (load p d x b)

theorem sustained (d : TreeN) (n : Nat) (x : H p) (a b : R)
    (h : sees p x (wave n a))
    (hb : B p (V p) (roundTrip p d (state p a b))*gain = -b) :
    traceOK p d n x b := by
    induction n generalizing x a b with
    | zero => exact h
    | succ n ih =>
        obtain ⟨hs,z,t⟩ := window p h
        rw [traceOK,reading,load,route,hs,hb]
        refine ⟨alternatingRatio p d a b hb,z,ih _ (-a) (-b) t ?_⟩
        rw [neg_neg]
        exact (nextCycle p d a b hb).1

theorem packetResponse (d : TreeN) (n : Nat) (a : R) :
    ∃ b, traceOK p d (n+1) (packet p n a) b := by
    obtain ⟨b,h⟩ := alternatingExists p d a
    exact ⟨b,sustained p d _ _ a b (initial p _) h⟩

theorem shiftedK (x : H p) :
    B p (K p (tick p x)) (K p (tick p x)) = B p (K p x) (K p x) := by
    have e : L p rail true (tick p x) = tick p (L p rail true x) := by
        exact (ff_lateral_limit_inverse p rail false x).trans
            (ff_lateral_limit_inverse p rail true x).symm
    unfold K
    rw [e,omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right]
    unfold tick
    rw [ff_lateral_limit_pair,ff_lateral_limit_pair,ff_lateral_limit_pair,ff_lateral_limit_pair,
        omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_difference_right]
    simp only [ff_lateral_limit_pair]

def dark (d : TreeN) : Nat → H p → Prop
    | 0, x => sees p x []
    | n+1, x => probe p x = 𝟘 ∧ reading p d x 𝟘 = 𝟘 ∧ load p d x 𝟘 = 𝟘 ∧
        dark d n (advance p x)

theorem zeroResponse (d : TreeN) (x : H p) (h : probe p x = 𝟘) :
    reading p d x 𝟘 = 𝟘 ∧ load p d x 𝟘 = 𝟘 := by
    rw [reading,load,route,h,(binding p d 𝟘 𝟘).1,circuitExact p _ _ _ _ (one_mul _),
        (Cascade.observed p _ _ _).1,(Cascade.observed p _ _ _).2]
    simp only [outU,outV,mul_zero,zero_mul,neg_zero,add_zero,and_self]

theorem missed (d : TreeN) (n : Nat) (x : H p) (a : R) (h : sees p x (wave n a)) :
    dark p d n (tick p x) := by
    induction n generalizing x a with
    | zero => exact (quietAfter p h).2
    | succ n ih =>
        obtain ⟨_,z,t⟩ := window p h
        obtain ⟨y,b⟩ := zeroResponse p d _ z
        rw [dark]
        exact ⟨z,y,b,ih _ (-a) t⟩

theorem aliasing (d : TreeN) (n : Nat) (a : R) :
    let x := packet p n a
    B p (tick p x) (tick p x) = B p x x ∧
    B p (K p (tick p x)) (K p (tick p x)) = B p (K p x) (K p x) ∧
    probe p x = a ∧ dark p d (n+1) (tick p x) := by
    exact ⟨ff_lateral_limit_pair p rail false _ _,shiftedK p _,
        (window p (n := n) (a := a) (initial p _)).1,missed p d _ _ a (initial p _)⟩

def delta (a y : R) := (𝟙+coeff*coeff)*y + -((coeff+coeff)*a)
theorem nextDelta (a b : R) :
    delta (-a) (outU (-a) (outV a b*coeff)) = (coeff*coeff)*delta a (outU a b) := by
    have f := (transferMatrix a b).2
    rw [← constants.1,← constants.2] at f
    rw [show outU (-a) (outV a b*coeff) =
        coeff*(-a)+(coeff*outU a b + -a)*coeff by
        rw [← f,mul_assoc]; rfl]
    have e : polyCheck ((PE.one+u*u)*(u*(-v)+(u*w + -v)*u) + -((u+u)*(-v)))
        ((u*u)*((PE.one+u*u)*w + -((u+u)*v))) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [coeff,a,outU a b]) e

theorem portsRead (d : TreeN) (x : H p) (b : R) :
    reading p d x b = outU (probe p x) b ∧ load p d x b = outV (probe p x) b*coeff := by
    rw [reading,load,route,(binding p d _ _).1,circuitExact p _ _ _ _ (one_mul _),
        (Cascade.observed p _ _ _).1,(Cascade.observed p _ _ _).2,mul_one,mul_one]
    exact ⟨rfl,rfl⟩

def track (d : TreeN) : Nat → H p → R → R → Prop
    | 0, x, _, _ => sees p x []
    | n+1, x, b, e =>
        delta (probe p x) (reading p d x b) = e ∧
        track d n (advance p x) (load p d x b) ((coeff*coeff)*e)

theorem follows (d : TreeN) (n : Nat) (x : H p) (a b : R) (h : sees p x (wave n a)) :
    track p d n x b (delta a (outU a b)) := by
    induction n generalizing x a b with
    | zero => exact h
    | succ n ih =>
        obtain ⟨hs,_,t⟩ := window p h
        rw [track,(portsRead p d x b).1,(portsRead p d x b).2,hs,← nextDelta]
        exact ⟨rfl,ih _ _ _ t⟩

theorem coldComparison (d : TreeN) (n : Nat) (a : R) :
    let x := packet p n a
    reading p d x 𝟘 = coeff*a ∧
    track p d (n+1) x 𝟘 (delta a (coeff*a)) ∧
    dark p d (n+1) (tick p x) := by
    have h := follows p d (n+1) (packet p n a) a 𝟘 (initial p _)
    rw [outU,mul_zero,add_zero] at h
    refine ⟨?_,h,(aliasing p d n a).2.2.2⟩
    rw [(portsRead p d _ _).1,(aliasing p d n a).2.2.1,outU,mul_zero,add_zero]

theorem delayedComparison (d : TreeN) (n : Nat) (a : R) :
    let x := packet p n a
    let y := L p rail true x
    B p y y = B p x x ∧ B p (K p y) (K p y) = B p (K p x) (K p x) ∧
    dark p d (n+2) y ∧ tick p y = x := by
    have inv : tick p (L p rail true (packet p n a)) = packet p n a :=
        ff_lateral_limit_inverse p rail true _
    have eq := shiftedK p (L p rail true (packet p n a))
    rw [inv] at eq
    refine ⟨ff_lateral_limit_pair p rail true _ _,eq.symm,?_,inv⟩
    have z : probe p (L p rail true (packet p n a)) = 𝟘 := by
        rw [packet,delay]
        exact headRead p (initial p _)
    obtain ⟨y0,b0⟩ := zeroResponse p d _ z
    rw [dark,advance,inv]
    refine ⟨z,y0,b0,?_⟩
    exact (aliasing p d n a).2.2.2

end CNNA.Wave
