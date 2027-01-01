import Wave
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless Energy
namespace CNNA.ClockCheck
open CNNA.Cascade CNNA.Propagation CNNA.Contact CNNA.Lab CNNA.TransferCheck CNNA.AutoPhase CNNA.DriveCheck CNNA.Wave
set_option maxHeartbeats 400000
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "N" => OmegaNode TreeN.zero
local notation "R" => TreeR QStar
local notation "L" => ffLateralLimit
variable (p : N)

/-- Input channel together with a return line that holds two amplitudes. -/
structure Loop where
  input : H p
  first : R
  second : R

/-- The contact acts in every time step. A returned amplitude arrives two steps later. -/
def next (d : TreeN) (q : Loop p) : Loop p :=
  ⟨tick p q.input,q.second,load p d q.input q.first⟩
def output (d : TreeN) (q : Loop p) : R := reading p d q.input q.first
def after (d : TreeN) : Nat → Loop p → Loop p
  | 0, q => q
  | n+1, q => after d n (next p d q)
def cold (x : H p) : Loop p := ⟨x,𝟘,𝟘⟩

theorem ext {u v : Loop p} (a : u.input = v.input) (b : u.first = v.first)
    (c : u.second = v.second) : u = v := by
  cases u
  cases v
  cases a
  cases b
  cases c
  rfl

/-- Two elementary steps reproduce one sampled cycle when the intermediate input is zero. -/
theorem twoSteps (d : TreeN) (x : H p) (b : R) (h : probe p (tick p x) = 𝟘) :
    output p d ⟨x,b,𝟘⟩ = reading p d x b ∧
    output p d ⟨tick p x,𝟘,load p d x b⟩ = 𝟘 ∧
    next p d ⟨x,b,𝟘⟩ = ⟨tick p x,𝟘,load p d x b⟩ ∧
    next p d ⟨tick p x,𝟘,load p d x b⟩ = ⟨advance p x,load p d x b,𝟘⟩ := by
  obtain ⟨y,z⟩ := zeroResponse p d _ h
  refine ⟨rfl,y,rfl,?_⟩
  generalize load p d x b = r
  unfold next
  dsimp only
  rw [z]
  rfl

theorem step (d : TreeN) (n : Nat) (q : Loop p) :
    after p d (n+1) q = after p d n (next p d q) := rfl
theorem outCold (d : TreeN) (x : H p) : output p d (cold p x) = reading p d x 𝟘 := rfl
theorem nextCold (d : TreeN) {x y : H p} (t : tick p x = y) (l : load p d x 𝟘 = 𝟘) :
    next p d (cold p x) = cold p y := by
  unfold next cold
  dsimp only
  rw [t,l]

theorem undo (x : H p) : tick p (L p rail true x) = x := ff_lateral_limit_inverse p rail true x

/-- A cold loop that receives a delayed input is dark for one step and then repeats the original history. -/
theorem delayOnly (d : TreeN) (x : H p) (h : probe p (L p rail true x) = 𝟘) (n : Nat) :
    output p d (cold p (L p rail true x)) = 𝟘 ∧
    after p d (n+1) (cold p (L p rail true x)) = after p d n (cold p x) := by
  obtain ⟨y,z⟩ := zeroResponse p d _ h
  rw [outCold,step,nextCold p d (undo p x) z]
  exact ⟨y,rfl⟩

/-- For the finite packets of the study no reading is lost by the delay. -/
theorem packetDelay (d : TreeN) (m : Nat) (a : R) (n : Nat) :
    output p d (after p d (n+1) (cold p (L p rail true (Wave.packet p m a)))) =
    output p d (after p d n (cold p (Wave.packet p m a))) := by
  have z : probe p (L p rail true (Wave.packet p m a)) = 𝟘 := by
    rw [Wave.packet,delay]
    exact headRead p (initial p _)
  rw [(delayOnly p d _ z n).2]

/-- In particular the delayed packet gives the reading c*a one step later. -/
theorem firstSignal (d : TreeN) (m : Nat) (a : R) :
    output p d (after p d 1 (cold p (L p rail true (Wave.packet p m a)))) = coeff*a := by
  rw [packetDelay p d m a 0]
  exact (coldComparison p d m a).1

/-- Sampling every second step commutes with two shifts, not with one: the sampled readings
of the delayed input are the intermediate readings of the original input. -/
theorem sampled (x : H p) : probe p (tick p (L p rail true x)) = probe p x := by
  rw [undo]
end CNNA.ClockCheck
