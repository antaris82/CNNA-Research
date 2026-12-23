import Unit15SLook
open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperEFront (travel)
open CNNA.PaperEWindow CNNA.PaperEPrototype CNNA.PaperESource CNNA.PaperETrigger
open CNNA.PaperETemporal LocalStar.Rootless.PortBridge CNNA.PaperELimit
open CNNA.SixArm (inlet tape bank Site)
open CNNA.PaperESync (prior prior_succ)
open CNNA.PaperELagCoding (cut)
open CNNA.PaperELink CNNA.PaperEPilot CNNA.PaperELive
open CNNA.PaperEAction (fourTicks)
namespace CNNA.PaperEUnit.Source
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffDRPPhaseReady
local notation "R" => ffDRPPhaseRecord
local notation "L" => TreeN.PathLE
local notation "lt" => TreeN.PathLT
local notation "C" => r173RotationCoord
local notation "D" => r173RotationNorm
local notation "A" => omegaHaarCompletion_add
local notation "W" => omegaHaarCompletion_scale
local notation "X" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "Y" => ffRecordForeign apparatus u
local notation "U" => r173RotationOne
local notation "num" => (TreeR.natR : TreeN → F)
local notation "diff" => omegaHaarCompletion_difference
local notation "two" => s u
local notation "three" => s (s u)
local notation "four" => fourTicks
local notation "ZC" => ((𝟘,𝟘) : C)
set_option maxHeartbeats 670000
set_option maxRecDepth 8192

variable {p : N} {ρ α τ : Type}

def sq (j : α → α → F) (x y : α) := (j x x + -j x y) + -(j y x + -j y y)
def dot (v w : C) := v.1*w.1 + v.2*w.2
def combined (v w : H p × C) := B p v.1 w.1 + dot v.2 w.2

structure Extension (p : N) (ρ α τ : Type) (signal : τ → τ → F) where
  enter : H p → H p → H p → ρ → α
  pair : α → α → F
  reservoir : ρ → ρ → F
  evolve : α → α
  read : α → τ
  spare : α → α → F
  input : ∀ a b x y v w i j,
    pair (enter a x v i) (enter b y w j) =
       (B p a b + (B p x y + B p v w)) + reservoir i j
  preserve : ∀ x y, pair (evolve x) (evolve y) = pair x y
  split : ∀ x y, pair x y = signal (read x) (read y) + spare x y
  positive : ∀ x y, 𝟘 ≤ sq spare x y

theorem sq_zero (j : α → α → F) (x : α) : sq j x x = 𝟘 := add_neg_cancel _

theorem split_sq (a b : α → α → F) (x y : α) :
    sq (fun v w => a v w + b v w) x y = sq a x y + sq b x y := by
  dsimp only [sq]
  rw [neg_add,neg_add (a y y),add_add_add_comm (a x x),add_add_add_comm (a y x),
      neg_add,add_add_add_comm]

theorem sq_B (x y : H p) : sq (B p) x y = E p (diff p x y) := by
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right]
  rfl

theorem sq_dot (a : C) : sq dot ZC a = D a := by
  simp only [sq,dot,zero_mul,mul_zero,zero_add,neg_zero,neg_neg]
  rfl

theorem unadd {x y z : F} (h : x+y ≤ x+z) : y ≤ z := by
  have hh := TreeR.add_le_add_left (-x) h
  rwa [← add_assoc,← add_assoc (-x) x z,neg_add_cancel,zero_add,zero_add] at hh

variable {signal : τ → τ → F} (r : Extension p ρ α τ signal)
def result (x v a : H p) (j : ρ) := r.read (r.evolve (r.enter a x v j))

theorem input_sq (x v a b : H p) (i j : ρ) :
    sq r.pair (r.enter a x v i) (r.enter b x v j) =
       E p (diff p a b) + sq r.reservoir i j := by
  rw [← sq_B]
  let w := B p x x + B p v v
  have hh := split_sq (fun z t : H p × ρ => B p z.1 t.1 + w)
    (fun z t => r.reservoir z.2 t.2) (a,i) (b,j)
  have he := split_sq (B p) (fun _ _ => w) a b
  have hz : sq (fun _ _ : H p => w) a b = 𝟘 := add_neg_cancel _
  rw [hz,add_zero] at he
  rw [← he]
  simp only [sq,r.input]
  exact hh

theorem exact_distance (x v a b : H p) (i j : ρ) :
    sq signal (result r x v a i) (result r x v b j) +
      sq r.spare (r.evolve (r.enter a x v i)) (r.evolve (r.enter b x v j)) =
      E p (diff p a b) + sq r.reservoir i j := by
  rw [← input_sq r]
  let y := r.enter a x v i
  let z := r.enter b x v j
  have he : sq r.pair y z = sq r.pair (r.evolve y) (r.evolve z) := by
    simp only [sq,r.preserve]
  rw [he]
  have hw : r.pair = fun l k => signal (r.read l) (r.read k) + r.spare l k :=
    funext fun l => funext (r.split l)
  rw [hw,split_sq]
  rfl

theorem contraction (x v : H p) (i j : ρ) :
    sq signal (result r x v (pilot p u) i) (result r x v (pilot p four) j) ≤
      seven8 + sq r.reservoir i j := by
  rw [← chord p,← exact_distance r x v]
  have hh := TreeR.add_le_add_left
    (sq signal (result r x v (pilot p u) i) (result r x v (pilot p four) j))
    (r.positive (r.evolve (r.enter (pilot p u) x v i)) (r.evolve (r.enter (pilot p four) x v j)))
  rwa [add_zero] at hh

end CNNA.PaperEUnit.Source
