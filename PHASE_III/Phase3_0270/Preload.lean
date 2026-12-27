import Phase3_0270.Trajectory
import Phase3_0270.ProbeWindow

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant CNNA.PaperETemporal
open CNNA.PaperELimit LocalStar.Rootless.PortBridge LocalStar.Rootless.RegisterExistingComplex
namespace CNNA.PaperEPrototype

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "u" => TreeN.one
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "C" => r173RotationCoord
local notation "M" => r173RotationMul
local notation "D" => r173RotationNorm
local notation "H" => c109Half
local notation "O" => ffFoilAdjacentCoord o
local notation "A" => ffBufferRead apparatus.node apparatus.arity apparatus.out
local notation "B" => ffRecordForeign apparatus u
local notation "E" => omegaHaarCompletion_energy
local notation "P" => omegaHaarCompletion_pair
local notation "I" => omegaHaarCompletion_responseIterate
local notation "L" => TreeN.PathLE
local notation "num" => (TreeR.natR : TreeN → F)

open CNNA.PaperEProbe CNNA.PaperFOutletLimit

def four (x : F) := (x+x)+(x+x)
def launch (p : N) (n : TreeN → TreeN) (j : TreeN) : C :=
  (four (polar p (cal p n j) (finiteTail p n false j)),
   four (polar p (cal p n j) (finiteTail p n true j)))

def tends (x : TreeN → C) (a : C) : Prop :=
  ConvergesTo (fun j => (x j).1) a.1 ∧ ConvergesTo (fun j => (x j).2) a.2

theorem retained (p : N) (n : TreeN → TreeN) (j : TreeN) :
    launch p n j = (four (Cut.drift p n j),four (Cut.cross p n j)) := by
  rw [launch,(Cut.exact_input p n j).1,(Cut.exact_input p n j).2]

theorem four_converges {x : TreeN → F} {a : F} (h : ConvergesTo x a) :
    ConvergesTo (fun j => four (x j)) (four a) :=
  TreeR.converges_add (TreeR.converges_add h h) (TreeR.converges_add h h)

theorem launch_limit (p : N) (n : TreeN → TreeN) (hn : LongWindow n) :
    tends (launch p n) ideal := by
  obtain ⟨hl,hr⟩ := Window.long p n hn
  have ha := four_converges hl
  have hb := four_converges hr
  have hh : four (H*H) = 𝟙 := by
    have hu : H*H+H*H = H := by rw [← left_distrib,c109_half_double,mul_one]
    rw [four,hu,c109_half_double]
  have hg : four (-(H*H)) = -𝟙 := by rw [← hh,four,four,neg_add,neg_add]
  rw [hh] at ha
  rw [hg] at hb
  exact ⟨ha,hb⟩

theorem cap_limit {x : TreeN → C} {a : C} (h : tends x a) :
    ConvergesTo (fun j => capacity (x j)) (capacity a) :=
  TreeR.converges_mul (omegaRealConverges_constant H)
    (TreeR.converges_add (TreeR.converges_mul h.1 h.1) (TreeR.converges_mul h.2 h.2))

theorem turn_limit {x : TreeN → C} {a : C} (h : tends x a) (k : TreeN) :
    tends (fun j => turn (x j) k) (turn a k) := by
  have hc := omegaRealConverges_constant (z k).1
  have hd := omegaRealConverges_constant (z k).2
  exact ⟨TreeR.converges_add (TreeR.converges_mul hc h.1)
    (TreeR.converges_neg (TreeR.converges_mul hd h.2)),
    TreeR.converges_add (TreeR.converges_mul hd h.1) (TreeR.converges_mul hc h.2)⟩

theorem deposit_limit {x : TreeN → C} {a : C} (h : tends x a) (i : Bool) (k : TreeN) :
    ConvergesTo (fun j => deposit i (turn (x j) k)) (deposit i (turn a k)) := by
  have hs : ConvergesTo (fun j => sample i (turn (x j) k)) (sample i (turn a k)) := by
    cases i
    · exact (turn_limit h k).1
    · exact (turn_limit h k).2
  exact TreeR.converges_mul (omegaRealConverges_constant H) (TreeR.converges_mul hs hs)

theorem acc_limit {x : TreeN → C} {a : C} (h : tends x a) (i : Bool) (k : TreeN) :
    ConvergesTo (fun j => acc i (x j) k) (acc i a k) := by
  induction k with
  | nil => exact omegaRealConverges_constant 𝟘
  | cons _ n ih => exact TreeR.converges_add ih (deposit_limit h i n)

end CNNA.PaperEPrototype
