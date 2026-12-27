import Phase3_0269.OmegaTransfer
import Phase3_0269.SixArmInput
import Phase3_0269.SixArmReadout
import Phase3_0269.ExteriorChoice
import Phase3_0269.FixedLimit

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep CNNA.ExteriorChoice
namespace CNNA.SixArm
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "V" => OmegaHaarNamedEnergyCompletion
variable (p : N) (c : Site) (b : TreeN)

def prepared_exterior (d : Bool) : V p :=
    let a := (start b d).inlet
    three p c (ExteriorChoice.initial b) (a o) (a (s o)) (a (s (s o)))

theorem reads_exterior (d : Bool) : read p c (prepared_exterior p c b d) = start b d := by
    unfold prepared_exterior
    dsimp only
    rw [read_three,← ExteriorChoice.same_source b d]
    have he := finite_input b d
    unfold blank at he
    rw [← he]
    rfl

theorem same_local (d : Bool) :
        bank p c (prepared_exterior p c b d) = ExteriorChoice.initial b ∧
        tape p c (prepared_exterior p c b d) = blank := by
    change (read p c (prepared_exterior p c b d)).x = _ ∧ (read p c (prepared_exterior p c b d)).stored = _
    rw [reads_exterior]
    exact ⟨ExteriorChoice.same_source b d,ExteriorChoice.same_tape b d⟩

theorem three_steps (d : Bool) :
        read p c (path p c b (rotor b) (prepared_exterior p c b d) (s (s (s o)))) =
        finish (first b d) (middle b d) (last d) := by
    rw [read_path p c b _ (rotor_unit b),reads_exterior,terminal]

def output (d : Bool) := path p c b (rotor b) (prepared_exterior p c b d) (s (s (s o)))

theorem opposite :
        tally minus (s (s (s o))) (tape p c (output p c b false)) = 𝟘 ∧
        tally plus (s (s (s o))) (tape p c (output p c b true)) = 𝟘 ∧
        plus (tape p c (output p c b false) o) = 𝟙+𝟙 ∧
        minus (tape p c (output p c b true) o) = 𝟙+𝟙 := by
    have hh (d : Bool) : tape p c (output p c b d) =
            push (last d) (push (middle b d) (push (first b d) blank)) :=
        congrArg JointStep.State.stored (three_steps p c b d)
    rw [hh,hh]
    obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := exclusive b
    change minus (last false)+(minus (middle b false)+(minus (first b false)+𝟘)) = 𝟘 ∧
        plus (last true)+(plus (middle b true)+(plus (first b true)+𝟘)) = 𝟘 ∧
        plus (last false) = 𝟙+𝟙 ∧ minus (last true) = 𝟙+𝟙
    rw [h₁,h₂,h₃,h₄,h₅,h₆,zero_add,zero_add,zero_add]
    exact ⟨rfl,rfl,h₇,h₈⟩

def observed (f : C → F) (v : TreeN → C) (window : TreeN → TreeN) (k : TreeN) : F :=
    score p c k (rotor k) f (prepare p c (v k)) (window k)

theorem any_window (v : TreeN → C) (hv : ∀ k, r173RotationUnit (v k)) (window : TreeN → TreeN) :
        ConvergesTo (fun k => observed p c plus v window k + -observed p c minus v window k) 𝟘 := by
    have hl := fun k => (snapshot p c k (rotor k) (rotor_unit k) (v k) (hv k) (window k)).1
    have hr := fun k => (snapshot p c k (rotor k) (rotor_unit k) (v k) (hv k) (window k)).2
    have he : (fun k => observed p c plus v window k + -observed p c minus v window k) =
        (fun k => leftSum k (v k) (rotor k) (window k)+ -rightSum k (v k) (rotor k) (window k)) := by
        funext k
        unfold observed
        rw [hl,hr]
    rw [he]
    exact FixedLimit.fixed_register_gap_zero window v hv

theorem long_halves (v : TreeN → C) (hv : ∀ k, r173RotationUnit (v k)) (window : TreeN → TreeN)
        (hn : LongWindow window) :
        ConvergesTo (observed p c plus v window) c109Half ∧
        ConvergesTo (observed p c minus v window) c109Half := by
    have hl : observed p c plus v window = (fun k => leftSum k (v k) (rotor k) (window k)) :=
        funext (fun k => (snapshot p c k (rotor k) (rotor_unit k) (v k) (hv k) (window k)).1)
    have hr : observed p c minus v window = (fun k => rightSum k (v k) (rotor k) (window k)) :=
        funext (fun k => (snapshot p c k (rotor k) (rotor_unit k) (v k) (hv k) (window k)).2)
    rw [hl,hr]
    exact FixedLimit.moving_initial_long_half window v hv hn

end CNNA.SixArm
