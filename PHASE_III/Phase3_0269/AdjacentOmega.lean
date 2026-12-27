import Phase3_0269.AdjacentBeat
import Phase3_0269.OmegaConsequences

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open LocalStar.SComplex CNNA.PaperFNativeSampling CNNA.PaperFOutletLimit
open CNNA.JointStep

namespace CNNA.AdjacentOmega
local notation "F" => TreeR QStar
local notation "C" => r173RotationCoord
local notation "U" => r173RotationOne
local notation "N" => OmegaNode TreeN.zero
variable (p : N) (c : SixArm.Site) (W : TreeN → TreeN)

def readout (phase : TreeN → C) (f : C → F) (b : TreeN) :=
    SixArm.score p c b (phase b) f (SixArm.prepare p c U) (W b)

def delta (phase : TreeN → C) (b : TreeN) :=
    readout p c W phase plus b + -readout p c W phase minus b

theorem beat_exact (b : TreeN) :
        AdjacentBeat.comparison b = SixArm.beat b (TreeN.succ b) := rfl

theorem beat_scores (h : LongWindow W) :
        ConvergesTo (readout p c W AdjacentBeat.comparison plus) ((𝟙 + limitMoment.2) * c109Half) ∧
        ConvergesTo (readout p c W AdjacentBeat.comparison minus) ((𝟙 + -limitMoment.2) * c109Half) := by
    obtain ⟨hl,hr⟩ := AdjacentBeat.actual_registers W h
    have H (b : TreeN) := SixArm.snapshot p c b (AdjacentBeat.comparison b)
        (SixArm.beat_unit b (TreeN.succ b)) U r173Rotation_one_unit (W b)
    have hL : readout p c W AdjacentBeat.comparison plus =
        (fun b => leftSum b U (AdjacentBeat.comparison b) (W b)) := funext (fun b => (H b).1)
    have hR : readout p c W AdjacentBeat.comparison minus =
        (fun b => rightSum b U (AdjacentBeat.comparison b) (W b)) := funext (fun b => (H b).2)
    rw [hL,hR]
    exact ⟨hl,hr⟩

theorem positive_beat : (𝟘 : F) < limitMoment.2 := by
    rw [← ofQ_zero]
    exact ofQ_lt_ofQ (TOField.mul_pos c109_two_pos (TOField.inv_pos five_pos))

theorem same_preparation (h : LongWindow W) :
        ConvergesTo (delta p c W rotor) 𝟘 ∧
        ConvergesTo (delta p c W AdjacentBeat.comparison) limitMoment.2 ∧
        (𝟘 : F) < limitMoment.2 := by
    obtain ⟨hl,hr⟩ := beat_scores p c W h
    have hd := TreeR.converges_add hl (TreeR.converges_neg hr)
    have he (v : F) : (𝟙+v)*c109Half + -((𝟙+ -v)*c109Half) = v := by
        rw [← neg_mul,← right_distrib,neg_add,neg_neg,add_add_add_comm,
            add_neg_cancel,zero_add,right_distrib,← left_distrib,c109_half_double,mul_one]
    rw [he] at hd
    exact ⟨SixArm.any_window p c (fun _ => U) (fun _ => r173Rotation_one_unit) W,hd,positive_beat⟩

theorem distinct (h : LongWindow W) :
        delta p c W rotor ≠ delta p c W AdjacentBeat.comparison := by
    obtain ⟨ha,hb,hp⟩ := same_preparation p c W h
    intro he
    rw [he] at ha
    rw [TreeR.limit_unique ha hb] at hp
    exact TreeR.lt_irrefl _ hp

end CNNA.AdjacentOmega
