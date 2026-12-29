import PlaneCompiler
import Rootless_Global.G699HaarFiniteResponseCommutant

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless.NativeMixEntry
open PolyId Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "U" => r163EdgeUnit
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "D" => omegaHaarCompletion_difference
local notation "S" => omegaHaarCompletion_scale
local notation "Q" => r249Base
local notation "q" b => r249P b
local notation "J" b => Child (r248Arity b)
local notation "run" => PrimitiveConjugateMark.run
local notation "o" => TreeN.zero

def invWidth (b : TreeN) : QStar := inv (q b)
def rho (b : TreeN) : QStar := 𝟙 + -invWidth b
def siblingBeta (b : TreeN) : QStar := (rho b * (-invWidth b)) + (rho b * (-invWidth b))
def childBeta (b : TreeN) : QStar := (rho b * rho b * invWidth b) + (rho b * rho b * invWidth b)

theorem single_run (p : N) (a : OmegaHaarAnchorIndex) (x : H p) :
    run p [a] x = R p a x := by
    change r181ResponseEval p (r186ReflectionExpr a) x = _
    exact r186ReflectionExpr_eval p a x

theorem sibling_entry (p v : N) (b : TreeN) (i j : J b) (h : i ≠ j) :
    B p (U p (v,i.idx)) (run p [Q v b] (U p (v,j.idx))) = ofQ (siblingBeta b) := by
    have hij : i.idx ≠ j.idx := fun hh => h (Child.ext hh)
    have he : (v,j.idx) ≠ (v,i.idx) := fun hh => hij (congrArg Prod.snd hh).symm
    rw [single_run,omegaHaarCompletion_pair_reflection_right,r163EdgeUnit_pair_distinct p _ _ he,
      neg_zero,add_zero,r183RootProjectorEntry,pt_ne hij,zero_add,omegaRealTwo_mul_eq_add,
      ← ofQ_add]
    rfl

theorem child_projector_entry (p v : N) (b : TreeN) (j c : J b) :
    B p (U p (omegaStep o v j.idx,c.idx)) (P p (Q v b) (U p (v,j.idx))) =
      ofQ (rho b * rho b * invWidth b) := by
    let a : OmegaHaarAnchorIndex := ⟨v,b⟩
    let A := r183RootAmplitude b j
    let m : QStar := -inv (q b)
    rw [omegaHaarCompletion_pair_comm,r163EdgeUnit_pair,omegaHaarCompletion_reminimize_pinned,
      omegaHaarGlobalUnion_pinned_edge,r183RootCut_stage]
    change omegaRealEdgeDrop (omegaHaarStagePotential v b (omegaHaarRootModeStage a A m))
      (omegaStep o v j.idx,c.idx) = _
    rw [omegaHaarRootModeStage_potential a A m (r183RootAmplitude_balanced b j),omegaRealEdgeDrop_ofQ]
    apply congrArg TreeR.ofQ
    change (omegaShiftedHaarMode (TreeN.succ b) v (omegaFiniteSectorAmplitudeExtend b A)
      (omegaSelectedWordNode o v [j]) + m) +
      -(omegaShiftedHaarMode (TreeN.succ b) v (omegaFiniteSectorAmplitudeExtend b A)
      (omegaSelectedWordNode o v [c,j]) + m) = _
    rw [CRing.add_sub_add_right,omegaShiftedHaarMode_selected,omegaShiftedHaarMode_selected]
    change omegaNoteSectorProfile (TreeN.succ b) TreeN.one (omegaFiniteSectorAmplitudeExtend b A j.idx) +
      -omegaNoteSectorProfile (TreeN.succ b) TreeN.two (omegaFiniteSectorAmplitudeExtend b A j.idx) = _
    rw [show omegaFiniteSectorAmplitudeExtend b A j.idx = A j from
        congrFun (omegaFiniteSectorAmplitudeTable_extend b A) j]
    change omegaNoteSectorProfile (TreeN.succ b) TreeN.one (inv (q b) + -pt j.idx j.idx) +
      -omegaNoteSectorProfile (TreeN.succ b) TreeN.two (inv (q b) + -pt j.idx j.idx) = _
    rw [pt_self]
    unfold omegaNoteSectorProfile
    rw [show TreeN.one = TreeN.succ TreeN.zero from rfl,show TreeN.two = TreeN.succ (TreeN.succ TreeN.zero) from rfl,
      omegaNoteDecay_succ,omegaNoteDecay_succ,omegaNoteDecay_succ,omegaNoteDecay_zero]
    unfold omegaNoteChildValue omegaNoteArity
    rw [mul_one]
    change (inv (q b) + -𝟙) * (𝟙 + -inv (q b)) +
      -((inv (q b) + -𝟙) * (𝟙 + -(inv (q b) * inv (q b)))) = _
    unfold rho invWidth
    let X := PE.var o
    have he : polyCheck ((X + -PE.one)*(PE.one + -X) + -((X + -PE.one)*(PE.one + -(X*X))))
      ((PE.one + -X)*(PE.one + -X)*X) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [inv (q b)]) he

theorem child_entry (p v : N) (b : TreeN) (j c : J b) :
    B p (U p (omegaStep o v j.idx,c.idx)) (run p [Q v b] (U p (v,j.idx))) = ofQ (childBeta b) := by
    have h : (v,j.idx) ≠ (omegaStep o v j.idx,c.idx) := by
      intro he
      have hh := congrArg Prod.fst he
      exact omegaStep_ne_source_of_height v j.idx hh.symm
    rw [single_run,omegaHaarCompletion_pair_reflection_right,r163EdgeUnit_pair_distinct p _ _ h,
      neg_zero,add_zero,child_projector_entry,omegaRealTwo_mul_eq_add,← ofQ_add]
    rfl

end LocalStar.Rootless.NativeMixEntry
