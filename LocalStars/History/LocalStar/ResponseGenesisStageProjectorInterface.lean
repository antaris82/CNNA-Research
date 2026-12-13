module

public import LocalStar.ResponseGenesisStageRelativeTriple

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23aaStageQCandidate (B : Child four → Bool) : Op four :=
  opSmul (inv (card (K := QStar) four B + 𝟙))
    (opSub (respR B) (respP B))

def b23aaStageProjectorMixed (B : Child four → Bool)
    (n : Child four) : Op four :=
  opAdd
    (opMul (respP B) (opMul (respR (single n)) (b23aaStageQCandidate B)))
    (opMul (b23aaStageQCandidate B) (opMul (respR (single n)) (respP B)))

def b23aaStageProjectorGoal : Prop :=
  ∀ (B : Child four → Bool) (n : Child four), B n = true →
    b23aaStageProjectorMixed B n = b23zStageMixed B n

def b23aaStageOrthogonalityGoal : Prop :=
  ∀ B : Child four → Bool,
    opMul (b23aaStageQCandidate B) (b23aaStageQCandidate B) =
      b23aaStageQCandidate B ∧
    opMul (respP B) (b23aaStageQCandidate B) = opZero ∧
    opMul (b23aaStageQCandidate B) (respP B) = opZero

theorem b23aa_P_idempotent (B : Child four → Bool) :
    opMul (respP B) (respP B) = respP B := by
  funext u
  funext v
  exact opMul_respP_subset (A := B) (B := B) (fun _ hi => hi) u v

theorem b23aa_P_incVec (B : Child four → Bool)
    (n : Child four) (u : LV four) :
    act (respP B) (incVec n) u = b23zProjectedInc B n u := by
  change act (respP B) (incVec n) u = respP B u (LV.leaf n)
  rw [a3_act_incVec, respP_center_col, neg_zero, add_zero]

theorem b23aa_long_residual (B : Child four → Bool)
    (n : Child four) (u : LV four) :
    b23zStageLong B n u =
      incVec n u + -act (respP B) (incVec n) u := by
  change incVec n u + -b23zProjectedInc B n u =
    incVec n u + -act (respP B) (incVec n) u
  exact (congrArg (fun x : QStar => incVec n u + -x)
    (b23aa_P_incVec B n u)).symm

theorem b23aa_Q_symmetric (B : Child four → Bool) :
    IsSymm (b23aaStageQCandidate B) := by
  intro u v
  change inv (card (K := QStar) four B + 𝟙) *
      (respR B u v + -respP B u v) =
    inv (card (K := QStar) four B + 𝟙) *
      (respR B v u + -respP B v u)
  rw [respR_symm B u v, respP_symm B u v]

theorem b23aa_Q_absent_col (B : Child four → Bool)
    {j : Child four} (hj : B j = false) (u : LV four) :
    b23aaStageQCandidate B u (LV.leaf j) = 𝟘 := by
  change inv (card (K := QStar) four B + 𝟙) *
    (respR B u (LV.leaf j) + -respP B u (LV.leaf j)) = 𝟘
  rw [respR_absent' hj u, respP_absent' hj u, neg_zero, add_zero, mul_zero]

theorem b23aa_Q_absent_row (B : Child four → Bool)
    {j : Child four} (hj : B j = false) (u : LV four) :
    b23aaStageQCandidate B (LV.leaf j) u = 𝟘 := by
  rw [b23aa_Q_symmetric B (LV.leaf j) u]
  exact b23aa_Q_absent_col B hj u

end PLie
end LocalStar
