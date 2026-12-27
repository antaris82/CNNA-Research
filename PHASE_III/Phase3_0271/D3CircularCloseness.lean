import Phase3_0271.D3TransverseUniform

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless PolyId
open CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.DoseProfile CNNA.PaperEWaiting.NativeTurnMetric
open CNNA.PaperEWaiting.RealPhaseCuts CNNA.PaperEWaiting.EarlyLocal CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.CircularCloseness
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
set_option maxRecDepth 4096
set_option maxHeartbeats 150000

private theorem unit_coords (j : Child (r248Arity o)) (k : TreeN) :
    Tiny (phaseX k) 𝟙 ∧ Tiny (phaseY k) 𝟙 := by
  have hn:=phase_unit_actual j k
  obtain ⟨a,b,c,d⟩:=CNNA.PaperFNativeSampling.unit_coord_bounds (phaseX k,phaseY k) hn
  have h:=TreeR.neg_le_neg b
  have g:=TreeR.neg_le_neg d
  rw [neg_neg] at h g
  exact ⟨⟨h,a⟩,⟨g,c⟩⟩

theorem relative_cos (j : Child (r248Arity o)) (k t : TreeN) :
    phaseX t+ -𝟙=(phaseX (k+t)+ -phaseX k)*phaseX k+(phaseY (k+t)+ -phaseY k)*phaseY k := by
  rw [(rotation_shift k t).1,(rotation_shift k t).2]
  let X:=PE.var o
  let Y:=PE.var (s o)
  let C:=PE.var (s (s o))
  let S:=PE.var (s (s (s o)))
  have he:=polyCheck_sound (lookup [phaseX k,phaseY k,phaseX t,phaseY t]) (show polyCheck
    ((C*X+ -(S*Y)+ -X)*X+(S*X+C*Y+ -Y)*Y) ((C+ -PE.one)*(X*X+Y*Y))=true from by decide +kernel)
  change _=(phaseX t+ -𝟙)*(phaseX k*phaseX k+phaseY k*phaseY k) at he
  rw [phase_unit_actual j k,mul_one] at he
  exact he.symm

theorem relative_sin (j : Child (r248Arity o)) (k t : TreeN) :
    phaseY t=(phaseY (k+t)+ -phaseY k)*phaseX k+ -((phaseX (k+t)+ -phaseX k)*phaseY k) := by
  rw [(rotation_shift k t).1,(rotation_shift k t).2]
  let X:=PE.var o
  let Y:=PE.var (s o)
  let C:=PE.var (s (s o))
  let S:=PE.var (s (s (s o)))
  have he:=polyCheck_sound (lookup [phaseX k,phaseY k,phaseX t,phaseY t]) (show polyCheck
    ((S*X+C*Y+ -Y)*X+ -((C*X+ -(S*Y)+ -X)*Y)) (S*(X*X+Y*Y))=true from by decide +kernel)
  change _=phaseY t*(phaseX k*phaseX k+phaseY k*phaseY k) at he
  rw [phase_unit_actual j k,mul_one] at he
  exact he.symm

theorem circular_distance (j : Child (r248Arity o)) (k t : TreeN) (E : F)
    (hE : E+E<𝟙) (hx : Tiny (phaseX (k+t)+ -phaseX k) E)
    (hy : Tiny (phaseY (k+t)+ -phaseY k) E) :
    D t≤E+E ∨ 𝟙+ -D t≤E+E := by
  obtain ⟨hX,hY⟩:=unit_coords j k
  have hC: Tiny (phaseX t+ -𝟙) (E+E) := by
    rw [relative_cos j k t]
    exact (hx.times hX).plus (hy.times hY)
  have hS: Tiny (phaseY t) (E+E) := by
    rw [relative_sin j k t]
    exact (hy.times hX).minus (hx.times hY)
  have hcpos : 𝟘<phaseX t := by
    have z:=TreeR.add_lt_add_right (-(E+E)) hE
    rw [add_neg_cancel] at z
    have w:=TreeR.add_le_add_right 𝟙 hC.1
    rw [add_assoc,neg_add_cancel,add_zero,add_comm (-(E+E))] at w
    exact TreeR.lt_of_lt_of_le z w
  have hc : 𝟘≤C t := by
    apply le_of_ofQ_le
    rw [ofQ_zero]
    exact TreeR.le_of_lt hcpos
  obtain ⟨M,hM,hmetric⟩:=actual_turn_comparison j
  rcases TOField.lt_or_le 𝟘 (Y t) with hs|hs
  · exact Or.inr (TreeR.le_trans ((hmetric t hc).2 hs).1 hS.2)
  · exact Or.inl (TreeR.le_trans ((hmetric t hc).1 (TOField.not_lt_of_le hs)).1 hS.negate.2)

end CNNA.PaperEWaiting.CircularCloseness
