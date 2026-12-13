module

public import LocalStar.ResponseGenesisProjectedFramePair
public import LocalStar.ResponseGenesisLieBivectorAlgebra

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

open PolyId Zorn

def b22eTransverseReading (i : Child four) (v : Cliff.V4 QStar) : QStar :=
  (v.y2 * b13c_transverse_1 (LV.leaf i) +
    v.y3 * b13c_transverse_2 (LV.leaf i)) +
    v.y4 * b13c_transverse_3 (LV.leaf i)

def b22eCoordinateAction (i : Child four) (v : Cliff.V4 QStar) :
    Cliff.V4 QStar :=
  ⟨b22eTransverseReading i v,
   (v.y1 * b21LorentzD1) * b13c_transverse_1 (LV.leaf i),
   (v.y1 * b21LorentzD1) * b13c_transverse_2 (LV.leaf i),
   (v.y1 * b21LorentzD1) * b13c_transverse_3 (LV.leaf i)⟩

theorem b22e_actual_frame_factor (i : Child four) (v : Cliff.V4 QStar) :
    b22ActualResponseFrame i v =
      b22FrameRead (fun u =>
        a3ProjectedInc i u * (v.y1 * b21LorentzD1) +
        b13c_longitudinal u * b22eTransverseReading i v) := by
  rw [b22c_actual_frame_factor]
  rw [b22c_longitudinal_frame_pair,
      b22d_projected_frame_transverse]
  rfl

theorem b22e_biv_transverse (i : Child four) :
    b22ResponseBiv i =
      ⟨-b13c_transverse_1 (LV.leaf i),
       -b13c_transverse_2 (LV.leaf i), 𝟘,
       -b13c_transverse_3 (LV.leaf i), 𝟘, 𝟘⟩ := by
  rcases four_cases i with hi | hi | hi | hi
  · subst i
    simp only [b13t_transverse_1_leaf_1, b13t_transverse_2_leaf_1,
      b13t_transverse_3_leaf_1]
    rfl
  · subst i
    simp only [b13t_transverse_1_leaf_2, b13t_transverse_2_leaf_2,
      b13t_transverse_3_leaf_2, neg_neg]
    rfl
  · subst i
    simp only [b13t_transverse_1_leaf_3, b13t_transverse_2_leaf_3,
      b13t_transverse_3_leaf_3, neg_neg]
    rfl
  · subst i
    simp only [b13t_transverse_1_leaf_4, b13t_transverse_2_leaf_4,
      b13t_transverse_3_leaf_4, neg_neg]
    rfl

def b22eSymbolicAct : Cliff.V4 PE :=
  Cliff.actG (vv i7) (-PE.one) (-PE.one) (-PE.one)
    ⟨-(vv i0), -(vv i1), PE.zero, -(vv i2), PE.zero, PE.zero⟩
    ⟨vv i3, vv i4, vv i5, vv i6⟩

def b22eSymbolicTarget : Cliff.V4 PE :=
  ⟨(vv i4 * vv i0 + vv i5 * vv i1) + vv i6 * vv i2,
   (vv i3 * vv i7) * vv i0,
   (vv i3 * vv i7) * vv i1,
   (vv i3 * vv i7) * vv i2⟩

theorem b22e_cliff_cert :
    Cliff.checkV b22eSymbolicAct b22eSymbolicTarget = true := by
  decide +kernel

theorem b22e_cliff_boost (a b c d : QStar) (v : Cliff.V4 QStar) :
    Cliff.actG d (-𝟙) (-𝟙) (-𝟙)
      ⟨-a, -b, 𝟘, -c, 𝟘, 𝟘⟩ v =
      ⟨(v.y2 * a + v.y3 * b) + v.y4 * c,
       (v.y1 * d) * a, (v.y1 * d) * b, (v.y1 * d) * c⟩ := by
  have h := Cliff.eqV_of_check (K := QStar)
    (lookup [a, b, c, v.y1, v.y2, v.y3, v.y4, d])
    b22e_cliff_cert
  change Cliff.actG d (-𝟙) (-𝟙) (-𝟙)
      ⟨-a, -b, 𝟘, -c, 𝟘, 𝟘⟩ v =
    ⟨(v.y2 * a + v.y3 * b) + v.y4 * c,
     (v.y1 * d) * a, (v.y1 * d) * b, (v.y1 * d) * c⟩ at h
  exact h

theorem b22e_cliff_actual_coordinates (i : Child four)
    (v : Cliff.V4 QStar) :
    Cliff.actG b21LorentzD1 b21LorentzD2
      b21LorentzD3 b21LorentzD4 (b22ResponseBiv i) v =
      b22eCoordinateAction i v := by
  change Cliff.actG b21LorentzD1 (-𝟙) (-𝟙) (-𝟙)
    (b22ResponseBiv i) v = b22eCoordinateAction i v
  rw [b22e_biv_transverse i]
  exact b22e_cliff_boost
    (b13c_transverse_1 (LV.leaf i))
    (b13c_transverse_2 (LV.leaf i))
    (b13c_transverse_3 (LV.leaf i)) b21LorentzD1 v

def b22eActualCoordinateGoal : Prop :=
  ∀ (i : Child four) (v : Cliff.V4 QStar),
    b22ActualResponseFrame i v = b22eCoordinateAction i v

theorem b22e_reduce_actual_bivector
    (h : b22eActualCoordinateGoal) : b22ActualResponseBivGoal := by
  intro i v
  calc
    b22ActualResponseFrame i v = b22eCoordinateAction i v := h i v
    _ = Cliff.actG b21LorentzD1 b21LorentzD2
          b21LorentzD3 b21LorentzD4 (b22ResponseBiv i) v :=
      (b22e_cliff_actual_coordinates i v).symm

end PLie
end LocalStar
