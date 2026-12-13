module

public import LocalStar.ResponseGenesisLongitudinalBirthIndependence

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23aj2B12 : Op four := comm b23ajW12 b23ajW23
def b23aj2B13 : Op four := comm b23ajW12 b23ajW34
def b23aj2B23 : Op four := comm b23ajW23 b23ajW34

def b23aj2SkewGauge (X : Op four) : Prop := IsSkew X ∧ RowZero X

theorem b23aj2_skew_comm_skew {X Y : Op four}
    (hX : IsSkew X) (hY : IsSkew Y) : IsSkew (comm X Y) := by
  intro u v
  have hXY : opMul X Y v u = opMul Y X u v := by
    unfold opMul
    apply sumV_congr
    intro z
    rw [hX v z, hY z u, neg_mul_neg, mul_comm]
  have hYX : opMul Y X v u = opMul X Y u v := by
    unfold opMul
    apply sumV_congr
    intro z
    rw [hY v z, hX z u, neg_mul_neg, mul_comm]
  change opMul X Y u v + -opMul Y X u v =
    -(opMul X Y v u + -opMul Y X v u)
  rw [hXY, hYX, neg_sub_eq]

theorem b23aj2_Q_rowZero (B : Child four → Bool) :
    RowZero (b23aaStageQCandidate B) := by
  intro u
  change sumV four (fun v =>
    inv (card (K := QStar) four B + 𝟙) *
      (respR B u v + -respP B u v)) = 𝟘
  rw [sumV_mul_left, sumV_sub, respR_row_sum B u,
    respP_row_sum B u, add_neg_cancel, mul_zero]

theorem b23aj2_carrier_bracket {X Y : Op four}
    (hX : b23aj2SkewGauge X) (hY : b23aj2SkewGauge Y) :
    b23aj2SkewGauge (comm X Y) :=
  ⟨b23aj2_skew_comm_skew hX.1 hY.1,
   comm_rowZero hX.2 hY.2⟩

theorem b23aj2_W12_carrier : b23aj2SkewGauge b23ajW12 :=
  ⟨comm_skew (b23aa_Q_symmetric b15Stage2)
      (b23aa_Q_symmetric b15Stage1),
   comm_rowZero (b23aj2_Q_rowZero b15Stage2)
      (b23aj2_Q_rowZero b15Stage1)⟩

theorem b23aj2_W23_carrier : b23aj2SkewGauge b23ajW23 :=
  ⟨comm_skew (b23aa_Q_symmetric b15Stage3)
      (b23aa_Q_symmetric b15Stage2),
   comm_rowZero (b23aj2_Q_rowZero b15Stage3)
      (b23aj2_Q_rowZero b15Stage2)⟩

theorem b23aj2_W34_carrier : b23aj2SkewGauge b23ajW34 :=
  ⟨comm_skew (b23aa_Q_symmetric b15Stage4)
      (b23aa_Q_symmetric b15Stage3),
   comm_rowZero (b23aj2_Q_rowZero b15Stage4)
      (b23aj2_Q_rowZero b15Stage3)⟩

theorem b23aj2_B12_carrier : b23aj2SkewGauge b23aj2B12 :=
  b23aj2_carrier_bracket b23aj2_W12_carrier b23aj2_W23_carrier

theorem b23aj2_B13_carrier : b23aj2SkewGauge b23aj2B13 :=
  b23aj2_carrier_bracket b23aj2_W12_carrier b23aj2_W34_carrier

theorem b23aj2_B23_carrier : b23aj2SkewGauge b23aj2B23 :=
  b23aj2_carrier_bracket b23aj2_W23_carrier b23aj2_W34_carrier

theorem b23aj2_six_carrier :
    b23aj2SkewGauge b23ajW12 ∧
    b23aj2SkewGauge b23ajW23 ∧
    b23aj2SkewGauge b23ajW34 ∧
    b23aj2SkewGauge b23aj2B12 ∧
    b23aj2SkewGauge b23aj2B13 ∧
    b23aj2SkewGauge b23aj2B23 :=
  ⟨b23aj2_W12_carrier, b23aj2_W23_carrier,
   b23aj2_W34_carrier, b23aj2_B12_carrier,
   b23aj2_B13_carrier, b23aj2_B23_carrier⟩

end PLie
end LocalStar
