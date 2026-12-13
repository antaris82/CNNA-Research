module

public import LocalStar.ResponseGenesisLongitudinalSixSpanning

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b23aj20LongFam (X : Op four) : Prop :=
  X = b23ajW12 ∨ X = b23ajW23 ∨ X = b23ajW34

theorem b23aj20_W12_mem : LieGen b23aj20LongFam b23ajW12 :=
  LieGen.base (Or.inl rfl)

theorem b23aj20_W23_mem : LieGen b23aj20LongFam b23ajW23 :=
  LieGen.base (Or.inr (Or.inl rfl))

theorem b23aj20_W34_mem : LieGen b23aj20LongFam b23ajW34 :=
  LieGen.base (Or.inr (Or.inr rfl))

theorem b23aj20_B12_mem : LieGen b23aj20LongFam b23aj2B12 :=
  LieGen.br b23aj20_W12_mem b23aj20_W23_mem

theorem b23aj20_B13_mem : LieGen b23aj20LongFam b23aj2B13 :=
  LieGen.br b23aj20_W12_mem b23aj20_W34_mem

theorem b23aj20_B23_mem : LieGen b23aj20LongFam b23aj2B23 :=
  LieGen.br b23aj20_W23_mem b23aj20_W34_mem

theorem b23aj20_first_mem (a b c : QStar) :
    LieGen b23aj20LongFam (b23aj4First a b c) :=
  LieGen.add
    (LieGen.add
      (LieGen.smul a b23aj20_W12_mem)
      (LieGen.smul b b23aj20_W23_mem))
    (LieGen.smul c b23aj20_W34_mem)

theorem b23aj20_second_mem (d e f : QStar) :
    LieGen b23aj20LongFam (b23aj4Second d e f) :=
  LieGen.add
    (LieGen.add
      (LieGen.smul d b23aj20_B12_mem)
      (LieGen.smul e b23aj20_B13_mem))
    (LieGen.smul f b23aj20_B23_mem)

theorem b23aj20_six_mem (a b c d e f : QStar) :
    LieGen b23aj20LongFam (b23aj4Six a b c d e f) :=
  LieGen.add (b23aj20_first_mem a b c) (b23aj20_second_mem d e f)

theorem b23aj20_zero_carrier :
    b23aj2SkewGauge (opZero : Op four) := by
  constructor
  · intro u v
    change (𝟘 : QStar) = -(𝟘 : QStar)
    rw [neg_zero]
  · exact rowZero_zero

theorem b23aj20_lieGen_carrier {X : Op four}
    (h : LieGen b23aj20LongFam X) : b23aj2SkewGauge X := by
  induction h with
  | base h =>
      rcases h with h | h | h
      · rw [h]
        exact b23aj2_W12_carrier
      · rw [h]
        exact b23aj2_W23_carrier
      · rw [h]
        exact b23aj2_W34_carrier
  | zero =>
      exact b23aj20_zero_carrier
  | add _ _ ih1 ih2 =>
      exact b23aj19_carrier_add ih1 ih2
  | smul c _ ih =>
      exact b23aj19_carrier_smul c ih
  | br _ _ ih1 ih2 =>
      exact b23aj2_carrier_bracket ih1 ih2

theorem b23aj20_carrier_lieGen (X : Op four)
    (h : b23aj2SkewGauge X) : LieGen b23aj20LongFam X := by
  obtain ⟨a, b, c, d, e, f, heq⟩ := b23aj19_six_spanning X h
  rw [heq]
  exact b23aj20_six_mem a b c d e f

theorem b23aj20_lieGen_iff_skewGauge (X : Op four) :
    LieGen b23aj20LongFam X ↔ b23aj2SkewGauge X := by
  constructor
  · exact b23aj20_lieGen_carrier
  · exact b23aj20_carrier_lieGen X

end PLie
end LocalStar
