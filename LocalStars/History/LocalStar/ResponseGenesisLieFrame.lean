module

public import LocalStar.ResponseGenesisLorentzBivector
public import LocalStar.ResponseLorentzB13GenesisHistoryZorn

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b22FrameCoeffs (v : Cliff.V4 QStar) (i : Child four) : QStar :=
  if i = q1 then v.y1
  else if i = q2 then v.y2
  else if i = q3 then v.y3
  else v.y4

def b22FrameLift (v : Cliff.V4 QStar) : LV four → QStar :=
  b13yCombine (b22FrameCoeffs v)

def b22FrameRead (v : LV four → QStar) : Cliff.V4 QStar :=
  ⟨b13hCoeff v q1, b13hCoeff v q2,
   b13hCoeff v q3, b13hCoeff v q4⟩

theorem b22_frame_read_lift (v : Cliff.V4 QStar) :
    b22FrameRead (b22FrameLift v) = v := by
  apply Cliff.v4_ext
  · change b13hCoeff (b13yCombine (b22FrameCoeffs v)) q1 = v.y1
    rw [b13t_coeff_after_combine (b22FrameCoeffs v) q1]
    rfl
  · change b13hCoeff (b13yCombine (b22FrameCoeffs v)) q2 = v.y2
    rw [b13t_coeff_after_combine (b22FrameCoeffs v) q2]
    rfl
  · change b13hCoeff (b13yCombine (b22FrameCoeffs v)) q3 = v.y3
    rw [b13t_coeff_after_combine (b22FrameCoeffs v) q3]
    rfl
  · change b13hCoeff (b13yCombine (b22FrameCoeffs v)) q4 = v.y4
    rw [b13t_coeff_after_combine (b22FrameCoeffs v) q4]
    rfl

theorem b22_frame_lift_read (v : LV four → QStar)
    (hz : sumV four v = 𝟘) (u : LV four) :
    b22FrameLift (b22FrameRead v) u = v u := by
  have hcoeff : b22FrameCoeffs (b22FrameRead v) = b13hCoeff v := by
    funext i
    rcases four_cases i with hi | hi | hi | hi
    · subst i
      rfl
    · subst i
      rfl
    · subst i
      rfl
    · subst i
      rfl
  change b13yCombine (b22FrameCoeffs (b22FrameRead v)) u = v u
  rw [hcoeff]
  exact b13s_span_zeroSum v hz u

def b22ActualResponseFrame (i : Child four) (v : Cliff.V4 QStar) :
    Cliff.V4 QStar :=
  b22FrameRead (act (singletonMixed i) (b22FrameLift v))

def b22Biv1 : Cliff.Biv QStar :=
  ⟨-hf, -hf, 𝟘, -hf, 𝟘, 𝟘⟩

def b22Biv2 : Cliff.Biv QStar :=
  ⟨-hf, hf, 𝟘, hf, 𝟘, 𝟘⟩

def b22Biv3 : Cliff.Biv QStar :=
  ⟨hf, -hf, 𝟘, hf, 𝟘, 𝟘⟩

def b22Biv4 : Cliff.Biv QStar :=
  ⟨hf, hf, 𝟘, -hf, 𝟘, 𝟘⟩

def b22ResponseBiv (i : Child four) : Cliff.Biv QStar :=
  if i = q1 then b22Biv1
  else if i = q2 then b22Biv2
  else if i = q3 then b22Biv3
  else b22Biv4

def b22ActualResponseBivGoal : Prop :=
  ∀ (i : Child four) (v : Cliff.V4 QStar),
    b22ActualResponseFrame i v =
      Cliff.actG b21LorentzD1 b21LorentzD2
        b21LorentzD3 b21LorentzD4 (b22ResponseBiv i) v

end PLie
end LocalStar
