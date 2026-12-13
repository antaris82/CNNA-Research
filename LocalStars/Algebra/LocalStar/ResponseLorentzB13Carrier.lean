module

public import LocalStar.ResponseLorentzB13Core

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b13c_longitudinal : LV four → QStar :=
  act Qfull (incVec q1)

def b13c_transverse_1 : LV four → QStar :=
  fun u => hf * (uv q1 q3 u + uv q2 q4 u)

def b13c_transverse_2 : LV four → QStar :=
  fun u => hf * (uv q1 q2 u + uv q3 q4 u)

def b13c_transverse_3 : LV four → QStar :=
  fun u => hf * (uv q1 q2 u + uv q4 q3 u)

theorem b13c_longitudinal_center :
    b13c_longitudinal LV.center = -𝟙 :=
  qInc_center q1

theorem b13c_longitudinal_leaf (j : Child four) :
    b13c_longitudinal (LV.leaf j) = a3Quarter :=
  qInc_leaf q1 j

theorem b13c_J_kills_constant :
    act b12RawForm (fun _ : LV four => (𝟙 : QStar)) =
      (fun _ : LV four => (𝟘 : QStar)) := by
  funext u
  change sumV four (fun w => b12RawForm u w * 𝟙) = 𝟘
  rw [sumV_congr (fun w => mul_one (b12RawForm u w))]
  exact b12RawForm_doubleZero.1 u

theorem b13c_constant_ne_zero :
    (fun _ : LV four => (𝟙 : QStar)) ≠
      (fun _ : LV four => (𝟘 : QStar)) := by
  intro h
  exact one_ne_zero' (congrFun h LV.center)

end PLie
end LocalStar
