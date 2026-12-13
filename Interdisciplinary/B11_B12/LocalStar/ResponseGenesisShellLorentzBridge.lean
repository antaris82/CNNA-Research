module

public import LocalStar.ResponseLorentzB13BasisNondegenerate
public import LocalStar.ShellSymmetry

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def b21ShellLift (a : Child four → QStar) : LV four → QStar
  | LV.center => -sumC four a
  | LV.leaf i => a i

theorem b21_shell_lift_zeroSum (a : Child four → QStar) :
    sumV four (b21ShellLift a) = 𝟘 := by
  change Shell.osum (Shell.shellZ a) = 𝟘
  exact Shell.osum_shellZ a

theorem b21_shell_pair (a b : Child four → QStar) :
    b13mPair (b21ShellLift a) (b21ShellLift b) =
      Shell.gramQuad a b := by
  change Shell.odot (Shell.shellZ a) (Shell.shellZ b) =
    Shell.gramQuad a b
  exact Shell.odot_shellZ a b

def b21JLeaves (a : Child four → QStar) (i : Child four) : QStar :=
  act b12RawForm (b21ShellLift a) (LV.leaf i)

theorem b21_J_zeroSum (a : Child four → QStar) :
    sumV four (act b12RawForm (b21ShellLift a)) = 𝟘 := by
  change sumV four (fun u =>
    sumV four (fun w => b12RawForm u w * b21ShellLift a w)) = 𝟘
  rw [sumV_swap]
  exact sumV_eq_zero (fun w => by
    rw [sumV_mul_right, b12RawForm_doubleZero.2 w, zero_mul])

theorem b21_J_lift (a : Child four → QStar) (u : LV four) :
    act b12RawForm (b21ShellLift a) u =
      b21ShellLift (b21JLeaves a) u := by
  cases u with
  | center =>
      have h := b13h_zeroSum_center
        (act b12RawForm (b21ShellLift a)) (b21_J_zeroSum a)
      change act b12RawForm (b21ShellLift a) LV.center =
        -b13hLeafSum (act b12RawForm (b21ShellLift a))
      exact h
  | leaf i =>
      rfl

theorem b21_shell_lorentz_bridge (a b : Child four → QStar) :
    b13mGram (b21ShellLift a) (b21ShellLift b) =
      Shell.gramQuad a (b21JLeaves b) := by
  calc
    b13mGram (b21ShellLift a) (b21ShellLift b) =
        b13mPair (b21ShellLift a) (b21ShellLift (b21JLeaves b)) := by
          unfold b13mGram b13mPair
          apply sumV_congr
          intro u
          rw [b21_J_lift b u]
    _ = Shell.gramQuad a (b21JLeaves b) :=
      b21_shell_pair a (b21JLeaves b)

end PLie
end LocalStar
