module

public import LocalStar.ResponseGenesisShellLorentzBridge
public import LocalStar.ResponseLorentzB13GenesisHistoryZorn

@[expose] public section

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

/-- The existing first historical complex action, retained as a zero-sum shell vector. -/
def b21HistoryLift (x : Child four → QStar) : LV four → QStar :=
  b21ShellLift (cact b20FirstComplex x)

theorem b21_history_lift_zeroSum (x : Child four → QStar) :
    sumV four (b21HistoryLift x) = 𝟘 :=
  b21_shell_lift_zeroSum _

theorem b21_history_first_complex_sq (x : CV four)
    (hx : ∀ l, l ≠ q1 → l ≠ q2 → x l = 𝟘) (l : Child four) :
    cact b20FirstComplex (cact b20FirstComplex x) l = -x l :=
  b20_first_complex_sq x hx l

theorem b21_history_opposite (i j : Child four) :
    histJ q2 q1 i j = -b20FirstComplex i j := by
  rw [b20_first_complex_eq_histJ]
  exact histJ_opposite (by decide) i j

end PLie
end LocalStar
