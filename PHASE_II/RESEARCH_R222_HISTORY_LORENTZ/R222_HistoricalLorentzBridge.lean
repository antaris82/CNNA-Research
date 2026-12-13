import LocalStar.ResponseGenesisHistoryTransport
import Rootless_Global.G107AbstractResponseDualAlgebra

set_option maxHeartbeats 10000000

open CSR CRing TField TOField FinSum

namespace LocalStar
namespace PLie

def r222ShellHistoricalComplex (z : LV four → QStar) : LV four → QStar :=
  b21HistoryLift (fun i => z (LV.leaf i))

def r222HistoricalCoordinatePlane (a b : QStar) : CV four :=
  fun i => delta q1 a i + delta q2 b i

def r222HistoricalLorentzPair (x y : CV four) : QStar :=
  b13mGram (b21ShellLift x) (b21ShellLift y)

theorem r222_shell_lift_injective (x y : CV four)
    (h : b21ShellLift x = b21ShellLift y) : x = y := by
  funext i
  exact congrFun h (LV.leaf i)

theorem r222_shell_lift_add (x y : CV four) (u : LV four) :
    b21ShellLift (fun i => x i + y i) u =
      b21ShellLift x u + b21ShellLift y u := by
  cases u with
  | center =>
      change -sumC four (fun i => x i + y i) =
        -sumC four x + -sumC four y
      rw [sumC_add, neg_add]
  | leaf i =>
      rfl

theorem r222_shell_lift_neg (x : CV four) (u : LV four) :
    b21ShellLift (fun i => -x i) u = -(b21ShellLift x u) := by
  cases u with
  | center =>
      change -sumC four (fun i => -x i) = -(-sumC four x)
      rw [sumC_neg]
  | leaf i =>
      rfl

theorem r222_history_double_lift (x : CV four)
    (hx : ∀ i, i ≠ q1 → i ≠ q2 → x i = 𝟘) (u : LV four) :
    b21HistoryLift (cact b20FirstComplex x) u =
      -(b21ShellLift x u) := by
  cases u with
  | center =>
      change -sumC four (fun i =>
        cact b20FirstComplex (cact b20FirstComplex x) i) =
        -(-sumC four x)
      rw [sumC_congr (fun i => b20_first_complex_sq x hx i), sumC_neg]
  | leaf i =>
      exact b20_first_complex_sq x hx i

theorem r222_shell_historical_complex_lift (x : CV four) :
    r222ShellHistoricalComplex (b21ShellLift x) = b21HistoryLift x := by
  rfl

theorem r222_shell_historical_complex_square (x : CV four)
    (hx : ∀ i, i ≠ q1 → i ≠ q2 → x i = 𝟘) (u : LV four) :
    r222ShellHistoricalComplex
      (r222ShellHistoricalComplex (b21ShellLift x)) u =
      -(b21ShellLift x u) := by
  calc
    r222ShellHistoricalComplex
        (r222ShellHistoricalComplex (b21ShellLift x)) u =
        r222ShellHistoricalComplex (b21HistoryLift x) u := by
          rw [r222_shell_historical_complex_lift]
    _ = r222ShellHistoricalComplex
        (b21ShellLift (cact b20FirstComplex x)) u := rfl
    _ = b21HistoryLift (cact b20FirstComplex x) u := by
          rw [r222_shell_historical_complex_lift]
    _ = -(b21ShellLift x u) := r222_history_double_lift x hx u

theorem r222_historical_plane_supported (a b : QStar) (i : Child four)
    (hi1 : i ≠ q1) (hi2 : i ≠ q2) :
    r222HistoricalCoordinatePlane a b i = 𝟘 := by
  change delta q1 a i + delta q2 b i = 𝟘
  rw [delta_ne a hi1, delta_ne b hi2, add_zero]

theorem r222_historical_plane_J_square (a b : QStar) (i : Child four) :
    cact b20FirstComplex
      (cact b20FirstComplex (r222HistoricalCoordinatePlane a b)) i =
      -(r222HistoricalCoordinatePlane a b i) := by
  exact b20_first_complex_sq _
    (fun l h1 h2 => r222_historical_plane_supported a b l h1 h2) i

theorem r222_historical_plane_shell_J_square (a b : QStar)
    (u : LV four) :
    r222ShellHistoricalComplex
      (r222ShellHistoricalComplex
        (b21ShellLift (r222HistoricalCoordinatePlane a b))) u =
      -(b21ShellLift (r222HistoricalCoordinatePlane a b) u) := by
  exact r222_shell_historical_complex_square _
    (fun l h1 h2 => r222_historical_plane_supported a b l h1 h2) u

theorem r222_historical_lorentz_pair_bridge (x y : CV four) :
    r222HistoricalLorentzPair x y =
      Shell.gramQuad x (b21JLeaves y) :=
  b21_shell_lorentz_bridge x y


def r222HistoricalComplexCoord (z : QStar × QStar) : QStar × QStar :=
  (-z.2, z.1)

def r222HistoricalSplitCoord (z : QStar × QStar) : QStar × QStar :=
  (z.2, z.1)

def r222HistoricalPositiveForm (z w : QStar × QStar) : QStar :=
  hf * (z.1 * w.1 + z.2 * w.2)

def r222HistoricalAntiForm (z w : QStar × QStar) : QStar :=
  (𝟙 + hf) * (z.1 * w.2 + z.2 * w.1)

def r222HistoricalSignedIso : Rootless.SignedResponseIso QStar QStar where
  negV := fun x => -x
  negD := fun x => -x
  negV_involutive := fun x => neg_neg x
  toDual := fun x => x
  fromDual := fun x => x
  from_to := fun _x => rfl
  to_from := fun _x => rfl
  to_neg := fun _x => rfl

theorem r222_signed_complex_coordinate (z : QStar × QStar) :
    r222HistoricalSignedIso.complex z = r222HistoricalComplexCoord z := rfl

theorem r222_signed_split_coordinate (z : QStar × QStar) :
    r222HistoricalSignedIso.split z = r222HistoricalSplitCoord z := rfl

theorem r222_historical_complex_coord_square (z : QStar × QStar) :
    r222HistoricalComplexCoord (r222HistoricalComplexCoord z) =
      (-z.1, -z.2) := rfl

theorem r222_historical_split_coord_square (z : QStar × QStar) :
    r222HistoricalSplitCoord (r222HistoricalSplitCoord z) = z := rfl

theorem r222_historical_complex_split_anticommute (z : QStar × QStar) :
    r222HistoricalComplexCoord (r222HistoricalSplitCoord z) =
      (-(r222HistoricalSplitCoord (r222HistoricalComplexCoord z)).1,
       -(r222HistoricalSplitCoord (r222HistoricalComplexCoord z)).2) := by
  cases z with
  | mk a b =>
      apply Prod.ext
      · rfl
      · exact (neg_neg b).symm

theorem r222_historical_positive_J_invariant (z w : QStar × QStar) :
    r222HistoricalPositiveForm (r222HistoricalComplexCoord z)
      (r222HistoricalComplexCoord w) = r222HistoricalPositiveForm z w := by
  change hf * ((-z.2) * (-w.2) + z.1 * w.1) =
    hf * (z.1 * w.1 + z.2 * w.2)
  rw [neg_mul_neg, add_comm]

theorem r222_historical_anti_J_antiinvariant (z w : QStar × QStar) :
    r222HistoricalAntiForm (r222HistoricalComplexCoord z)
      (r222HistoricalComplexCoord w) = -r222HistoricalAntiForm z w := by
  change (𝟙 + hf) * ((-z.2) * w.1 + z.1 * (-w.2)) =
    -((𝟙 + hf) * (z.1 * w.2 + z.2 * w.1))
  rw [neg_mul, mul_neg, ← neg_add,
      add_comm (z.2 * w.1) (z.1 * w.2), mul_neg]

theorem r222_three_mul_half : ((𝟙 + 𝟙) + 𝟙) * hf = 𝟙 + hf := by
  rw [right_distrib, two_hf, one_mul]

theorem r222_historical_anti_split_representation (z w : QStar × QStar) :
    r222HistoricalAntiForm z w =
      ((𝟙 + 𝟙) + 𝟙) *
        r222HistoricalPositiveForm z (r222HistoricalSplitCoord w) := by
  change (𝟙 + hf) * (z.1 * w.2 + z.2 * w.1) =
    ((𝟙 + 𝟙) + 𝟙) * (hf * (z.1 * w.2 + z.2 * w.1))
  rw [← mul_assoc, r222_three_mul_half]

end PLie
end LocalStar


