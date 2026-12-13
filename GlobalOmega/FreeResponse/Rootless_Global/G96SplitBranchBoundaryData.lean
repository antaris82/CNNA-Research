import Rootless_Global.G95ConditionalOmegaExistenceInduction
import Rootless_Global.G81SplitProfiles

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-- Values on the original terminals, with the new junction fixed at zero. -/
def omegaSplitZeroData (w : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar) (x : OmegaNode TreeN.zero) : QStar :=
  if x = w then 𝟘 else g x

/-- Unit junction excitation, zero on every original nonjunction terminal. -/
def omegaSplitUnitData (w x : OmegaNode TreeN.zero) : QStar :=
  if x = w then 𝟙 else 𝟘

/-- Terminal data for an arbitrary prescribed junction voltage. -/
def omegaSplitAtData (w : OmegaNode TreeN.zero)
    (g : OmegaNode TreeN.zero → QStar) (t : QStar)
    (x : OmegaNode TreeN.zero) : QStar :=
  if x = w then t else g x

theorem omegaSplitZeroData_junction
    (w : OmegaNode TreeN.zero) (g : OmegaNode TreeN.zero → QStar) :
    omegaSplitZeroData w g w = 𝟘 := by
  unfold omegaSplitZeroData
  rw [ite_eq_left rfl]

theorem omegaSplitUnitData_junction (w : OmegaNode TreeN.zero) :
    omegaSplitUnitData w w = 𝟙 := by
  unfold omegaSplitUnitData
  rw [ite_eq_left rfl]

theorem omegaSplitAtData_junction
    (w : OmegaNode TreeN.zero) (g : OmegaNode TreeN.zero → QStar)
    (t : QStar) : omegaSplitAtData w g t w = t := by
  unfold omegaSplitAtData
  rw [ite_eq_left rfl]

theorem omegaSplitData_terminal
    (w : OmegaNode TreeN.zero) (g : OmegaNode TreeN.zero → QStar)
    (t : QStar) (x : OmegaNode TreeN.zero) (hx : x ≠ w) :
    omegaSplitZeroData w g x = g x ∧
    omegaSplitUnitData w x = 𝟘 ∧
    omegaSplitAtData w g t x = g x := by
  constructor
  · change (if x = w then 𝟘 else g x) = g x
    exact ite_eq_right hx
  constructor
  · change (if x = w then 𝟙 else 𝟘) = 𝟘
    exact ite_eq_right hx
  · change (if x = w then t else g x) = g x
    exact ite_eq_right hx

theorem omegaSplitAtData_affine
    (w : OmegaNode TreeN.zero) (g : OmegaNode TreeN.zero → QStar)
    (t : QStar) :
    (fun x => omegaSplitZeroData w g x + t * omegaSplitUnitData w x) =
      omegaSplitAtData w g t := by
  funext x
  change (if x = w then 𝟘 else g x) +
    t * (if x = w then 𝟙 else 𝟘) = (if x = w then t else g x)
  by_cases hx : x = w
  · simp only [ite_eq_left hx, mul_one, zero_add]
  · simp only [ite_eq_right hx, mul_zero, add_zero]

/-- Finitely many recursively available branch responses at 0 and 1 can
    be assembled without an infinite choice principle. -/
theorem omegaSplitBranchBaseFamilies_exists
    (w : OmegaNode TreeN.zero) (vs : List (OmegaNode TreeN.zero))
    (g : OmegaNode TreeN.zero → QStar)
    (hSub : ∀ key, InL key (omegaBranchKeys w vs) →
      ∀ data : OmegaNode TreeN.zero → QStar,
        ∃ U E, OmegaFiniteFreeResponse
          (w :: omegaBranchGroup w key vs) data U E) :
    ∃ (U0 : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
      (E0 : OmegaBranchKey → QStar)
      (U1 : OmegaBranchKey → OmegaNode TreeN.zero → QStar)
      (E1 : OmegaBranchKey → QStar),
      (∀ key, InL key (omegaBranchKeys w vs) →
        OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
          (omegaSplitZeroData w g) (U0 key) (E0 key)) ∧
      (∀ key, InL key (omegaBranchKeys w vs) →
        OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
          (omegaSplitUnitData w) (U1 key) (E1 key)) := by
  have h0 : ∀ key, InL key (omegaBranchKeys w vs) →
      ∃ U E, OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
        (omegaSplitZeroData w g) U E := by
    intro key hk
    exact hSub key hk (omegaSplitZeroData w g)
  obtain ⟨U0, E0, hU0⟩ := omegaFiniteWitnessFunctions
    (omegaBranchKeys w vs)
    (fun key U E => OmegaFiniteFreeResponse
      (w :: omegaBranchGroup w key vs) (omegaSplitZeroData w g) U E)
    (fun _ => (𝟘 : QStar)) 𝟘 h0
  have h1 : ∀ key, InL key (omegaBranchKeys w vs) →
      ∃ U E, OmegaFiniteFreeResponse (w :: omegaBranchGroup w key vs)
        (omegaSplitUnitData w) U E := by
    intro key hk
    exact hSub key hk (omegaSplitUnitData w)
  obtain ⟨U1, E1, hU1⟩ := omegaFiniteWitnessFunctions
    (omegaBranchKeys w vs)
    (fun key U E => OmegaFiniteFreeResponse
      (w :: omegaBranchGroup w key vs) (omegaSplitUnitData w) U E)
    (fun _ => (𝟘 : QStar)) 𝟘 h1
  exact ⟨U0, E0, U1, E1, hU0, hU1⟩

end Rootless
end LocalStar
