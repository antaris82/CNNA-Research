import Rootless_Global.G203SiblingBalancedDual
import Rootless_Global.G219InfiniteSiblingPinning
import TreeAnalysis.DyadicPrecision

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

def omegaFlatChildProfile (k c : TreeN) : QStar :=
  if memB c (omegaChildPrefix (twoPow k)) then eps k else 𝟘

def omegaCompensatedChildProfile (k c : TreeN) : QStar :=
  pt TreeN.zero c + -omegaFlatChildProfile k c

theorem omegaChildPrefix_succ_zero : ∀ n : TreeN,
    InL TreeN.zero (omegaChildPrefix (TreeN.succ n))
  | [] => Or.inl rfl
  | c :: n => by
    apply Or.inr
    exact omegaChildPrefix_succ_zero n

theorem omegaDyadicChildPrefix_zero (k : TreeN) :
    InL TreeN.zero (omegaChildPrefix (twoPow k)) := by
  cases h : twoPow k with
  | nil =>
    have hp := twoPow_pos k
    rw [h] at hp
    exact False.elim (TreeN.lt_irrefl _ hp)
  | cons c n =>
    rw [UnaryPath.cons_eq_extend c n]
    exact omegaChildPrefix_succ_zero n

theorem omegaFlatChildProfile_inside (k c : TreeN)
    (hc : InL c (omegaChildPrefix (twoPow k))) :
    omegaFlatChildProfile k c = eps k := by
  unfold omegaFlatChildProfile
  rw [memB_true hc]
  rfl

theorem omegaFlatChildProfile_outside (k c : TreeN)
    (hc : ¬ InL c (omegaChildPrefix (twoPow k))) :
    omegaFlatChildProfile k c = 𝟘 := by
  unfold omegaFlatChildProfile
  rw [memB_false hc]
  rfl

theorem omegaFlatChildProfile_sum (k : TreeN) :
    sumL (omegaChildPrefix (twoPow k)) (omegaFlatChildProfile k) = 𝟙 := by
  have h : sumL (omegaChildPrefix (twoPow k)) (omegaFlatChildProfile k) =
      sumL (omegaChildPrefix (twoPow k)) (fun _ => (eps k : QStar)) := by
    apply sumL_congr
    intro c hc
    exact omegaFlatChildProfile_inside k c hc
  rw [h, omegaFiniteSumConstant, omegaChildPrefix_count, natCast_twoPow_mul_eps]

theorem omegaFlatChildProfile_square (k : TreeN) :
    sumL (omegaChildPrefix (twoPow k))
      (fun c => omegaFlatChildProfile k c * omegaFlatChildProfile k c) = eps k := by
  have h : sumL (omegaChildPrefix (twoPow k))
      (fun c => omegaFlatChildProfile k c * omegaFlatChildProfile k c) =
      sumL (omegaChildPrefix (twoPow k)) (fun _ => (eps k : QStar) * (eps k : QStar)) := by
    apply sumL_congr
    intro c hc
    rw [omegaFlatChildProfile_inside k c hc]
  rw [h, omegaFiniteSumConstant, omegaChildPrefix_count,
    ← mul_assoc, natCast_twoPow_mul_eps, one_mul]

theorem omegaChildUnitProfile_sum (k : TreeN) :
    sumL (omegaChildPrefix (twoPow k)) (pt TreeN.zero) = 𝟙 := by
  have h := sumL_pt_mem (omegaChildPrefix_nodup (twoPow k))
    (omegaDyadicChildPrefix_zero k) (fun _ => (𝟙 : QStar))
  have hh : (fun c => pt TreeN.zero c * (𝟙 : QStar)) = pt TreeN.zero := by
    funext c
    rw [mul_one]
  rw [hh] at h
  exact h

theorem omegaCompensatedChildProfile_sum (k : TreeN) :
    sumL (omegaChildPrefix (twoPow k)) (omegaCompensatedChildProfile k) = 𝟘 := by
  change sumL (omegaChildPrefix (twoPow k))
    (fun c => pt TreeN.zero c + -omegaFlatChildProfile k c) = 𝟘
  rw [sumL_sub, omegaChildUnitProfile_sum, omegaFlatChildProfile_sum, add_neg_cancel]

theorem omegaCompensatedChildProfile_error (k c : TreeN) :
    omegaCompensatedChildProfile k c + -pt TreeN.zero c =
      -omegaFlatChildProfile k c := by
  unfold omegaCompensatedChildProfile
  rw [add_comm (pt TreeN.zero c) (-omegaFlatChildProfile k c),
    add_assoc, add_neg_cancel, add_zero]

theorem omegaCompensatedChildProfile_error_square (k : TreeN) :
    sumL (omegaChildPrefix (twoPow k))
      (fun c => (omegaCompensatedChildProfile k c + -pt TreeN.zero c) *
        (omegaCompensatedChildProfile k c + -pt TreeN.zero c)) = eps k := by
  have hh : sumL (omegaChildPrefix (twoPow k))
      (fun c => (omegaCompensatedChildProfile k c + -pt TreeN.zero c) *
        (omegaCompensatedChildProfile k c + -pt TreeN.zero c)) =
      sumL (omegaChildPrefix (twoPow k))
        (fun c => omegaFlatChildProfile k c * omegaFlatChildProfile k c) := by
    apply sumL_congr
    intro c _
    rw [omegaCompensatedChildProfile_error, neg_mul_neg]
  rw [hh, omegaFlatChildProfile_square]

theorem omegaCompensatedChildProfile_error_bound
    (k : TreeN) (cs : List TreeN) (hcs : NodupL cs) :
    sumL cs (fun c => (omegaCompensatedChildProfile k c + -pt TreeN.zero c) *
      (omegaCompensatedChildProfile k c + -pt TreeN.zero c)) ≤ eps k := by
  have hh : sumL cs (fun c => (omegaCompensatedChildProfile k c + -pt TreeN.zero c) *
      (omegaCompensatedChildProfile k c + -pt TreeN.zero c)) =
      sumL cs (fun c => omegaFlatChildProfile k c * omegaFlatChildProfile k c) := by
    apply sumL_congr
    intro c _
    rw [omegaCompensatedChildProfile_error, neg_mul_neg]
  rw [hh, ← omegaFlatChildProfile_square k]
  apply omegaSupportedSum_le (omegaChildPrefix (twoPow k)) cs
    (omegaChildPrefix_nodup (twoPow k)) hcs
    (fun c => omegaFlatChildProfile k c * omegaFlatChildProfile k c)
  · intro c
    exact LocalStar.mul_self_nonneg _
  · intro c hc
    rw [omegaFlatChildProfile_outside k c hc, zero_mul]

theorem omegaCompensatedChildProfile_support (k c : TreeN)
    (hc : ¬ InL c (omegaChildPrefix (twoPow k))) :
    omegaCompensatedChildProfile k c = 𝟘 := by
  have hcz : c ≠ TreeN.zero := by
    intro h
    subst c
    exact hc (omegaDyadicChildPrefix_zero k)
  unfold omegaCompensatedChildProfile
  rw [pt_ne hcz, omegaFlatChildProfile_outside k c hc, neg_zero, add_zero]

theorem omegaCompensatedChildProfile_globalResponse
    (v : OmegaNode TreeN.zero) (k : TreeN) :
    ∃ U E, OmegaFiniteFreeResponse
        (omegaSiblingTerminals v (omegaChildPrefix (twoPow k)))
        (omegaSiblingCurrentSource (omegaCompensatedChildProfile k)) U E ∧
      (∀ c, InL c (omegaChildPrefix (twoPow k)) →
        omegaOutFlux TreeN.zero v U c = omegaCompensatedChildProfile k c) ∧
      (∀ c, ¬ InL c (omegaChildPrefix (twoPow k)) →
        omegaOutFlux TreeN.zero v U c = 𝟘) ∧
      E = sumL (omegaChildPrefix (twoPow k))
        (fun c => omegaCompensatedChildProfile k c * omegaCompensatedChildProfile k c) := by
  exact omegaSiblingBalancedCurrent_global_response v (omegaChildPrefix (twoPow k))
    (omegaChildPrefix_nodup (twoPow k)) ⟨TreeN.zero, omegaDyadicChildPrefix_zero k⟩
    (omegaCompensatedChildProfile k) (omegaCompensatedChildProfile_sum k)

theorem omegaCompensatedChildProfile_arbitrarily_close
    (δ : QStar) (hδ : 𝟘 < δ) :
    ∃ k : TreeN, ∀ cs : List TreeN, NodupL cs →
      sumL cs (fun c => (omegaCompensatedChildProfile k c + -pt TreeN.zero c) *
        (omegaCompensatedChildProfile k c + -pt TreeN.zero c)) < δ := by
  refine ⟨epsIndex δ, ?_⟩
  intro cs hcs
  exact TOField.lt_of_le_of_lt (omegaCompensatedChildProfile_error_bound (epsIndex δ) cs hcs)
    (eps_epsIndex_lt hδ)

end Rootless
end LocalStar
