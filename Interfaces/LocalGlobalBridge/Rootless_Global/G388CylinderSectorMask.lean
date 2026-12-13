import Rootless_Global.G376CylinderHaarRefinement

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

def omegaCylinderSectorMask {q : TreeN} (p : Child q → QStar) : Word (Child q) → QStar
  | [] => 𝟙
  | c :: w => p c * omegaCylinderSectorMask p w

def omegaCylinderSectorMaskMass (s : QStar) : TreeN → QStar
  | [] => 𝟙
  | _ :: n => s * omegaCylinderSectorMaskMass s n

theorem omegaCylinderSectorMask_square {q : TreeN} (p : Child q → QStar)
    (hp : ∀ c, p c * p c = p c) (w : Word (Child q)) :
    omegaCylinderSectorMask p w * omegaCylinderSectorMask p w = omegaCylinderSectorMask p w := by
  induction w with
  | nil => change (𝟙 : QStar) * 𝟙 = 𝟙; rw [one_mul]
  | cons c w ih =>
    change (p c * omegaCylinderSectorMask p w) * (p c * omegaCylinderSectorMask p w) = _
    rw [mul_mul_mul_comm, hp c, ih]
    rfl

theorem omegaCylinderSectorMask_levelSum {q : TreeN} (p : Child q → QStar)
    (n : TreeN) : omegaWordLevelSum q n (omegaCylinderSectorMask p) =
      omegaCylinderSectorMaskMass (FinSum.sumC q p) n := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    cases a
    change FinSum.sumC q (fun c => omegaWordLevelSum q n
      (fun w => p c * omegaCylinderSectorMask p w)) =
      FinSum.sumC q p * omegaCylinderSectorMaskMass (FinSum.sumC q p) n
    have h : ∀ c, omegaWordLevelSum q n (fun w => p c * omegaCylinderSectorMask p w) =
        p c * omegaCylinderSectorMaskMass (FinSum.sumC q p) n := by
      intro c
      rw [omegaWordLevelSum_mul_left, ih]
    rw [FinSum.sumC_congr h, LocalStar.sumC_mul_right]

theorem omegaCylinderSectorMask_norm {q : TreeN} (p : Child q → QStar)
    (hp : ∀ c, p c * p c = p c) (n : TreeN) :
    omegaCylinderPair q n (omegaCylinderSectorMask p) (omegaCylinderSectorMask p) =
      omegaSectorCylinderWeight q n * omegaCylinderSectorMaskMass (FinSum.sumC q p) n := by
  unfold omegaCylinderPair
  rw [omegaWordLevelSum_congr q n _ _ (omegaCylinderSectorMask_square p hp),
    omegaCylinderSectorMask_levelSum]

theorem omegaCylinderSectorMask_restrict {a q : TreeN} (p : Child q → QStar)
    (j : Child a → Child q) (hj : ∀ c, p (j c) = 𝟙) (w : Word (Child a)) :
    omegaCylinderSectorMask p (mapL j w) = 𝟙 := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change p (j c) * omegaCylinderSectorMask p (mapL j w) = 𝟙
    rw [hj c, ih, one_mul]

theorem omegaCylinderSectorMask_restricted_norm {a q : TreeN}
    (ha : (𝟘 : QStar) < natCast a) (p : Child q → QStar)
    (j : Child a → Child q) (hj : ∀ c, p (j c) = 𝟙) (n : TreeN) :
    omegaCylinderPair a n (fun w => omegaCylinderSectorMask p (mapL j w))
      (fun w => omegaCylinderSectorMask p (mapL j w)) = 𝟙 := by
  unfold omegaCylinderPair
  have hf : (fun w => omegaCylinderSectorMask p (mapL j w) *
      omegaCylinderSectorMask p (mapL j w)) = (fun _ => (𝟙 : QStar)) := by
    funext w
    rw [omegaCylinderSectorMask_restrict p j hj, one_mul]
  rw [hf, omegaWordLevelSum_const, mul_one]
  unfold omegaSectorCylinderWeight
  exact inv_mul_self (ne_zero_of_pos (omegaCylinderLevelCount_pos a n ha))

theorem omegaCylinderSectorMaskMass_one (n : TreeN) :
    omegaCylinderSectorMaskMass (𝟙 : QStar) n = 𝟙 := by
  induction n with
  | nil => rfl
  | cons a n ih =>
    cases a
    change (𝟙 : QStar) * omegaCylinderSectorMaskMass 𝟙 n = 𝟙
    rw [one_mul, ih]

theorem omegaCylinderDelta_idempotent {q : TreeN} (j c : Child q) :
    FinSum.delta j (𝟙 : QStar) c * FinSum.delta j 𝟙 c = FinSum.delta j 𝟙 c := by
  cases Child.decEq c j with
  | isTrue h => rw [FinSum.delta_eq 𝟙 h, one_mul]
  | isFalse h => rw [FinSum.delta_ne 𝟙 h, zero_mul]

theorem omegaBinarySingleSector_norm (j : Child (TreeN.succ TreeN.one)) (n : TreeN) :
    omegaCylinderPair (TreeN.succ TreeN.one) n (omegaCylinderSectorMask (FinSum.delta j 𝟙))
      (omegaCylinderSectorMask (FinSum.delta j 𝟙)) = eps (K := QStar) n := by
  rw [omegaCylinderSectorMask_norm (FinSum.delta j 𝟙) (omegaCylinderDelta_idempotent j),
    FinSum.sumC_delta, omegaCylinderSectorMaskMass_one, mul_one]
  unfold omegaSectorCylinderWeight
  rw [omegaBinaryCylinderLevelCount]
  rfl

theorem omegaBinarySingleSector_restriction_norm (j : Child (TreeN.succ TreeN.one)) (n : TreeN) :
    omegaCylinderPair TreeN.one n (fun w => omegaCylinderSectorMask (FinSum.delta j 𝟙) (mapL (fun _ => j) w))
      (fun w => omegaCylinderSectorMask (FinSum.delta j 𝟙) (mapL (fun _ => j) w)) = 𝟙 := by
  apply omegaCylinderSectorMask_restricted_norm
  · rw [natCast_one]; exact zero_lt_one
  · intro c
    exact FinSum.delta_self j 𝟙

theorem omegaBinarySingleSector_restriction_obstruction
    (j : Child (TreeN.succ TreeN.one)) (δ : QStar) (hδ : (𝟘 : QStar) < δ) :
    ∃ n : TreeN,
      omegaCylinderPair (TreeN.succ TreeN.one) n (omegaCylinderSectorMask (FinSum.delta j 𝟙))
        (omegaCylinderSectorMask (FinSum.delta j 𝟙)) < δ ∧
      omegaCylinderPair TreeN.one n
        (fun w => omegaCylinderSectorMask (FinSum.delta j 𝟙) (mapL (fun _ => j) w))
        (fun w => omegaCylinderSectorMask (FinSum.delta j 𝟙) (mapL (fun _ => j) w)) = 𝟙 := by
  obtain ⟨n, hn⟩ := exists_eps_lt hδ
  refine ⟨n, ?_, omegaBinarySingleSector_restriction_norm j n⟩
  rw [omegaBinarySingleSector_norm]
  exact hn

end Rootless
end LocalStar
