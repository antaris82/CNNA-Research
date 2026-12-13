import Rootless_Global.G450HarmonicLiftCoherence

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

open Energy FTree Ground

def omegaHaarLevelMultiplier {q : TreeN} (s : TreeN → QStar) (p : FinPot q) : FinPot q where
  fn := fun w => s (Word.depth w) * p.fn w
  supp := p.supp
  vanish := fun w hw => by rw [p.vanish w hw, mul_zero]

theorem omegaHaarLevelMultiplier_congr {q : TreeN} (s : TreeN → QStar) {p r : FinPot q}
    (h : FinPot.Eqv p r) : FinPot.Eqv (omegaHaarLevelMultiplier s p) (omegaHaarLevelMultiplier s r) :=
  fun w => congrArg (fun a : QStar => s (Word.depth w) * a) (h w)

theorem omegaHaarLevelMultiplier_add {q : TreeN} (s : TreeN → QStar) (p r : FinPot q) :
    FinPot.Eqv (omegaHaarLevelMultiplier s (p.add r))
      ((omegaHaarLevelMultiplier s p).add (omegaHaarLevelMultiplier s r)) :=
  fun _ => left_distrib _ _ _

theorem omegaHaarLevelMultiplier_sub {q : TreeN} (s : TreeN → QStar) (p r : FinPot q) :
    FinPot.Eqv (omegaHaarLevelMultiplier s (p.sub r))
      ((omegaHaarLevelMultiplier s p).sub (omegaHaarLevelMultiplier s r)) := by
  intro w
  change s (Word.depth w) * (p.fn w + -r.fn w) =
    s (Word.depth w) * p.fn w + -(s (Word.depth w) * r.fn w)
  rw [left_distrib, mul_neg]

theorem omegaHaarLevelMultiplier_balanced {q : TreeN} (s : TreeN → QStar) (p : FinPot q)
    (h : OmegaHaarFiniteBalanced p) : OmegaHaarFiniteBalanced (omegaHaarLevelMultiplier s p) := by
  intro n
  funext u
  have hu := congrFun (h n) u
  have hg := congrFun (omegaCylinderLevelMean_restrict q n p.fn) u
  have hz : omegaCylinderMean q p.fn u.val = 𝟘 := hg.symm.trans hu
  have hh := congrFun (omegaCylinderLevelMean_restrict q n (omegaHaarLevelMultiplier s p).fn) u
  refine hh.trans ?_
  change omegaCylinderMean q (omegaHaarLevelMultiplier s p).fn u.val = 𝟘
  unfold omegaCylinderMean
  have he : FinSum.sumC q (fun c => (omegaHaarLevelMultiplier s p).fn (c::u.val)) =
      s (TreeN.succ (Word.depth u.val)) * FinSum.sumC q (fun c => p.fn (c::u.val)) := by
    exact FinSum.sumC_mul_left q (s (TreeN.succ (Word.depth u.val))) (fun c => p.fn (c::u.val))
  rw [he, mul_left_comm (inv (natCast q)) (s (TreeN.succ (Word.depth u.val)))]
  change s (TreeN.succ (Word.depth u.val)) * omegaCylinderMean q p.fn u.val = 𝟘
  rw [hz, mul_zero]

theorem omegaHaarLevelMultiplier_symmetric {q : TreeN} (s : TreeN → QStar) (p r : FinPot q) :
    omegaHaarWeightedPair (omegaHaarLevelMultiplier s p) r =
      omegaHaarWeightedPair p (omegaHaarLevelMultiplier s r) := by
  have h : VanishFrom (omegaHaarLevelMultiplier s p).fn (TreeN.succ p.dep) := by
    intro w hw
    change s (Word.depth w) * p.fn w = 𝟘
    rw [p.vanishFrom w hw, mul_zero]
  rw [omegaHaarWeightedPair_on _ r h, omegaHaarWeightedPair_on p _ p.vanishFrom]
  apply sumL_congr
  intro w _
  change (omegaSectorCylinderWeight q (Word.depth w) * (s (Word.depth w) * p.fn w)) * r.fn w =
    (omegaSectorCylinderWeight q (Word.depth w) * p.fn w) * (s (Word.depth w) * r.fn w)
  rw [mul_comm (s (Word.depth w)) (p.fn w),
    ← mul_assoc (omegaSectorCylinderWeight q (Word.depth w)) (p.fn w) (s (Word.depth w)),
    mul_assoc (omegaSectorCylinderWeight q (Word.depth w) * p.fn w) (s (Word.depth w)) (r.fn w)]

theorem omegaHaarLevelMultiplier_sq_le {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙) (p : FinPot q) :
    (omegaHaarWeightedForm q hq).sq (omegaHaarLevelMultiplier s p) ≤ (omegaHaarWeightedForm q hq).sq p := by
  change omegaHaarWeightedPair (omegaHaarLevelMultiplier s p) (omegaHaarLevelMultiplier s p) ≤ omegaHaarWeightedPair p p
  have hv : VanishFrom (omegaHaarLevelMultiplier s p).fn (TreeN.succ p.dep) := by
    intro w hw
    change s (Word.depth w) * p.fn w = 𝟘
    rw [p.vanishFrom w hw,mul_zero]
  rw [omegaHaarWeightedPair_on _ _ hv, omegaHaarWeightedPair_on p p p.vanishFrom]
  apply sumL_le
  intro w _
  let a := s (Word.depth w)
  let t := p.fn w
  let W := omegaSectorCylinderWeight q (Word.depth w)
  change (W * (a*t)) * (a*t) ≤ (W*t)*t
  have he : (a*t)*(a*t) = (a*a)*(t*t) := mul_mul_mul_comm a t a t
  rw [mul_assoc W (a*t) (a*t), he, mul_assoc W t t]
  apply mul_le_mul_of_nonneg_left (omegaSectorCylinderWeight_nonneg q hq _)
  have h := mul_le_mul_of_nonneg_right (mul_self_nonneg t) (hs (Word.depth w))
  change (a*a)*(t*t) ≤ 𝟙*(t*t) at h
  rw [one_mul] at h
  exact h

def omegaHaarLevelMultiplierMC {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙)
    (X : MC (omegaHaarWeightedForm q hq)) : MC (omegaHaarWeightedForm q hq) where
  seq := fun n => omegaHaarLevelMultiplier s (X.seq n)
  mod := X.mod
  cauchy := fun k i j hi hj => by
    change (omegaHaarWeightedForm q hq).sq ((omegaHaarLevelMultiplier s (X.seq i)).sub (omegaHaarLevelMultiplier s (X.seq j))) ≤ _
    rw [(omegaHaarWeightedForm q hq).sq_congr (omegaHaarLevelMultiplier_sub s (X.seq i) (X.seq j)).symm]
    exact le_trans (omegaHaarLevelMultiplier_sq_le hq s hs _) (X.cauchy k i j hi hj)

theorem omegaHaarLevelMultiplierMC_resp {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙)
    {X Y : MC (omegaHaarWeightedForm q hq)} (h : MRel _ X Y) :
    MRel _ (omegaHaarLevelMultiplierMC hq s hs X) (omegaHaarLevelMultiplierMC hq s hs Y) := by
  intro k
  obtain ⟨N,hN⟩ := h k
  refine ⟨N,fun n hn => ?_⟩
  change (omegaHaarWeightedForm q hq).sq ((omegaHaarLevelMultiplier s (X.seq n)).sub (omegaHaarLevelMultiplier s (Y.seq n))) ≤ _
  rw [(omegaHaarWeightedForm q hq).sq_congr (omegaHaarLevelMultiplier_sub s (X.seq n) (Y.seq n)).symm]
  exact le_trans (omegaHaarLevelMultiplier_sq_le hq s hs _) (hN n hn)

def omegaHaarCompletedMultiplier {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙) : OmegaHaarCompletion q hq → OmegaHaarCompletion q hq :=
  Quotient.lift (fun X => cls (omegaHaarLevelMultiplierMC hq s hs X))
    (fun _ _ h => (cls_eq_iff _ _).mpr (omegaHaarLevelMultiplierMC_resp hq s hs h))

theorem omegaHaarCompletedMultiplier_embed {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙) (p : FinPot q) :
    omegaHaarCompletedMultiplier hq s hs (Energy.embed (omegaHaarWeightedForm q hq) p) =
      Energy.embed (omegaHaarWeightedForm q hq) (omegaHaarLevelMultiplier s p) := by
  apply (cls_eq_iff _ _).mpr
  intro k
  refine ⟨TreeN.zero,fun n _ => ?_⟩
  change (omegaHaarWeightedForm q hq).sq ((omegaHaarLevelMultiplier s p).sub (omegaHaarLevelMultiplier s p)) ≤ _
  rw [(omegaHaarWeightedForm q hq).sq_sub_self]
  exact epsq_nonneg k

theorem omegaHaarCompletedMultiplier_balanced {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙) (x : OmegaHaarCompletion q hq)
    (hx : OmegaHaarTrackedBoundary q hq x) : OmegaHaarTrackedBoundary q hq (omegaHaarCompletedMultiplier hq s hs x) := by
  obtain ⟨X,hX,hB⟩ := (omegaHaarTrackedBoundary_iff_balanced q hq x).mp hx
  apply (omegaHaarTrackedBoundary_iff_balanced q hq _).mpr
  refine ⟨omegaHaarLevelMultiplierMC hq s hs X,?_,fun n => omegaHaarLevelMultiplier_balanced s (X.seq n) (hB n)⟩
  rw [← hX]
  rfl

theorem omegaHaarCompletedMultiplier_symmetric {q : TreeN} (hq : (𝟘 : QStar) < natCast q)
    (s : TreeN → QStar) (hs : ∀ n, s n * s n ≤ 𝟙) (x y : OmegaHaarCompletion q hq) :
    cpair (omegaHaarCompletedMultiplier hq s hs x) y = cpair x (omegaHaarCompletedMultiplier hq s hs y) := by
  induction x using Quotient.ind with
  | _ X =>
    induction y using Quotient.ind with
    | _ Y =>
      change TreeR.mkR (MC.pairCSeq (omegaHaarLevelMultiplierMC hq s hs X) Y) =
        TreeR.mkR (MC.pairCSeq X (omegaHaarLevelMultiplierMC hq s hs Y))
      apply TreeR.mkR_sound
      apply TOField.seqEquiv_of_eq
      intro n
      exact omegaHaarLevelMultiplier_symmetric s (X.seq n) (Y.seq n)

end Rootless
end LocalStar
