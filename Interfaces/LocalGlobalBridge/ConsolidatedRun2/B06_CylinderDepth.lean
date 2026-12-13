import Rootless_Global.G687HaarBoundaryUltrametric
import TreeFoundation.InfiniteRays

open CSR TField TOField

namespace LocalStar.Rootless

theorem run2B06_prefixDepth_of_ne_depth {q : TreeN} (a b : Word (Child q))
    (h : Word.depth a ≠ Word.depth b) : r165CommonPrefixDepth a b = TreeN.zero := by
  induction a generalizing b with
  | nil => rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b =>
      have hword : x :: a ≠ y :: b := fun e => h (congrArg Word.depth e)
      have htail : Word.depth a ≠ Word.depth b := fun e => h (congrArg TreeN.succ e)
      rw [r165CommonPrefixDepth_step x y a b hword]
      exact ih b htail

/-- Common-prefix depth compares tails synchronously, so two levels are at unit distance. -/
theorem run2B06_cylinderDistance_of_ne_depth {q : TreeN} (a b : Word (Child q))
    (h : Word.depth a ≠ Word.depth b) : r181CylinderDistance a b = 𝟙 := by
  have hword : a ≠ b := fun e => h (congrArg Word.depth e)
  unfold r181CylinderDistance
  rw [ite_eq_right hword, run2B06_prefixDepth_of_ne_depth a b h]
  change inv (𝟙 : QStar) = 𝟙
  exact inv_one

theorem run2B06_truncationDistance {q : TreeN} (r : Ray (Child q)) {m n : TreeN}
    (h : m ≠ n) : r181CylinderDistance (Ray.prefixAt r m) (Ray.prefixAt r n) = 𝟙 := by
  apply run2B06_cylinderDistance_of_ne_depth
  rw [Ray.depth_prefixAt, Ray.depth_prefixAt]
  exact h

theorem run2B06_cylinderBall_isolates {q : TreeN} (hq : (𝟙 : QStar) < natCast q)
    (a b : Word (Child q))
    (h : r181CylinderDistance a b < omegaSectorCylinderWeight q (Word.depth a)) : a = b := by
  by_cases e : a = b
  · exact e
  · unfold r181CylinderDistance at h
    rw [ite_eq_right e] at h
    have hl := r181CylinderWeight_antitone q _ _ hq (r181Prefix_bound a b)
    exact False.elim (lt_irrefl _ (lt_of_le_of_lt hl h))

/-- Sequential Cauchy condition for this particular QStar-valued distance. -/
def run2B06_wordMetricCauchy {q : TreeN} (s : TreeN → Word (Child q)) : Prop :=
  ∀ ε : QStar, 𝟘 < ε → ∃ N : TreeN, ∀ m n : TreeN,
    TreeN.PathLE N m → TreeN.PathLE N n → r181CylinderDistance (s m) (s n) < ε

theorem run2B06_wordMetricCauchy_iff_eventuallyConstant {q : TreeN}
    (hq : (𝟙 : QStar) < natCast q) (s : TreeN → Word (Child q)) :
    run2B06_wordMetricCauchy s ↔ ∃ N : TreeN, ∀ n : TreeN, TreeN.PathLE N n → s n = s N := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := h 𝟙 zero_lt_one
    obtain ⟨M, hM⟩ := h (omegaSectorCylinderWeight q (Word.depth (s N)))
      (omegaSectorCylinderWeight_pos q (lt_trans zero_lt_one hq) _)
    let K := TreeN.maxN N M
    have hNK : TreeN.PathLE N K := TreeN.le_maxN_left N M
    have hMK : TreeN.PathLE M K := TreeN.le_maxN_right N M
    have hdepth : Word.depth (s K) = Word.depth (s N) := by
      by_cases e : Word.depth (s K) = Word.depth (s N)
      · exact e
      · have hl := hN K N hNK (TreeN.le_refl N)
        rw [run2B06_cylinderDistance_of_ne_depth (s K) (s N) e] at hl
        exact False.elim (lt_irrefl _ hl)
    refine ⟨K, ?_⟩
    intro n hn
    apply Eq.symm
    apply run2B06_cylinderBall_isolates hq
    rw [hdepth]
    exact hM K n hMK (TreeN.le_trans hMK hn)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h
    refine ⟨N, ?_⟩
    intro m n hm hn
    have e : s m = s n := (hN m hm).trans (hN n hn).symm
    rw [(r181CylinderDistance_zero_iff (lt_trans zero_lt_one hq) _ _).mpr e]
    exact hε

end LocalStar.Rootless

#print axioms LocalStar.Rootless.run2B06_prefixDepth_of_ne_depth
#print axioms LocalStar.Rootless.run2B06_cylinderDistance_of_ne_depth
#print axioms LocalStar.Rootless.run2B06_truncationDistance
#print axioms LocalStar.Rootless.run2B06_cylinderBall_isolates
#print axioms LocalStar.Rootless.run2B06_wordMetricCauchy_iff_eventuallyConstant
