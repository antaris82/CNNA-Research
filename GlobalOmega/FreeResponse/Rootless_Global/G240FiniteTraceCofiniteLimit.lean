import Rootless_Global.G239FiniteExtraMeanBalance
import Rootless_Global.G230CofiniteSiblingPinning

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

/-! # G240 — Finite child-layer traces converge to the cofinite full layer

For a cofinitely constant child datum (`a` on the finite exception list
`cs`, `m` on every other child) the globally pinned minimiser of G233 is
`U_full = omegaSiblingFinitePotential v cs a m`.  Observing `cs` together
with `N` further children gives a nested chain of finite terminal sets.
The actual finite free responses to the trace of `U_full` on this chain
converge to `U_full` in primitive energy, with an explicit rational
modulus built from `archBound`.  No LPO, no supplied modulus. -/

theorem omegaEdgeDrop_sub
    (U V : OmegaNode TreeN.zero → QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero (fun x => U x + -V x) e =
      omegaEdgeDrop TreeN.zero U e + -omegaEdgeDrop TreeN.zero V e := by
  change (U e.1 + -V e.1) +
      -(U (omegaStep TreeN.zero e.1 e.2) + -V (omegaStep TreeN.zero e.1 e.2)) =
    (U e.1 + -U (omegaStep TreeN.zero e.1 e.2)) +
      -(V e.1 + -V (omegaStep TreeN.zero e.1 e.2))
  rw [neg_add, neg_add, neg_neg]
  exact add_add_add_comm _ _ _ _

/-- Edge drops of the trace error: on every primitive edge the difference
    between a star response with centre `z` over `T ⊇ cs` and the cofinite
    minimiser equals the drop of the pure centre shift `z - m`. -/
theorem omegaStarTraceError_drop
    (v : OmegaNode TreeN.zero) (cs T : List TreeN) (hT : NodupL T)
    (hsub : ∀ c, InL c cs → InL c T)
    (a : TreeN → QStar) (m z : QStar)
    (e : OmegaOrientedEdge TreeN.zero) :
    omegaEdgeDrop TreeN.zero
      (fun x =>
        omegaSiblingFinitePotential v T
          (fun c => omegaSiblingFinitePotential v cs a m
            (omegaStep TreeN.zero v c)) z x +
        -omegaSiblingFinitePotential v cs a m x) e =
    omegaEdgeDrop TreeN.zero
      (omegaSiblingFinitePotential v T (fun _ => 𝟘) (z + -m)) e := by
  rw [omegaEdgeDrop_sub]
  haveI : Decidable (InL e (omegaSiblingEdges v T)) :=
    decidable_of_iff _ (memB_iff e (omegaSiblingEdges v T))
  by_cases he : InL e (omegaSiblingEdges v T)
  · obtain ⟨c, hc, hEq⟩ := inL_mapL_inv he
    rw [hEq, omegaSiblingFinitePotential_drop v T hT _ z c hc,
      omegaSiblingFinitePotential_drop v T hT (fun _ => 𝟘) (z + -m) c hc]
    change -(omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c) + -z) +
        -(omegaSiblingFinitePotential v cs a m v +
          -omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c)) =
      -(𝟘 + -(z + -m))
    rw [omegaSiblingFinitePotential_parent, zero_add, neg_neg,
      CRing.neg_sub' z]
    exact CRing.sub_sub_sub_cancel z m _
  · have he' : ¬ InL e (omegaSiblingEdges v cs) := by
      intro h
      obtain ⟨c, hc, hEq⟩ := inL_mapL_inv h
      apply he
      rw [hEq]
      exact inL_mapL (fun c => (v, c)) (hsub c hc)
    rw [omegaSiblingFinitePotential_noExterior v T _ z e he,
      omegaSiblingFinitePotential_noExterior v T (fun _ => 𝟘) (z + -m) e he,
      omegaSiblingFinitePotential_noExterior v cs a m e he',
      neg_zero, add_zero]

private theorem omegaStarShift_sum (T : List TreeN) (d : QStar) :
    sumL T (fun _ : TreeN => (d + -(𝟘 : QStar)) * (d + -𝟘)) =
      natCast (countL T) * (d * d) := by
  rw [neg_zero, add_zero]
  exact omegaFiniteSumConstant T (d * d)

/-- Global energy bound of the trace error. -/
theorem omegaStarTraceError_energyBound
    (v : OmegaNode TreeN.zero) (cs T : List TreeN) (hT : NodupL T)
    (hsub : ∀ c, InL c cs → InL c T)
    (a : TreeN → QStar) (m z : QStar) :
    omegaEnergyBound TreeN.zero
      (fun x =>
        omegaSiblingFinitePotential v T
          (fun c => omegaSiblingFinitePotential v cs a m
            (omegaStep TreeN.zero v c)) z x +
        -omegaSiblingFinitePotential v cs a m x)
      (natCast (countL T) * ((z + -m) * (z + -m))) := by
  intro F hF
  have hEq : omegaEnergyOn TreeN.zero
      (fun x =>
        omegaSiblingFinitePotential v T
          (fun c => omegaSiblingFinitePotential v cs a m
            (omegaStep TreeN.zero v c)) z x +
        -omegaSiblingFinitePotential v cs a m x) F =
      omegaEnergyOn TreeN.zero
        (omegaSiblingFinitePotential v T (fun _ => 𝟘) (z + -m)) F := by
    unfold omegaEnergyOn
    apply sumL_congr
    intro e _
    unfold omegaEdgeCost
    rw [omegaStarTraceError_drop v cs T hT hsub a m z e]
  rw [hEq]
  have hb := omegaSiblingFinitePotential_energyBound v T hT
    (fun _ => 𝟘) (z + -m) F hF
  rw [omegaStarShift_sum T (z + -m)] at hb
  exact hb

/-- The error energy is attained exactly on the observed star edges. -/
theorem omegaStarTraceError_energy_exact
    (v : OmegaNode TreeN.zero) (cs T : List TreeN) (hT : NodupL T)
    (hsub : ∀ c, InL c cs → InL c T)
    (a : TreeN → QStar) (m z : QStar) :
    omegaEnergyOn TreeN.zero
      (fun x =>
        omegaSiblingFinitePotential v T
          (fun c => omegaSiblingFinitePotential v cs a m
            (omegaStep TreeN.zero v c)) z x +
        -omegaSiblingFinitePotential v cs a m x)
      (omegaSiblingEdges v T) =
    natCast (countL T) * ((z + -m) * (z + -m)) := by
  have hEq : omegaEnergyOn TreeN.zero
      (fun x =>
        omegaSiblingFinitePotential v T
          (fun c => omegaSiblingFinitePotential v cs a m
            (omegaStep TreeN.zero v c)) z x +
        -omegaSiblingFinitePotential v cs a m x) (omegaSiblingEdges v T) =
      omegaEnergyOn TreeN.zero
        (omegaSiblingFinitePotential v T (fun _ => 𝟘) (z + -m))
        (omegaSiblingEdges v T) := by
    unfold omegaEnergyOn
    apply sumL_congr
    intro e _
    unfold omegaEdgeCost
    rw [omegaStarTraceError_drop v cs T hT hsub a m z e]
  rw [hEq, omegaSiblingFinitePotential_energyOn v T hT (fun _ => 𝟘) (z + -m),
    omegaStarShift_sum T (z + -m)]

/-! ## The explicit nested chain of observed children -/

/-- The exception list together with `N` further fresh children. -/
def omegaStarObservedChildren (cs : List TreeN) (N : TreeN) : List TreeN :=
  appL cs (omegaFreshChildFamily cs N)

theorem omegaStarObservedChildren_nodup (cs : List TreeN) (hcs : NodupL cs)
    (N : TreeN) : NodupL (omegaStarObservedChildren cs N) :=
  nodup_appL_of_disj cs (omegaFreshChildFamily cs N) hcs
    (omegaFreshChildFamily_nodup cs N)
    (fun c hc hd => omegaFreshChildFamily_disjoint cs N c hd hc)

theorem omegaStarObservedChildren_base (cs : List TreeN) (N : TreeN)
    (c : TreeN) (hc : InL c cs) : InL c (omegaStarObservedChildren cs N) :=
  inL_appL_left (omegaFreshChildFamily cs N) hc

theorem omegaStarObservedChildren_count (cs : List TreeN) (N : TreeN) :
    (natCast (countL (omegaStarObservedChildren cs N)) : QStar) =
      natCast (countL cs) + natCast N := by
  unfold omegaStarObservedChildren
  rw [omegaListCount_appL, TOField.natCast_add, omegaFreshChildFamily_count]

theorem omegaFreshChildFamily_mono (cs : List TreeN) :
    ∀ (M N : TreeN), TreeN.PathLE N M →
      ∀ k, InL k (omegaFreshChildFamily cs N) →
        InL k (omegaFreshChildFamily cs M)
  | [], N, h, k, hk => by
      cases h
      exact hk
  | c :: M, N, h, k, hk => by
      cases TreeN.eq_or_lt_of_le h with
      | inl e =>
          rw [e] at hk
          exact hk
      | inr hl =>
          rw [UnaryPath.cons_eq_extend c M] at hl
          exact Or.inr (omegaFreshChildFamily_mono cs M N
            (TreeN.le_of_lt_succ hl) k hk)

/-- The observed child sets are nested in `N`. -/
theorem omegaStarObservedChildren_nested (cs : List TreeN)
    (N M : TreeN) (h : TreeN.PathLE N M) (k : TreeN)
    (hk : InL k (omegaStarObservedChildren cs N)) :
    InL k (omegaStarObservedChildren cs M) := by
  cases inL_appL_cases cs (omegaFreshChildFamily cs N) hk with
  | inl hc => exact inL_appL_left _ hc
  | inr hd => exact inL_appL_right _ (omegaFreshChildFamily_mono cs M N h k hd)

/-! ## Centre shift and closed error -/

/-- Count-weighted centre shift: `(k+N)(c_N - m) = k(ā - m)`. -/
theorem omegaStarObserved_center_shift
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (a : TreeN → QStar) (m : QStar) (N : TreeN) :
    natCast (countL (omegaStarObservedChildren cs N)) *
        (omegaSiblingMean v (omegaStarObservedChildren cs N)
          (omegaSiblingFinitePotential v cs a m) + -m) =
      natCast (countL cs) * (omegaFiniteMean cs a + -m) := by
  have hm : ∀ d, InL d (omegaFreshChildFamily cs N) →
      omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v d) = m :=
    fun d hd => omegaSiblingFinitePotential_other_child v cs a m d
      (omegaFreshChildFamily_disjoint cs N d hd)
  have hmean : omegaFiniteMean cs
      (fun c => omegaSiblingFinitePotential v cs a m
        (omegaStep TreeN.zero v c)) = omegaFiniteMean cs a := by
    unfold omegaFiniteMean
    have hs : sumL cs (fun c => omegaSiblingFinitePotential v cs a m
        (omegaStep TreeN.zero v c)) = sumL cs a := by
      apply sumL_congr
      intro c hc
      exact omegaSiblingFinitePotential_leaf v cs hcs a m c hc
    rw [hs]
  have hbal := omegaFiniteConstantExtras_weighted_balance cs
    (omegaFreshChildFamily cs N) hne
    (fun c => omegaSiblingFinitePotential v cs a m (omegaStep TreeN.zero v c))
    m hm
  rw [hmean, omegaFreshChildFamily_count] at hbal
  rw [omegaStarObservedChildren_count]
  let k : QStar := natCast (countL cs)
  let n : QStar := natCast N
  let z : QStar := omegaSiblingMean v (omegaStarObservedChildren cs N)
    (omegaSiblingFinitePotential v cs a m)
  let b : QStar := omegaFiniteMean cs a
  have hbal' : k * (z + -b) + n * (z + -m) = 𝟘 := hbal
  change (k + n) * (z + -m) = k * (b + -m)
  have hsplit : z + -m = (z + -b) + (b + -m) := by
    rw [← add_assoc, LocalStar.sub_add_cancel' z b]
  calc
    (k + n) * (z + -m) = k * (z + -m) + n * (z + -m) := right_distrib k n _
    _ = (k * (z + -b) + k * (b + -m)) + n * (z + -m) := by
          rw [← left_distrib, ← hsplit]
    _ = k * (b + -m) + (k * (z + -b) + n * (z + -m)) := by
          rw [add_comm (k * (z + -b)) (k * (b + -m)), add_assoc]
    _ = k * (b + -m) := by rw [hbal', add_zero]

/-- **Explicit modulus.** For every positive rational tolerance the trace
    error energy of the finite free response is below it from an explicit
    stage on.  The stage is `archBound` of the rational input data. -/
theorem omegaStarObserved_error_modulus
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (a : TreeN → QStar) (m δ : QStar)
    (hδ : 𝟘 < δ) :
    ∃ N0 : TreeN, ∀ N, TreeN.PathLE N0 N →
      natCast (countL (omegaStarObservedChildren cs N)) *
        ((omegaSiblingMean v (omegaStarObservedChildren cs N)
            (omegaSiblingFinitePotential v cs a m) + -m) *
         (omegaSiblingMean v (omegaStarObservedChildren cs N)
            (omegaSiblingFinitePotential v cs a m) + -m)) ≤ δ := by
  let q : QStar := natCast (countL cs) * (omegaFiniteMean cs a + -m)
  refine ⟨archBound (q * q * inv δ), ?_⟩
  intro N hN
  let t : QStar := natCast (countL (omegaStarObservedChildren cs N))
  let s : QStar := omegaSiblingMean v (omegaStarObservedChildren cs N)
    (omegaSiblingFinitePotential v cs a m) + -m
  change t * (s * s) ≤ δ
  have hts : t * s = q := omegaStarObserved_center_shift v cs hcs hne a m N
  have hneT : ∃ c, InL c (omegaStarObservedChildren cs N) := by
    obtain ⟨c, hc⟩ := hne
    exact ⟨c, omegaStarObservedChildren_base cs N c hc⟩
  have htpos : 𝟘 < t := omegaFiniteCountPositive _ hneT
  have htne : t ≠ 𝟘 := (TOField.ne_of_lt htpos).symm
  have hδne : δ ≠ 𝟘 := (TOField.ne_of_lt hδ).symm
  -- t * (t * (s*s)) = q*q
  have hsq : t * (t * (s * s)) = q * q := by
    rw [← mul_assoc, ← hts]
    exact mul_mul_mul_comm t t s s
  -- q*q*inv δ ≤ t
  have hNt : (natCast N : QStar) ≤ t := by
    change (natCast N : QStar) ≤
      natCast (countL (omegaStarObservedChildren cs N))
    rw [omegaStarObservedChildren_count, add_comm]
    exact TOField.le_add_of_nonneg_right (TOField.natCast_nonneg (countL cs))
  have hA : q * q * inv δ ≤ t :=
    TOField.le_trans (TOField.le_archBound (q * q * inv δ))
      (TOField.le_trans (TOField.natCast_le hN) hNt)
  -- q*q ≤ δ*t
  have hqq : q * q ≤ δ * t := by
    have h := TOField.mul_le_mul_of_nonneg_left (TOField.le_of_lt hδ) hA
    rw [mul_left_comm δ (q * q) (inv δ), LocalStar.mul_inv_self hδne,
      mul_one] at h
    exact h
  -- t*(s*s) = inv t * (q*q) ≤ inv t * (δ*t) = δ
  have h1 := TOField.mul_le_mul_of_nonneg_left
    (TOField.le_of_lt (TOField.inv_pos htpos)) hqq
  rw [← hsq, ← mul_assoc (inv t) t, LocalStar.inv_mul_self htne, one_mul,
    mul_left_comm (inv t) δ t, LocalStar.inv_mul_self htne, mul_one] at h1
  exact h1

private theorem omegaNonemptyCount_one_le {α : Type} (L : List α)
    (hne : ∃ c, InL c L) : (𝟙 : QStar) ≤ natCast (countL L) := by
  cases L with
  | nil =>
      obtain ⟨c, hc⟩ := hne
      exact hc.elim
  | cons x xs =>
      change (𝟙 : QStar) ≤ natCast (UnitChild.only :: countL xs)
      rw [natCast_cons]
      exact TOField.le_add_of_nonneg_right (TOField.natCast_nonneg (countL xs))

/-- **The floating centre converges to the reference value.**  With the
    same explicit stage, the squared distance between the free finite
    centre `c_N` and `m` is at most `δ`. -/
theorem omegaStarObserved_center_converges
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (a : TreeN → QStar) (m δ : QStar)
    (hδ : 𝟘 < δ) :
    ∃ N0 : TreeN, ∀ N, TreeN.PathLE N0 N →
      (omegaSiblingMean v (omegaStarObservedChildren cs N)
          (omegaSiblingFinitePotential v cs a m) + -m) *
      (omegaSiblingMean v (omegaStarObservedChildren cs N)
          (omegaSiblingFinitePotential v cs a m) + -m) ≤ δ := by
  obtain ⟨N0, hN0⟩ := omegaStarObserved_error_modulus v cs hcs hne a m δ hδ
  refine ⟨N0, ?_⟩
  intro N hN
  have hneT : ∃ c, InL c (omegaStarObservedChildren cs N) := by
    obtain ⟨c, hc⟩ := hne
    exact ⟨c, omegaStarObservedChildren_base cs N c hc⟩
  have h1 := TOField.mul_le_mul_of_nonneg_right
    (LocalStar.mul_self_nonneg
      (omegaSiblingMean v (omegaStarObservedChildren cs N)
        (omegaSiblingFinitePotential v cs a m) + -m))
    (omegaNonemptyCount_one_le (omegaStarObservedChildren cs N) hneT)
  rw [one_mul] at h1
  exact TOField.le_trans h1 (hN0 N hN)

/-- **Finite child-layer traces converge to the cofinite full layer.**
    For every positive rational `δ` there is an explicit stage `N0` such
    that for all `N ≥ N0`:
    * `omegaSiblingMeanPotential … U_full` is the actual finite free
      Ω-response for the terminals `cs ∪ {N fresh children}` with the
      boundary values of `U_full`;
    * its difference to `U_full` has primitive energy at most `δ` on every
      finite duplicate-free edge list. -/
theorem omegaStarFiniteTraces_converge_to_cofinite
    (v : OmegaNode TreeN.zero) (cs : List TreeN) (hcs : NodupL cs)
    (hne : ∃ c, InL c cs) (a : TreeN → QStar) (m δ : QStar)
    (hδ : 𝟘 < δ) :
    ∃ N0 : TreeN, ∀ N, TreeN.PathLE N0 N →
      OmegaFiniteFreeResponse
        (omegaSiblingTerminals v (omegaStarObservedChildren cs N))
        (omegaSiblingFinitePotential v cs a m)
        (omegaSiblingMeanPotential v (omegaStarObservedChildren cs N)
          (omegaSiblingFinitePotential v cs a m))
        (omegaSiblingMeanEnergy v (omegaStarObservedChildren cs N)
          (omegaSiblingFinitePotential v cs a m)) ∧
      omegaEnergyBound TreeN.zero
        (fun x =>
          omegaSiblingMeanPotential v (omegaStarObservedChildren cs N)
            (omegaSiblingFinitePotential v cs a m) x +
          -omegaSiblingFinitePotential v cs a m x) δ := by
  obtain ⟨N0, hN0⟩ := omegaStarObserved_error_modulus v cs hcs hne a m δ hδ
  refine ⟨N0, ?_⟩
  intro N hN
  have hT := omegaStarObservedChildren_nodup cs hcs N
  have hneT : ∃ c, InL c (omegaStarObservedChildren cs N) := by
    obtain ⟨c, hc⟩ := hne
    exact ⟨c, omegaStarObservedChildren_base cs N c hc⟩
  constructor
  · exact omegaFiniteFreeResponse_finiteSiblings v
      (omegaStarObservedChildren cs N) hT hneT
      (omegaSiblingFinitePotential v cs a m)
  · intro F hF
    exact TOField.le_trans
      (omegaStarTraceError_energyBound v cs (omegaStarObservedChildren cs N)
        hT (omegaStarObservedChildren_base cs N) a m
        (omegaSiblingMean v (omegaStarObservedChildren cs N)
          (omegaSiblingFinitePotential v cs a m)) F hF)
      (hN0 N hN)

end Rootless
end LocalStar
