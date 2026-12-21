import ProjectedCoefficientGrid
import ActualRegisterSeed

set_option maxHeartbeats 1500000

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.SeedPlacementGrid
open ActualRegisterProjection WordRegisterTail RegisterPrefixMask RegisterCutUpdate
open ActualRegisterSeed ActualRegisterWord SuccessorDenominatorFloor PrimitiveTailGrid SectorProjectedBoundary
open RegisterCoefficientGrid ProjectedCoefficientGrid

theorem prepend_grid {A : Type} [DecidableEq A] (v : Word A)
    (d : NamedProfile A) (m : TreeZ)
    (hp : PullGrid m d.bank) (he : EmptyGrid m d.bank)
    (D : QStar) (hk : VectorGrid D d.out) :
    PullGrid m (prependPath v d).bank ∧ EmptyGrid m (prependPath v d).bank ∧
      VectorGrid D (prependPath v d).out := by
  induction v generalizing d with
  | nil => exact ⟨hp,he,hk⟩
  | cons a v ih =>
    let e : NamedProfile A := ⟨_,delay d.bank a,Sum.elim d.out (fun _ => 𝟘)⟩
    change PullGrid m (prependPath v e).bank ∧ EmptyGrid m (prependPath v e).bank ∧
      VectorGrid D (prependPath v e).out
    exact ih e (delay_pull_grid d.bank a m hp he) (delay_empty_grid d.bank a m) (by
      intro i
      cases i with
      | inl j => exact hk j
      | inr j => exact grid_zero _)

theorem frozen_pull_grid (A : Type) (m : TreeZ) : PullGrid m (frozenBank A) := by
  intro D k hk c i
  exact grid_zero _

theorem frozen_empty_grid (A : Type) (m : TreeZ) : EmptyGrid m (frozenBank A) := by
  intro D k hk
  have H : (fun _ : Unit => k ()) = k := by funext i; cases i; rfl
  rw [← H,frozen_bank_read]
  change OnGrid (TreeQ.ofZ m*D) (k ()*𝟙)
  rw [mul_one]
  exact grid_enlarge (hk ()) m

def seedScale (b : TreeN) : TreeZ :=
  TreeZ.ofN (r248Arity b)*TreeZ.ofN (TreeN.succ b)

theorem amplitude_selected_grid (b : TreeN) (c j : Child (r248Arity b)) :
    OnGrid (TreeQ.ofZ (TreeZ.ofN (TreeN.succ b))) (r249Amplitude b c j.idx) := by
  by_cases h : j = c
  · rw [h,r249_amp_selected]
    exact ⟨_,mul_one _⟩
  · rw [r249_amp_other b c j h]
    apply grid_neg
    refine ⟨𝟙,?_⟩
    rw [← TreeQ.natCast_eq_ofZ, TreeQ.ofZ_one]
    exact mul_inv_cancel' (natCast_succ_ne_zero _)

def closedSeedAmplitude (b : TreeN) (c : Child (r248Arity b)) : TreeN → QStar :=
  omegaFiniteSectorAmplitudeExtend b (fun j => r249Amplitude b c j.idx)

theorem seed_width_inverse_grid (b : TreeN) :
    OnGrid (TreeQ.ofZ (TreeZ.ofN (r248Arity b))) (inv (r249P b)) := by
  refine ⟨𝟙,?_⟩
  rw [← TreeQ.natCast_eq_ofZ,TreeQ.ofZ_one]
  exact mul_inv_cancel' (natCast_succ_ne_zero _)

theorem seed_first_drop_grid (b : TreeN) :
    OnGrid (TreeQ.ofZ (TreeZ.ofN (r248Arity b)))
      (omegaSectorLevelDrop (TreeN.succ b) TreeN.zero 𝟙) := by
  unfold omegaSectorLevelDrop
  rw [omegaNoteSectorProfile_zero,zero_add]
  unfold omegaNoteSectorProfile
  rw [one_mul,omegaNoteDecay_succ,omegaNoteDecay_zero,omegaNoteChildValue,mul_one]
  change OnGrid (TreeQ.ofZ (TreeZ.ofN (r248Arity b))) (-(𝟙 + -inv (r249P b)))
  exact grid_neg (grid_add ⟨_,mul_one _⟩ (grid_neg (seed_width_inverse_grid b)))

theorem geometric_seed_grids (b : TreeN) (c : Child (r248Arity b)) :
    let d := geometricRoot b (closedSeedAmplitude b c)
    PullGrid (seedScale b) d.bank ∧ EmptyGrid (seedScale b) d.bank ∧
      VectorGrid (TreeQ.ofZ (𝟙 : TreeZ)) d.out := by
  change PullGrid (seedScale b) (geometricRoot b (closedSeedAmplitude b c)).bank ∧
    EmptyGrid (seedScale b) (geometricRoot b (closedSeedAmplitude b c)).bank ∧
      VectorGrid (TreeQ.ofZ (𝟙 : TreeZ)) (geometricRoot b (closedSeedAmplitude b c)).out
  refine ⟨?_,?_,?_⟩
  · unfold geometricRoot
    apply front_pull_grid
    · intro j v
      rw [frozen_bank_read]
      exact root_drop_step b (closedSeedAmplitude b c) j v
    · intro _
      exact reciprocal_width_lt_one (r249Base (OmegaNode.spine TreeZ.zeroZ) b)
    · exact frozen_pull_grid _ _
    · intro _
      exact grid_pad_right (seed_width_inverse_grid b) (TreeZ.ofN (TreeN.succ b))
    · intro j _
      let i := omegaSectorFirst (ArityEmbedding.wordOmega [j])
      change OnGrid (TreeQ.ofZ (seedScale b))
        (closedSeedAmplitude b c i * omegaSectorLevelDrop (TreeN.succ b) TreeN.zero 𝟙)
      have ha : OnGrid (TreeQ.ofZ (TreeZ.ofN (TreeN.succ b))) (closedSeedAmplitude b c i) := by
        unfold closedSeedAmplitude omegaFiniteSectorAmplitudeExtend
        by_cases h : TreeN.PathLT i (TreeN.succ (TreeN.succ b))
        · rw [dite_eq_left h]
          exact amplitude_selected_grid b c ⟨i,h⟩
        · rw [dite_eq_right h]
          exact grid_zero _
      rw [seedScale,TreeQ.ofZ_mul,mul_comm (TreeQ.ofZ (TreeZ.ofN (r248Arity b)))]
      exact grid_mul ha (seed_first_drop_grid b)
  · unfold geometricRoot
    apply front_empty_grid
    · intro j v
      rw [frozen_bank_read]
      exact root_drop_step b (closedSeedAmplitude b c) j v
    · intro _
      exact reciprocal_width_lt_one (r249Base (OmegaNode.spine TreeZ.zeroZ) b)
    · exact frozen_empty_grid _ _
    · exact grid_zero _
  · intro j
    cases j with
    | inl u => exact ⟨𝟙,mul_one _⟩
    | inr u => exact grid_zero _

end LocalStar.Rootless.SeedPlacementGrid
