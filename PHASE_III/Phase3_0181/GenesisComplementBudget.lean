import Phase3_0181.GenesisComplementReconstruction
import Phase3_0180.GenesisResponseComplementAtlas
import Phase3_0178.GenesisRecordAperture
import Phase3_0152.PrimitiveWordSupport

open CSR CRing TreeR TOField
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "Q" => omegaHaarCompletion_residual
local notation "E" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference

def ffAtlasTailCut (g : FFLateralSite) (n : TreeN) : OmegaHaarAnchorIndex :=
  ffTailArm g.node g.arity g.out n

def ffAtlasTailRead (p : N) (g : FFLateralSite) (x : H p) (n : TreeN) : H p :=
  Q p (ffAtlasTailCut g n) x

theorem ff_atlas_tail_prefix_blind (p : N) (g : FFLateralSite) (n : TreeN) :
    E p (ffLateralOut p g n) = 𝟙 ∧
      ∀ j, TreeN.PathLE j n → ffAtlasTailRead p g (ffLateralOut p g n) j = Z p := by
  refine ⟨?_,fun j hj => ?_⟩
  · rw [← omegaHaarCompletion_pair_self]
    exact (ff_buffer_arm_gram p g.node g.arity g.out).1 n
  · apply (ff_reconstruct_residual_zero_iff p (ffAtlasTailCut g j) (ffLateralOut p g n)).mpr
    exact ff_record_tail_contains_age p g j n hj

theorem ff_atlas_tail_later_full (p : N) (g : FFLateralSite) (n j : TreeN)
    (hj : TreeN.PathLT n j) : ffAtlasTailRead p g (ffLateralOut p g n) j = ffLateralOut p g n := by
  change D p (ffLateralOut p g n) (P p (ffAtlasTailCut g j) (ffLateralOut p g n)) = ffLateralOut p g n
  rw [show P p (ffAtlasTailCut g j) (ffLateralOut p g n) = Z p from
    ff_record_tail_before_age_dark p g j n hj,p3gp_difference_zero_right]

theorem ff_atlas_tail_all_zero (p : N) (g : FFLateralSite) (x : H p)
    (hx : ∀ j, ffAtlasTailRead p g x j = Z p) : x = Z p := by
  have hl : E p x ≤ (𝟘 : TreeR QStar) := by
    apply TreeR.le_of_forall_le_add_eps
    intro k
    obtain ⟨j,hj⟩ := ff_record_tail_fixed_state_small p g x k
    have hp : P p (ffAtlasTailCut g j) x = x :=
      (ff_reconstruct_residual_zero_iff p (ffAtlasTailCut g j) x).mp (hx j)
    have he := hj j (TreeN.le_refl j)
    change E p (P p (ffAtlasTailCut g j) x) ≤ ofQ (eps (K := QStar) k) at he
    rw [hp] at he
    rw [zero_add]
    exact he
  have he := TreeR.le_antisymm hl (omegaHaarCompletion_energy_nonneg p x)
  apply (omegaHaarCompletion_pair_definite p x).mp
  rw [omegaHaarCompletion_pair_self,he]

theorem ff_atlas_tail_read_injective (p : N) (g : FFLateralSite) :
    Function.Injective (ffAtlasTailRead p g) := by
  intro x y he
  apply (omegaHaarCompletion_difference_zero_iff p x y).mp
  apply ff_atlas_tail_all_zero p g (D p x y)
  intro j
  change Q p (ffAtlasTailCut g j) (D p x y) = Z p
  rw [ff_chart_complement_difference]
  have hj : Q p (ffAtlasTailCut g j) x = Q p (ffAtlasTailCut g j) y := congrFun he j
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr hj

theorem ff_atlas_tail_fixed_energy_gap (p : N) (g : FFLateralSite) (x : H p) (k : TreeN) :
    ∃ n, ∀ j, TreeN.PathLE n j →
      E p x ≤ E p (ffAtlasTailRead p g x j) + ofQ (eps (K := QStar) k) := by
  obtain ⟨n,hn⟩ := ff_record_tail_fixed_state_small p g x k
  refine ⟨n,fun j hj => ?_⟩
  have hh := hn j hj
  change E p (P p (ffAtlasTailCut g j) x) ≤ ofQ (eps (K := QStar) k) at hh
  change E p x ≤ E p (Q p (ffAtlasTailCut g j) x) + ofQ (eps (K := QStar) k)
  rw [omegaHaarCompletion_reminimize_pythagoras p (ffAtlasTailCut g j) x,add_comm]
  exact TreeR.add_le_add_left _ hh

theorem ff_atlas_generic_visible_factor (p : N) (a : OmegaHaarAnchorIndex) (f : H p → H p)
    (hc : ∀ z, P p a (f z) = f (P p a z)) (x y : H p)
    (he : P p a x = P p a y) : P p a (f x) = P p a (f y) := by
  rw [hc x,hc y,he]

theorem ff_atlas_generic_visible_factor_iff (p : N) (a : OmegaHaarAnchorIndex) (f : H p → H p)
    (hc : ∀ z, P p a (f z) = f (P p a z)) (hi : Function.Injective f) (x y : H p) :
    P p a (f x) = P p a (f y) ↔ P p a x = P p a y := by
  constructor
  · intro he
    rw [hc x,hc y] at he
    exact hi he
  · exact ff_atlas_generic_visible_factor p a f hc x y

theorem ff_atlas_word_hidden_budget (p : N) (a : OmegaHaarAnchorIndex)
    (cuts : List (OmegaHaarAnchorIndex × Bool)) (ok : p3psCrossingMarks a cuts) :
    ∃ tests : List (H p), TreeN.PathLE (LocalStar.countL tests) (TreeN.two * p3psMarkedCount cuts) ∧
      ∀ x, P p a x = Z p → p3psSilent p tests x →
        P p a (p3psWord p (cuts.map Prod.fst) x) = Z p := by
  obtain ⟨tests,ht,hc⟩ := p3ps_word_marked p a cuts ok
  refine ⟨tests,ht,fun x hx hs => ?_⟩
  rw [hc x hs,hx,p3ps_word_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffAtlasTailCut
#print axioms LocalStar.Rootless.ffAtlasTailRead
#print axioms LocalStar.Rootless.ff_atlas_tail_prefix_blind
#print axioms LocalStar.Rootless.ff_atlas_tail_later_full
#print axioms LocalStar.Rootless.ff_atlas_tail_all_zero
#print axioms LocalStar.Rootless.ff_atlas_tail_read_injective
#print axioms LocalStar.Rootless.ff_atlas_tail_fixed_energy_gap
#print axioms LocalStar.Rootless.ff_atlas_generic_visible_factor
#print axioms LocalStar.Rootless.ff_atlas_generic_visible_factor_iff
#print axioms LocalStar.Rootless.ff_atlas_word_hidden_budget
