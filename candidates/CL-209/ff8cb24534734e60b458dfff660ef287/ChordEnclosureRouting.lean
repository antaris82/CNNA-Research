import ChordDriverIsometry
import ConsolidatedR87.MetricComplexRoot

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ChordEnclosureRouting
open ChordDriverIsometry

local notation "F" => TreeR QStar
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_pair
local notation "E" => omegaHaarCompletion_energy
local notation "L" => r86C_haarDist
local notation "I" => OmegaHaarAnchorIndex
local notation "Two" => (𝟙+𝟙 : F)

def aligned (e a : I) : Prop :=
  OmegaHaarAnchorLE a e ∨ OmegaHaarAnchorLE e a ∨ r185AnchorDisjoint e a

theorem aligned_projection (p : N) (e a : I) (h : aligned e a) (x : H p) :
    P p e (P p a x) = P p a (P p e x) := by
  rcases h with he | ha | hd
  · rw [omegaHaarCompletion_reminimize_nested_up p a e he,
      omegaHaarCompletion_reminimize_nested_down p a e he]
  · rw [omegaHaarCompletion_reminimize_nested_down p e a ha,
      omegaHaarCompletion_reminimize_nested_up p e a ha]
  · rw [omegaHaarCompletion_reminimize_disjoint_zero p e a x hd,
      omegaHaarCompletion_reminimize_disjoint_zero p a e x (r185AnchorDisjoint_symm e a hd)]

theorem aligned_reflection (p : N) (e a : I) (h : aligned e a) (x : H p) :
    P p e (R p a x) = R p a (P p e x) := by
  unfold omegaHaarCompletion_reflection
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
    aligned_projection p e a h]

theorem word_commutes_enclosure (p : N) (e : I) (cuts : List I)
    (h : ∀ a, a ∈ cuts → aligned e a) (x : H p) :
    P p e (p3psWord p cuts x) = p3psWord p cuts (P p e x) := by
  induction cuts generalizing x with
  | nil => rfl
  | cons a cuts ih =>
      change P p e (p3psWord p cuts (R p a x)) = p3psWord p cuts (R p a (P p e x))
      rw [ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),aligned_reflection p e a
        (h a (List.mem_cons_self ..))]

theorem enclosed_energy_same (p : N) (e : I) (cuts : List I)
    (h : ∀ a, a ∈ cuts → aligned e a) (x : H p) :
    E p (P p e (p3psWord p cuts x)) = E p (P p e x) := by
  rw [word_commutes_enclosure p e cuts h,← omegaHaarCompletion_pair_self,
    word_preserves_pair,omegaHaarCompletion_pair_self]

theorem no_disjoint_read (p : N) (e f : I) (cuts : List I)
    (h : ∀ a, a ∈ cuts → aligned e a) (hd : r185AnchorDisjoint e f) (x y : H p)
    (hx : P p e x = x) (hy : P p f y = y) :
    B p (p3psWord p cuts x) y = 𝟘 := by
  have he := word_commutes_enclosure p e cuts h x
  rw [hx] at he
  have hb := omegaHaarCompletion_reminimize_disjoint_pair_zero p e f
    (p3psWord p cuts x) y hd
  rwa [he,hy] at hb

theorem no_route_squared_distance (p : N) (e f : I) (cuts : List I)
    (h : ∀ a, a ∈ cuts → aligned e a) (hd : r185AnchorDisjoint e f) (x y : H p)
    (hx : P p e x = x) (hy : P p f y = y) (ux : B p x x = 𝟙) (uy : B p y y = 𝟙) :
    separation p (p3psWord p cuts x) y = Two := by
  have hu : B p (p3psWord p cuts x) (p3psWord p cuts x) = 𝟙 := by
    rw [word_preserves_pair,ux]
  rw [separation_on_units p _ _ hu uy,no_disjoint_read p e f cuts h hd x y hx hy,
    zero_add,neg_zero,add_zero]

theorem no_route_exact_distance (p : N) (e f : I) (cuts : List I)
    (h : ∀ a, a ∈ cuts → aligned e a) (hd : r185AnchorDisjoint e f) (x y : H p)
    (hx : P p e x = x) (hy : P p f y = y) (ux : B p x x = 𝟙) (uy : B p y y = 𝟙) :
    L p (p3psWord p cuts x) y = r84C_sqrtR Two := by
  unfold r86C_haarDist r85D_energyNorm
  change r84C_sqrtR (separation p (p3psWord p cuts x) y) = _
  rw [no_route_squared_distance p e f cuts h hd x y hx hy ux uy]

theorem routing_requires_boundary_cut (p : N) (e f : I) (cuts : List I)
    (hd : r185AnchorDisjoint e f) (x y : H p)
    (hx : P p e x = x) (hy : P p f y = y) (uy : B p y y = 𝟙)
    (hr : p3psWord p cuts x = y) : ¬ (∀ a, a ∈ cuts → aligned e a) := by
  intro h
  have hz := no_disjoint_read p e f cuts h hd x y hx hy
  rw [hr,uy] at hz
  have hlt : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
  rw [hz] at hlt
  exact TreeR.not_lt_of_le (TreeR.le_refl _) hlt

theorem routing_requires_target_boundary (p : N) (e f : I) (cuts : List I)
    (hd : r185AnchorDisjoint e f) (x y : H p)
    (hx : P p e x = x) (hy : P p f y = y) (uy : B p y y = 𝟙)
    (hr : p3psWord p cuts x = y) : ¬ (∀ a, a ∈ cuts → aligned f a) := by
  intro h
  have hz := omegaHaarCompletion_reminimize_disjoint_zero p f e x
    (r185AnchorDisjoint_symm e f hd)
  rw [hx] at hz
  have he := enclosed_energy_same p f cuts h x
  rw [hr,hy,hz,← omegaHaarCompletion_pair_self,uy,
    ← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_zero_right] at he
  have hl : (𝟘 : F) < 𝟙 := TreeR.zero_lt_one
  rw [he] at hl
  exact TreeR.not_lt_of_le (TreeR.le_refl _) hl

end LocalStar.Rootless.ChordEnclosureRouting
