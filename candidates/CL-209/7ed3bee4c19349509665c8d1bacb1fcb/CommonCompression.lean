import ConsolidatedR87.MetricComplexRoot
import Phase3_0201.FoilO4GlobalClock
import Phase3_0050.EdgeProfiles

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.CommonCompression
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "P" => omegaHaarCompletion_reminimize
local notation "E" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "B" => omegaHaarCompletion_pair
local notation "dH" => r86C_haarDist

private theorem unit_norm (p : N) (v : H p) (hv : E p v = 𝟙) : r85D_energyNorm p v = 𝟙 := by
  unfold r85D_energyNorm
  rw [hv]
  exact (r84C_sqrtR_unique 𝟙 𝟙 (TreeR.ofQ_le_ofQ (TOField.le_of_lt TOField.zero_lt_one))
    (TreeR.ofQ_le_ofQ (TOField.le_of_lt TOField.zero_lt_one)) (mul_one _)).symm

theorem ambient_error_le_double_compressed (p : N) (u v w : H p)
    (hu : E p u ≤ 𝟙) (hv : E p v = 𝟙) (hp : B p w v = B p u v) :
    E p (D p v u) ≤ dH p v w + dH p v w := by
  have hcs := r85D_pair_le_norm_mul p (D p v w) v
  rw [unit_norm p v hv,mul_one,omegaHaarCompletion_pair_difference_left,
    hp,omegaHaarCompletion_pair_self,hv] at hcs
  change (𝟙 + -B p u v) ≤ dH p v w at hcs
  have he : E p (D p v u) = (𝟙 + -B p u v) + (-B p u v + E p u) := by
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
      omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
      omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,hv,
      omegaHaarCompletion_pair_comm p v u,neg_add,neg_neg]
  rw [he]
  have hb := TreeR.add_le_add_left (𝟙 + -B p u v) (TreeR.add_le_add_left (-B p u v) hu)
  rw [add_comm (-B p u v) 𝟙] at hb
  exact TreeR.le_trans hb (TreeR.add_le_add hcs hcs)

theorem exact_at_unit (p : N) (u v w : H p)
    (hu : E p u ≤ 𝟙) (hv : E p v = 𝟙) (hp : B p w v = B p u v)
    (h : w = v) : u = v := by
  have hb := ambient_error_le_double_compressed p u v w hu hv hp
  rw [h, (r86C_haarDist_zero_iff p v v).2 rfl,zero_add] at hb
  have hz : E p (D p v u) = 𝟘 :=
    TreeR.le_antisymm hb (omegaHaarCompletion_energy_nonneg p _)
  have he : B p (D p v u) (D p v u) = 𝟘 := by
    rw [omegaHaarCompletion_pair_self,hz]
  exact ((omegaHaarCompletion_difference_zero_iff p v u).1
    ((omegaHaarCompletion_pair_definite p _).1 he)).symm

theorem two_view_triangle (p : N) (x₀ x₁ u₀ u₁ v₀ v₁ : H p)
    (hcontract : dH p u₀ u₁ ≤ dH p x₀ x₁) :
    dH p v₀ v₁ ≤ (dH p v₀ u₀ + dH p x₀ x₁) + dH p v₁ u₁ := by
  have h₀ := r87C_haarDist_triangle p v₀ u₀ v₁
  have h₁ := r87C_haarDist_triangle p u₀ u₁ v₁
  rw [r87C_haarDist_comm p u₁ v₁] at h₁
  have h₂ := TreeR.le_trans h₀ (TreeR.add_le_add_left (dH p v₀ u₀) h₁)
  rw [← add_assoc] at h₂
  exact TreeR.le_trans h₂ (TreeR.add_le_add_right _ (TreeR.add_le_add_left _ hcontract))

theorem two_view_compression_bound (p : N)
    (x₀ x₁ u₀ u₁ v₀ v₁ w₀ w₁ : H p) (r₀ r₁ : F)
    (hcontract : dH p u₀ u₁ ≤ dH p x₀ x₁)
    (hu₀ : E p u₀ ≤ 𝟙) (hu₁ : E p u₁ ≤ 𝟙)
    (hv₀ : E p v₀ = 𝟙) (hv₁ : E p v₁ = 𝟙)
    (hp₀ : B p w₀ v₀ = B p u₀ v₀) (hp₁ : B p w₁ v₁ = B p u₁ v₁)
    (hr₀ : 𝟘 ≤ r₀) (hr₁ : 𝟘 ≤ r₁)
    (he₀ : dH p v₀ w₀ + dH p v₀ w₀ ≤ r₀*r₀)
    (he₁ : dH p v₁ w₁ + dH p v₁ w₁ ≤ r₁*r₁) :
    dH p v₀ v₁ ≤ (r₀ + dH p x₀ x₁) + r₁ := by
  have hb₀ : dH p v₀ u₀ ≤ r₀ := by
    apply r67C_le_of_sq_le _ _ hr₀
    rw [r86C_haarDist_square]
    exact TreeR.le_trans (ambient_error_le_double_compressed p u₀ v₀ w₀ hu₀ hv₀ hp₀) he₀
  have hb₁ : dH p v₁ u₁ ≤ r₁ := by
    apply r67C_le_of_sq_le _ _ hr₁
    rw [r86C_haarDist_square]
    exact TreeR.le_trans (ambient_error_le_double_compressed p u₁ v₁ w₁ hu₁ hv₁ hp₁) he₁
  exact TreeR.le_trans (two_view_triangle p x₀ x₁ u₀ u₁ v₀ v₁ hcontract)
    (TreeR.add_le_add (TreeR.add_le_add_right _ hb₀) hb₁)

theorem no_exact_two_view_compressions (p : N)
    (x₀ x₁ u₀ u₁ v₀ v₁ w₀ w₁ : H p)
    (hcontract : dH p u₀ u₁ ≤ dH p x₀ x₁)
    (hu₀ : E p u₀ ≤ 𝟙) (hu₁ : E p u₁ ≤ 𝟙)
    (hv₀ : E p v₀ = 𝟙) (hv₁ : E p v₁ = 𝟙)
    (hp₀ : B p w₀ v₀ = B p u₀ v₀) (hp₁ : B p w₁ v₁ = B p u₁ v₁)
    (hgap : dH p x₀ x₁ < dH p v₀ v₁) :
    ¬ (w₀ = v₀ ∧ w₁ = v₁) := by
  intro h
  have h₀ := exact_at_unit p u₀ v₀ w₀ hu₀ hv₀ hp₀ h.1
  have h₁ := exact_at_unit p u₁ v₁ w₁ hu₁ hv₁ hp₁ h.2
  rw [h₀,h₁] at hcontract
  exact TreeR.lt_irrefl _ (TreeR.lt_of_lt_of_le hgap hcontract)

theorem active_pair (p : N) (b : TreeN) (c : Child (r248Arity b)) (u : H p) (x y : F) :
    B p (ffO4ActiveProjection p b c u) (ffFoilAdjacentChart p b c x y) =
      B p u (ffFoilAdjacentChart p b c x y) := by
  let e := r249Eta p b [c]
  let f := ffFoilAdjacentJ p b c e
  change B p (ffFoilAdjacentChart p b c (B p e u) (B p f u))
    (ffFoilAdjacentChart p b c x y) = _
  rw [ff_foil_adjacent_chart_pair]
  change _ = B p u (omegaHaarCompletion_add p (omegaHaarCompletion_scale p x e)
    (omegaHaarCompletion_scale p y f))
  rw [omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,
    omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_comm p u e,
    omegaHaarCompletion_pair_comm p u f,mul_comm (B p e u) x,mul_comm (B p f u) y]

local notation "s" => TreeN.succ
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale
local notation "J" => ffFoilAdjacentJ
local notation "Comm" => omegaHaarCompletion_commutator

def baseProbe (p : N) (b : TreeN) (c : Child (r248Arity b)) : H p := r249Eta p b [c]

def quarterProbe (p : N) (b : TreeN) (c : Child (r248Arity b)) : H p :=
  ffFoilAdjacentChart p b c 𝟘 (-𝟙)

def liftChild (b : TreeN) (c : Child (r248Arity b)) : Child (r248Arity (s b)) :=
  ⟨c.idx,TreeN.lt_trans c.lt (TreeN.lt_succ_self _)⟩

private theorem quarter_eq (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    quarterProbe p b c = S p (-𝟙) (J p b c (baseProbe p b c)) := by
  change omegaHaarCompletion_add p (S p 𝟘 (baseProbe p b c)) (S p (-𝟙) (J p b c (baseProbe p b c))) = _
  rw [omegaHaarCompletion_scale_zero,omegaHaarCompletion_zero_add]

theorem quarter_unit (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    E p (quarterProbe p b c) = 𝟙 := by
  unfold quarterProbe
  rw [← omegaHaarCompletion_pair_self,ff_foil_adjacent_chart_pair,mul_zero,zero_add,neg_mul_neg,mul_one]

private theorem quarter_fixed_succ (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    P p (r249Base p (s b)) (quarterProbe p b c) = quarterProbe p b c := by
  have ha : OmegaHaarAnchorLE (r249Base p b) (r249Base p (s b)) :=
    ⟨TreeN.le_succ _,.origin⟩
  have hd : OmegaHaarAnchorLE (r249Deep p b (s b) [c]) (r249Base p (s b)) :=
    ⟨TreeN.le_refl _,OmegaSelectedWordReach.next p .origin
      (omegaHaarStageChildIncl b (s b) (TreeN.le_succ _) c)⟩
  rw [quarter_eq,omegaHaarCompletion_reminimize_scale]
  unfold ffFoilAdjacentJ omegaHaarSpectralComplex omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_difference,
    omegaHaarCompletion_reminimize_nested_up p _ _ ha,
    omegaHaarCompletion_reminimize_nested_up p _ _ hd]

private theorem quarter_base_zero (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    P p (r249Base p b) (quarterProbe p b c) = Z p := by
  have hz : omegaHaarCompletion_neg p (Z p) = Z p := by
    apply omegaHaarCompletion_pair_ext p
    intro x
    rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_zero_right,neg_zero]
  rw [quarter_eq,omegaHaarCompletion_reminimize_scale]
  unfold ffFoilAdjacentJ omegaHaarSpectralComplex
  change S p (-𝟙) (P p (r249Base p b) (S p (ffFoilAdjacentNormalizer b)
    (Comm p (r249Base p b) (r249Deep p b (s b) [c]) (r249Eta p b [c])))) = _
  rw [omegaHaarCompletion_reminimize_scale,
    omegaHaarAngleMode_commutator p _ _ _ _ (p3cy_adjacent_angle_mode p b c),
    omegaHaarCompletion_reminimize_neg,
    omegaHaarAngleTransverse_projector_zero p _ _ _ _ (p3cy_adjacent_angle_mode p b c),
    hz,omegaHaarCompletion_scale_zeroVector,
    omegaHaarCompletion_scale_zeroVector]

theorem consecutive_quarters_orthogonal (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    B p (quarterProbe p b c) (quarterProbe p (s b) (liftChild b c)) = 𝟘 := by
  have h := omegaHaarCompletion_reminimize_selfAdjoint p (r249Base p (s b))
    (quarterProbe p b c) (quarterProbe p (s b) (liftChild b c))
  rw [quarter_fixed_succ,quarter_base_zero,omegaHaarCompletion_pair_zero_right] at h
  exact h

theorem consecutive_quarter_sqdist (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    r73HaarSqDist p (quarterProbe p b c) (quarterProbe p (s b) (liftChild b c)) = 𝟙+𝟙 := by
  let v := quarterProbe p b c
  let w := quarterProbe p (s b) (liftChild b c)
  have hp : B p v w = 𝟘 := consecutive_quarters_orthogonal p b c
  have hq : B p w v = 𝟘 := (omegaHaarCompletion_pair_comm p w v).trans hp
  change E p (D p v w) = _
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    hp,hq,neg_zero,add_zero,zero_add,neg_neg,
    omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,quarter_unit,quarter_unit]

private theorem base_drop (o : N) (b : TreeN) (c : Child (r248Arity b)) :
    r164EdgeCoord o (r249Eta o b [c]) (o,c.idx) = -ofQ (𝟙 + -inv (natCast (r248Arity b))) := by
    have hu : r249Eta o b [c] = r249Eval o b [] c := by
        rw [r249_eta_cons]
        change omegaHaarCompletion_add o (omegaHaarCompletion_scale o _
            (omegaHaarCompletion_zero o)) _ = _
        rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
    rw [hu,r164EdgeCoord_drop]
    unfold omegaRealEdgeDrop
    have h := r248_root_pinned b o
    have hh := fun v => h v (r249Amplitude b c) (r249_amp_balanced b c)
    change (omegaHaarNamedEnergyCompletion_pinned o
        (r228Block o ⟨o,b⟩ [] (r249Amplitude b c))).potential o +
        -(omegaHaarNamedEnergyCompletion_pinned o
        (r228Block o ⟨o,b⟩ [] (r249Amplitude b c))).potential (omegaStep TreeN.zero o c.idx) = _
    rw [hh,hh]
    have hz : r248Mode b o (r249Amplitude b c) o = 𝟘 := omegaShiftedHaarMode_root _ _ _
    have ht := r248_mode_path b o (r249Amplitude b c) c [] []
    change r248Mode b o (r249Amplitude b c) (omegaStep TreeN.zero o c.idx) =
        r249Amplitude b c c.idx * (𝟙 + -(inv (natCast (r248Arity b)) * 𝟙)) at ht
    rw [ht,hz,r249_amp_selected,mul_one,one_mul,ofQ_zero,zero_add]

def commonEdgeProbe (p : N) (k : TreeN) : H p :=
  omegaHaarCompletion_neg p (r163EdgeUnit p (p,k))

theorem base_to_common_edge_sqdist (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    r73HaarSqDist p (baseProbe p b c) (commonEdgeProbe p c.idx) =
      let t := ofQ (inv (natCast (r248Arity b)) : QStar)
      t + t := by
  let u := baseProbe p b c
  let v := commonEdgeProbe p c.idx
  let t : F := ofQ (inv (natCast (r248Arity b)) : QStar)
  have he : B p u u = 𝟙 := by
    rw [omegaHaarCompletion_pair_self]
    exact p3cy_adjacent_angle_unit p b c
  have hf : B p v v = 𝟙 := by
    unfold v commonEdgeProbe
    rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg,r163EdgeUnit_pair_self]
  have hu : B p u v = 𝟙 + -t := by
    change B p u (omegaHaarCompletion_neg p (r163EdgeUnit p (p,c.idx))) = _
    rw [omegaHaarCompletion_pair_neg_right]
    change -r164EdgeCoord p (r249Eta p b [c]) (p,c.idx) = _
    rw [base_drop,neg_neg,TreeR.ofQ_add,TreeR.ofQ_one,TreeR.ofQ_neg]
  have ht : (𝟙 : F) + -(𝟙 + -t) = t := by
    rw [neg_add,neg_neg,← add_assoc,add_neg_cancel,zero_add]
  have hk : (𝟙 : F) + -t + -𝟙 = -t := by
    rw [add_comm (𝟙 : F) (-t),add_assoc,add_neg_cancel,add_zero]
  change E p (D p u v) = t+t
  rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
    omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
    he,hf,omegaHaarCompletion_pair_comm p v u,hu,hk,ht,neg_neg]

private theorem half_edge_distance (p : N) (b : TreeN) (c : Child (r248Arity b))
    (h : TreeN.PathLE (twoPow (s (s TreeN.one))) (r248Arity b)) :
    dH p (baseProbe p b c) (commonEdgeProbe p c.idx) ≤ ofQ (eps (K := QStar) TreeN.one) := by
  apply r67C_le_of_sq_le _ _ r87C_half_nonneg
  rw [r86C_haarDist_square,base_to_common_edge_sqdist]
  have hi : inv (natCast (r248Arity b) : QStar) ≤ eps (s (s TreeN.one)) :=
    TOField.inv_le_inv (TOField.natCast_twoPow_pos (s (s TreeN.one))) (TOField.natCast_le h)
  have hk := TreeR.add_le_add (TreeR.ofQ_le_ofQ hi) (TreeR.ofQ_le_ofQ hi)
  rw [← TreeR.ofQ_add,← TreeR.ofQ_add,eps_succ_add] at hk
  rw [← TreeR.ofQ_add,← TreeR.ofQ_mul,← eps_add]
  exact hk

theorem consecutive_base_distance_le_one (p : N) (b : TreeN) (c : Child (r248Arity b))
    (h : TreeN.PathLE (twoPow (s (s TreeN.one))) (r248Arity b)) :
    dH p (baseProbe p b c) (baseProbe p (s b) (liftChild b c)) ≤ 𝟙 := by
  have h₀ := half_edge_distance p b c h
  have h₁ := half_edge_distance p (s b) (liftChild b c) (TreeN.le_trans h (TreeN.le_succ _))
  have hk := r87C_haarDist_triangle p (baseProbe p b c) (commonEdgeProbe p c.idx)
    (baseProbe p (s b) (liftChild b c))
  rw [r87C_haarDist_comm p (commonEdgeProbe p c.idx)] at hk
  have hb := TreeR.le_trans hk (TreeR.add_le_add h₀ h₁)
  rwa [r87C_half_add] at hb

private theorem target_not_le_one (p : N) (b : TreeN) (c : Child (r248Arity b)) :
    ¬ dH p (quarterProbe p b c) (quarterProbe p (s b) (liftChild b c)) ≤ (𝟙 : F) := by
  let d := dH p (quarterProbe p b c) (quarterProbe p (s b) (liftChild b c))
  change ¬ d ≤ (𝟙 : F)
  intro hl
  have hb := TreeR.mul_le_mul_of_nonneg_left (r86C_haarDist_nonneg p
    (quarterProbe p b c) (quarterProbe p (s b) (liftChild b c))) hl
  rw [mul_one] at hb
  have hh : d*d ≤ 𝟙 := TreeR.le_trans hb hl
  change dH p _ _ * dH p _ _ ≤ 𝟙 at hh
  rw [r86C_haarDist_square,consecutive_quarter_sqdist] at hh
  have hp : (𝟘 : F) < 𝟙 := TreeR.ofQ_lt_ofQ (TOField.zero_lt_one (K := QStar))
  have hc := TreeR.add_lt_add_right (𝟙 : F) hp
  rw [zero_add] at hc
  exact TreeR.not_lt_of_le hh hc

theorem consecutive_compression_bound (p : N) (b : TreeN) (c : Child (r248Arity b))
    (u₀ u₁ : H p) (r₀ r₁ : F)
    (hcontract : dH p u₀ u₁ ≤ dH p (baseProbe p b c) (baseProbe p (s b) (liftChild b c)))
    (hu₀ : E p u₀ ≤ 𝟙) (hu₁ : E p u₁ ≤ 𝟙)
    (hr₀ : 𝟘 ≤ r₀) (hr₁ : 𝟘 ≤ r₁)
    (he₀ : dH p (quarterProbe p b c) (ffO4ActiveProjection p b c u₀) +
      dH p (quarterProbe p b c) (ffO4ActiveProjection p b c u₀) ≤ r₀*r₀)
    (he₁ : dH p (quarterProbe p (s b) (liftChild b c)) (ffO4ActiveProjection p (s b) (liftChild b c) u₁) +
      dH p (quarterProbe p (s b) (liftChild b c)) (ffO4ActiveProjection p (s b) (liftChild b c) u₁) ≤ r₁*r₁) :
    dH p (quarterProbe p b c) (quarterProbe p (s b) (liftChild b c)) ≤
      (r₀ + dH p (baseProbe p b c) (baseProbe p (s b) (liftChild b c))) + r₁ :=
  two_view_compression_bound p _ _ u₀ u₁ _ _ _ _ r₀ r₁ hcontract hu₀ hu₁
    (quarter_unit p b c) (quarter_unit p (s b) (liftChild b c))
    (active_pair p b c u₀ 𝟘 (-𝟙)) (active_pair p (s b) (liftChild b c) u₁ 𝟘 (-𝟙))
    hr₀ hr₁ he₀ he₁

theorem no_common_exact_quarter (p : N) (b : TreeN) (c : Child (r248Arity b))
    (h : TreeN.PathLE (twoPow (s (s TreeN.one))) (r248Arity b)) (u₀ u₁ : H p)
    (hcontract : dH p u₀ u₁ ≤ dH p (baseProbe p b c) (baseProbe p (s b) (liftChild b c)))
    (hu₀ : E p u₀ ≤ 𝟙) (hu₁ : E p u₁ ≤ 𝟙) :
    ¬ (ffO4ActiveProjection p b c u₀ = quarterProbe p b c ∧
      ffO4ActiveProjection p (s b) (liftChild b c) u₁ = quarterProbe p (s b) (liftChild b c)) := by
  intro hpair
  have h₀ := exact_at_unit p u₀ _ _ hu₀ (quarter_unit p b c)
    (active_pair p b c u₀ 𝟘 (-𝟙)) hpair.1
  have h₁ := exact_at_unit p u₁ _ _ hu₁ (quarter_unit p (s b) (liftChild b c))
    (active_pair p (s b) (liftChild b c) u₁ 𝟘 (-𝟙)) hpair.2
  rw [h₀,h₁] at hcontract
  exact target_not_le_one p b c (TreeR.le_trans hcontract (consecutive_base_distance_le_one p b c h))

private def third : TreeN := s (s TreeN.one)
private def seventh : TreeN := s (third + third)
private def edgeTolerance : F := ofQ (eps (K := QStar) third)
def compressedTolerance : F := ofQ (eps (K := QStar) seventh)

private theorem edgeTolerance_nonneg : (𝟘 : F) ≤ edgeTolerance :=
  TreeR.ofQ_le_ofQ (eps_nonneg _)

private theorem tolerance_square :
    compressedTolerance + compressedTolerance = edgeTolerance * edgeTolerance := by
  unfold compressedTolerance edgeTolerance seventh
  rw [← TreeR.ofQ_add,eps_succ_add,← TreeR.ofQ_mul,eps_add]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem cap_square_lt :
    ((edgeTolerance + 𝟙) + edgeTolerance)*((edgeTolerance + 𝟙) + edgeTolerance) < (𝟙 : F)+𝟙 := by
  unfold edgeTolerance
  rw [← TreeR.ofQ_one,← TreeR.ofQ_add,← TreeR.ofQ_add,← TreeR.ofQ_add,
    ← TreeR.ofQ_mul]
  have hadd : eps (K := QStar) third + 𝟙 + eps third = 𝟙 + eps (s TreeN.one) := by
    unfold third
    rw [add_comm (eps (K := QStar) (s (s TreeN.one))) 𝟙,add_assoc,eps_succ_add]
  rw [hadd]
  apply TreeR.ofQ_lt_ofQ
  decide +kernel

theorem no_common_small_quarter_compression (p : N) (b : TreeN) (c : Child (r248Arity b))
    (h : TreeN.PathLE (twoPow (s (s TreeN.one))) (r248Arity b)) (u₀ u₁ : H p)
    (hcontract : dH p u₀ u₁ ≤ dH p (baseProbe p b c) (baseProbe p (s b) (liftChild b c)))
    (hu₀ : E p u₀ ≤ 𝟙) (hu₁ : E p u₁ ≤ 𝟙) :
    ¬ (dH p (quarterProbe p b c) (ffO4ActiveProjection p b c u₀) ≤ compressedTolerance ∧
      dH p (quarterProbe p (s b) (liftChild b c)) (ffO4ActiveProjection p (s b) (liftChild b c) u₁)
        ≤ compressedTolerance) := by
  intro hc
  have he₀ := TreeR.add_le_add hc.1 hc.1
  have he₁ := TreeR.add_le_add hc.2 hc.2
  rw [tolerance_square] at he₀ he₁
  have hD := consecutive_compression_bound p b c u₀ u₁ edgeTolerance edgeTolerance hcontract hu₀ hu₁
    edgeTolerance_nonneg edgeTolerance_nonneg he₀ he₁
  let d := dH p (quarterProbe p b c) (quarterProbe p (s b) (liftChild b c))
  let cap := (edgeTolerance + 𝟙) + edgeTolerance
  have hle : d ≤ cap := TreeR.le_trans hD
    (TreeR.add_le_add_right _ (TreeR.add_le_add_left _ (consecutive_base_distance_le_one p b c h)))
  have hz : (𝟘 : F) ≤ d := r86C_haarDist_nonneg p _ _
  have hp : (𝟘 : F) ≤ cap := TreeR.le_trans hz hle
  have h1 := TreeR.mul_le_mul_of_nonneg_left hz hle
  have h2 := TreeR.mul_le_mul_of_nonneg_left hp hle
  rw [mul_comm cap d] at h2
  have hsq : d*d ≤ cap*cap := TreeR.le_trans h1 h2
  change dH p _ _ * dH p _ _ ≤ cap*cap at hsq
  rw [r86C_haarDist_square,consecutive_quarter_sqdist] at hsq
  exact TreeR.not_lt_of_le hsq cap_square_lt

end LocalStar.Rootless.CommonCompression
#print axioms LocalStar.Rootless.CommonCompression.exact_at_unit
#print axioms LocalStar.Rootless.CommonCompression.ambient_error_le_double_compressed
#print axioms LocalStar.Rootless.CommonCompression.two_view_triangle
#print axioms LocalStar.Rootless.CommonCompression.two_view_compression_bound
#print axioms LocalStar.Rootless.CommonCompression.no_exact_two_view_compressions
#print axioms LocalStar.Rootless.CommonCompression.active_pair
#print axioms LocalStar.Rootless.CommonCompression.quarter_unit
#print axioms LocalStar.Rootless.CommonCompression.consecutive_quarters_orthogonal
#print axioms LocalStar.Rootless.CommonCompression.consecutive_quarter_sqdist
#print axioms LocalStar.Rootless.CommonCompression.consecutive_compression_bound
#print axioms LocalStar.Rootless.CommonCompression.base_to_common_edge_sqdist
#print axioms LocalStar.Rootless.CommonCompression.consecutive_base_distance_le_one
#print axioms LocalStar.Rootless.CommonCompression.no_common_exact_quarter
#print axioms LocalStar.Rootless.CommonCompression.no_common_small_quarter_compression
