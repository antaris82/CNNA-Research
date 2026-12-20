import Phase3_0222.CL220RegionalLogic
import ConsolidatedR85.HaarEnergyNorm

open CSR CRing TField TreeR
namespace LocalStar.Rootless.RegionalPredictionLimit
open RegionalLogic

local notation "oZ" => (fun z : TreeZ => (OmegaNode.spine z : OmegaNode TreeN.zero))
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "G" => omegaHaarCompletion_neg
local notation "Q" => ffAutoDualPrecursor
local notation "A" => ffAutoDual
local notation "T" => ffAutoDualRepeat
local notation "s" => TreeN.succ
local notation "abs" => SComplex.absR

theorem step_neg (z : TreeZ) (x : H (oZ z)) :
    A z (G (oZ z) x) = G (oZ z) (A z x) := by
  apply omegaHaarCompletion_pair_ext (oZ z)
  intro w
  have h := ff_aut_dual_back_adj z w (G (oZ z) x)
  rw [omegaHaarCompletion_pair_neg_right,ff_aut_dual_back_adj] at h
  rw [← h,omegaHaarCompletion_pair_neg_right]

theorem repeat_neg (z : TreeZ) (n : TreeN) (x : H (oZ z)) :
    T z n (G (oZ z) x) = G (oZ z) (T z n x) := by
  induction n with
  | nil => rfl
  | cons c n ih =>
      change A z (T z n (G (oZ z) x)) = G (oZ z) (A z (T z n x))
      rw [ih,step_neg]

theorem visible_neg (z : TreeZ) (x : H (oZ z)) (t : TreeN) (a : Bool) (k : TreeN) :
    Visible z (G (oZ z) x) t a k = -Visible z x t a k := by
  unfold Visible
  rw [repeat_neg,omegaHaarCompletion_pair_neg_left]

theorem sample_neg (z : TreeZ) (a : Bool) (n : TreeN) (x : H (oZ z)) :
    sample z a n (G (oZ z) x) = -sample z a n x := by
  unfold sample
  rw [repeat_neg,omegaHaarCompletion_pair_neg_right]

def sameData (z : TreeZ) (n : TreeN) (x y : H (oZ z)) : Prop :=
  B (oZ z) x x = B (oZ z) y y ∧
    ∀ t, TreeN.PathLE t n → ∀ a k, Visible z x t a k = Visible z y t a k

def bound (z : TreeZ) (n : TreeN) (e : F) (predict : H (oZ z) → F) : Prop :=
  (∀ x y, sameData z n x y → predict x = predict y) ∧
    (∀ x, B (oZ z) x x = 𝟙 → abs (sample z true n x + -predict x) ≤ e)

theorem signed_divergence (z : TreeZ) (n : TreeN) :
    ∃ x y : H (oZ z), B (oZ z) x x = 𝟙 ∧ B (oZ z) y y = 𝟙 ∧
      sameData z n x y ∧ sample z true n x = 𝟙 ∧ sample z true n y = -𝟙 := by
  let x := Q z true (s n)
  let y := G (oZ z) x
  have hx : B (oZ z) x x = 𝟙 := ff_aut_dual_precursor_unit _ _ _
  have hy : B (oZ z) y y = 𝟙 := by
    unfold y
    rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg,hx]
  have hs : sample z true n x = 𝟙 := by
    unfold x
    rw [sample_pulse,ite_eq_left rfl]
  refine ⟨x,y,hx,hy,⟨hx.trans hy.symm,?_⟩,hs,?_⟩
  · intro t ht a k
    unfold y
    rw [visible_neg,show Visible z x t a k = 𝟘 from delay_all_ages z true n t ht a k,neg_zero]
  · unfold y
    rw [sample_neg,hs]

private theorem double_cancel_le {x y : F} (h : x+x ≤ y+y) : x ≤ y := by
  apply TreeR.le_of_not_lt
  intro hl
  have h₁ := TreeR.add_lt_add_right y hl
  have h₂ := TreeR.add_lt_add_right x hl
  rw [add_comm y x] at h₂
  exact TreeR.not_lt_of_le h (TreeR.lt_trans h₁ h₂)

theorem lower_bound (z : TreeZ) (n : TreeN) (e : F) (predict : H (oZ z) → F)
    (h : bound z n e predict) : 𝟙 ≤ e := by
  obtain ⟨x,y,hx,hy,hs,hx',hy'⟩ := signed_divergence z n
  have hxE := h.2 x hx
  have hyE := h.2 y hy
  rw [hx'] at hxE
  rw [hy',← h.1 x y hs] at hyE
  have ht := SComplex.absR_sub_triangle (𝟙 : F) (predict x) (-𝟙)
  rw [SComplex.absR_sub_comm (predict x) (-𝟙),neg_neg] at ht
  have ht₀ : (𝟘 : F) ≤ 𝟙 + 𝟙 :=
    TreeR.add_le_add (TreeR.le_of_lt TreeR.zero_lt_one) (TreeR.le_of_lt TreeR.zero_lt_one)
  rw [SComplex.absR_of_nonneg ht₀] at ht
  exact double_cancel_le (TreeR.le_trans ht (TreeR.add_le_add hxE hyE))

theorem unit_sample_cap (z : TreeZ) (a : Bool) (n : TreeN) (x : H (oZ z))
    (hx : B (oZ z) x x = 𝟙) : abs (sample z a n x) ≤ 𝟙 := by
  unfold sample
  rw [← ff_hist_sample_adjoint]
  apply r67C_le_of_sq_le _ _ (TreeR.le_of_lt TreeR.zero_lt_one)
  rw [r85D_absR_square]
  have hc := r61C_haarPair_cauchySchwarz (oZ z) (Q z a (s n)) x
  rwa [hx,ff_aut_dual_precursor_unit] at hc

theorem optimal_bound_iff (z : TreeZ) (n : TreeN) (e : F) :
    (∃ predict : H (oZ z) → F, bound z n e predict) ↔ 𝟙 ≤ e := by
  constructor
  · rintro ⟨predict,h⟩
    exact lower_bound z n e predict h
  · intro h
    refine ⟨fun _ => 𝟘,fun _ _ _ => rfl,?_⟩
    intro x hx
    dsimp only
    rw [neg_zero,add_zero]
    exact TreeR.le_trans (unit_sample_cap z true n x hx) h

theorem all_tight_iff_lpo (z : TreeZ) (b : Bool) :
    (∀ p, ∃ x, CommonReadout z b p x ∧ TightReadout z b x) ↔ TreeR.LPO :=
  (forall_congr' (tight_realization_iff_strong z b)).trans (strong_iff_lpo z b)

end LocalStar.Rootless.RegionalPredictionLimit
