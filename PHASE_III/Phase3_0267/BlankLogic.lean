import Phase3_0267.ContactMargin
import Phase3_0183.GenesisDRPExactRealDrain

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFNativeBinary CNNA.PaperFNativeBinary.SeedInvariant
open LocalStar.Rootless.PortBridge
namespace CNNA.PaperELimit

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "G" => ffDRPRecordGain apparatus TreeN.one
local notation "S" => ffDRPSourceOnly
local notation "half" => c109Half

def hiddenEnergy (p : N) (x : F) :=
  omegaHaarCompletion_energy p (S p apparatus TreeN.one x 𝟘)

def released (p : N) (x : F) (n : TreeN) :=
  ffDRPRecordE p apparatus TreeN.one x 𝟘 n false

theorem dark_with_budget (p : N) (x : F) (n : TreeN) :
    (∀ d, omegaHaarCompletion_reminimize p (ffDRPRegisterCut apparatus d)
      (S p apparatus TreeN.one x 𝟘) = omegaHaarCompletion_zero p) ∧
    𝟘 < G ∧ hiddenEnergy p x = G*(x*x) ∧ released p x n = G*(x*x) := by
  refine ⟨ff_drp_source_initial_register_dark p apparatus rfl TreeN.one x 𝟘,site_gain.2,?_,
    (ff_drp_source_calibrated_register_energy p apparatus rfl TreeN.one (TreeN.zero_le _) x 𝟘 n).1⟩
  unfold hiddenEnergy
  rw [ff_drp_calibrated_source_energy p apparatus rfl TreeN.one (TreeN.zero_le _),
    zero_mul,mul_zero,add_zero]

def Drain (y : F) := ∃ n r, ffDRPExactRealDrainSpec y n r

theorem variable_pulse_iff_lpo (p : N) (n : TreeN) :
    (∀ x : F, x*x ≤ 𝟙 → ∀ y, released p x n = G*y → Drain y) ↔ TreeR.LPO := by
  constructor
  · intro h
    apply (ff_drp_exact_real_unit_drain_iff_lpo (K := QStar)).1
    intro y hy hb
    have he := r84C_sqrtR_square y hy
    apply h (r84C_sqrtR y)
    · rwa [he]
    rw [(dark_with_budget p _ n).2.2.2,he]
  · intro h x hb y he
    rw [(dark_with_budget p _ n).2.2.2] at he
    have hn : G ≠ 𝟘 := by
      intro hz
      exact TreeR.lt_irrefl 𝟘 (hz ▸ site_gain.2)
    have hh : x*x = y := TreeR.mul_left_cancel_of_ne hn he
    rw [← hh]
    exact (ff_drp_exact_real_unit_drain_iff_lpo (K := QStar)).2 h _ (c109_mul_self_nonneg x) hb

def preload (x : F) := half*(x*x)

theorem load_energy (p : N) (x : F) :
    (G+G)*preload x = hiddenEnergy p x := by
  rw [(dark_with_budget p x o).2.2.1]
  unfold preload
  rw [← mul_assoc,right_distrib,← left_distrib,c109_half_double,mul_one]

theorem initial_load (x : F) (i : Bool) :
    eval (feed i o) + preload x = half + half*(x*x) := by
  cases i
  · change eval (weight o) + preload x = _
    rw [initial_weights.1,eval_const]
    rfl
  · change eval (counterWeight o) + preload x = _
    rw [initial_weights.2,eval_const]
    rfl

private theorem load_bounds (x : F) (hx : x*x ≤ 𝟙) :
    𝟘 ≤ half + half*(x*x) ∧ half + half*(x*x) ≤ 𝟙 := by
  have hp := TreeR.le_of_lt c109_half_pos
  have hn := TreeR.add_le_add hp (r84C_mul_nonneg hp (c109_mul_self_nonneg x))
  rw [zero_add] at hn
  have hu := TreeR.add_le_add_left half (TreeR.mul_le_mul_of_nonneg_left hp hx)
  rw [mul_one,c109_half_double] at hu
  exact ⟨hn,hu⟩

private theorem recover (y : F) (h : half + half*y < 𝟙 ∨ half + half*y = 𝟙) :
    y < 𝟙 ∨ y = 𝟙 := by
  let t := half + half*y
  have hd : t+t = 𝟙+y := by
    unfold t
    rw [add_add_add_comm,← right_distrib,c109_half_double,one_mul]
  rcases h with hl|he
  · have hh := TreeR.lt_trans (TreeR.add_lt_add_right t hl) (show (𝟙:F)+t < 𝟙+𝟙 by
      rw [add_comm 𝟙 t]
      exact TreeR.add_lt_add_right _ hl)
    rw [hd,add_comm 𝟙 y] at hh
    have hz := TreeR.add_lt_add_right (-(𝟙:F)) hh
    rw [add_assoc,add_assoc,add_neg_cancel,add_zero,add_zero] at hz
    exact Or.inl hz
  · change t = 𝟙 at he
    rw [he] at hd
    exact Or.inr (add_left_cancel hd.symm)

theorem unknown_load_iff_lpo (i : Bool) :
    (∀ x : F, x*x ≤ 𝟙 → Drain (eval (feed i o) + preload x)) ↔ TreeR.LPO := by
  constructor
  · intro h
    apply (ff_drp_exact_real_unit_drain_iff_lpo (K := QStar)).1
    intro y hy hb
    let x := r84C_sqrtR y
    have he : x*x = y := r84C_sqrtR_square y hy
    have hx : x*x ≤ 𝟙 := by rwa [he]
    have hg := h x hx
    rw [initial_load] at hg
    obtain ⟨hl,hu⟩ := load_bounds x hx
    have ht := (ff_drp_exact_unit_threshold hl hu).1 hg
    rw [he] at ht
    exact (ff_drp_exact_unit_threshold hy hb).2 (recover y ht)
  · intro h x hx
    rw [initial_load]
    obtain ⟨hl,hu⟩ := load_bounds x hx
    exact (ff_drp_exact_real_unit_drain_iff_lpo (K := QStar)).2 h _ hl hu

end CNNA.PaperELimit
