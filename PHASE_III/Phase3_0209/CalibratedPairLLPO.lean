import Phase3_0209.PairLLPO
import Phase3_0198.GenesisDRPRecordLogic
import Phase3_0204.FoilSkyLogicalCalibration
-- CL-43 (claim 8e990f6409d54fc9909ff61bde155aeb): accepted candidate CalibratedPairLLPO.lean, body verbatim (intra-candidate import renamed to the integrated module name).

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "F" => TreeR QStar

theorem cl43_record_calibrated_pair (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (n : TreeN) (x y : F) :
    ffDRPRecordE p g TreeN.one x y n false = ffDRPLogicalRecord p g n x ∧
    ffDRPRecordE p g TreeN.one x y n true = ffDRPLogicalRecord p g n y := by
  have hp : TreeN.PathLE g.arity TreeN.one := h.symm ▸ TreeN.zero_le _
  obtain ⟨hl,hr⟩ := ff_drp_source_calibrated_register_energy p g h TreeN.one hp x y n
  exact ⟨hl.trans (ff_logic_record_formula p g h n x).symm,
    hr.trans (ff_logic_record_formula p g h n y).symm⟩

theorem cl43_record_product_iff (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero)
    (n : TreeN) (x y : F) :
    ffDRPRecordE p g TreeN.one x y n false * ffDRPRecordE p g TreeN.one x y n true = 𝟘 ↔ x*y = 𝟘 := by
  obtain ⟨hl,hr⟩ := cl43_record_calibrated_pair p g h n x y
  rw [hl,hr]
  exact cl43_product_zero_of_zero_reflection x y _ _
    (ff_logic_record_zero_iff p g h n x) (ff_logic_record_zero_iff p g h n y)

theorem cl43_record_mutual_exclusion (p : N) (g : FFLateralSite)
    (n : TreeN) (x y : F) :
    ffDRPRecordE p g TreeN.one x y n false * ffDRPRecordE p g TreeN.one x y n true = 𝟘 ↔
      ¬ (𝟘 < ffDRPRecordE p g TreeN.one x y n false ∧ 𝟘 < ffDRPRecordE p g TreeN.one x y n true) := by
  apply cl43_product_zero_iff_not_both_positive
  · exact omegaHaarCompletion_energy_nonneg p _
  · exact omegaHaarCompletion_energy_nonneg p _

theorem cl43_record_zero_source (p : N) (g : FFLateralSite) (h : g.arity = TreeN.zero) (n : TreeN) :
    let l := ffDRPRecordE p g TreeN.one 𝟘 𝟘 n false
    let r := ffDRPRecordE p g TreeN.one 𝟘 𝟘 n true
    (l = 𝟘 ∧ r = 𝟘) ∧ ¬ FFDRPExactlyOne (𝟘 < l) (𝟘 < r) := by
  dsimp only
  obtain ⟨hl,hr⟩ := cl43_record_calibrated_pair p g h n 𝟘 𝟘
  have hz := (ff_logic_record_zero_iff p g h n 𝟘).mpr rfl
  rw [hl,hr,hz]
  exact ⟨⟨rfl,rfl⟩,fun e => e.elim (fun h => TreeR.lt_irrefl _ h.1)
    (fun h => TreeR.lt_irrefl _ h.1)⟩

theorem cl43_record_zero_disjunction_iff (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (n : TreeN) :
    (∀ x y : F,
      ffDRPRecordE p g TreeN.one x y n false * ffDRPRecordE p g TreeN.one x y n true = 𝟘 →
      ffDRPRecordE p g TreeN.one x y n false = 𝟘 ∨ ffDRPRecordE p g TreeN.one x y n true = 𝟘) ↔
      CL43PairLLPO := by
  apply cl43_calibrated_zero_disjunction
    (fun x y => ffDRPRecordE p g TreeN.one x y n false)
    (fun x y => ffDRPRecordE p g TreeN.one x y n true)
  · intro x y
    rw [(cl43_record_calibrated_pair p g h n x y).1]
    exact ff_logic_record_zero_iff p g h n x
  · intro x y
    rw [(cl43_record_calibrated_pair p g h n x y).2]
    exact ff_logic_record_zero_iff p g h n y

theorem cl43_record_exclusion_to_zero_iff (p : N) (g : FFLateralSite)
    (h : g.arity = TreeN.zero) (n : TreeN) :
    (∀ x y : F,
      ¬ (𝟘 < ffDRPRecordE p g TreeN.one x y n false ∧ 𝟘 < ffDRPRecordE p g TreeN.one x y n true) →
      ffDRPRecordE p g TreeN.one x y n false = 𝟘 ∨ ffDRPRecordE p g TreeN.one x y n true = 𝟘) ↔
      CL43PairLLPO := by
  rw [← cl43_record_zero_disjunction_iff p g h n]
  constructor
  · intro step x y hz
    exact step x y ((cl43_record_mutual_exclusion p g n x y).mp hz)
  · intro step x y hn
    exact step x y ((cl43_record_mutual_exclusion p g n x y).mpr hn)

theorem cl43_sky_defect_zero_disjunction_iff :
    (∀ x y : F, ffSkyScalarDefect x * ffSkyScalarDefect y = 𝟘 →
      ffSkyScalarDefect x = 𝟘 ∨ ffSkyScalarDefect y = 𝟘) ↔ CL43PairLLPO :=
  cl43_calibrated_zero_disjunction (fun x _ => ffSkyScalarDefect x) (fun _ y => ffSkyScalarDefect y)
    (fun x _ => ff_sky_defect_zero_iff x) (fun _ y => ff_sky_defect_zero_iff y)

def cl43SkyPairing (p : N) (k : TreeN) (i : Child (r248Arity k)) (ρ : R248Word k) (x : F) : F :=
    r176TwistedPair p (r165ProjectorReflection p (p3dProjector p k (i::ρ) TreeN.one))
      (r175Embed p (p3fFrame4 p k i ρ) (ffSkyQuadratic 𝟙 𝟘 𝟘 𝟘))
      (r175Embed p (p3fFrame4 p k i ρ) (ffSkyQuadratic 𝟙 𝟘 x 𝟘))

theorem cl43_sky_pairing_nonneg (p : N) (k : TreeN) (i : Child (r248Arity k)) (ρ : R248Word k)
    (x : F) : 𝟘 ≤ cl43SkyPairing p k i ρ x := by
  unfold cl43SkyPairing
  rw [ff_sky_scalar_calibration]
  have h := TreeR.add_le_add (omegaReal_square_nonneg x) (omegaReal_square_nonneg x)
  rw [zero_add] at h
  exact h

theorem cl43_sky_pairing_zero (p : N) (k : TreeN) (i : Child (r248Arity k)) (ρ : R248Word k)
    (x : F) : cl43SkyPairing p k i ρ x = 𝟘 ↔ x = 𝟘 := by
  unfold cl43SkyPairing
  rw [ff_sky_scalar_calibration]
  constructor
  · intro hz
    apply (ff_sky_defect_zero_iff x).mp
    apply TreeR.eq_of_not_apart
    intro ha
    have hnon : 𝟘 ≤ ffSkyScalarDefect x := omegaReal_square_nonneg x
    have hp : 𝟘 < ffSkyScalarDefect x :=
      ha.elim (fun h => (TreeR.not_lt_of_le hnon h).elim) id
    have hle := TreeR.add_le_add_left (ffSkyScalarDefect x) hnon
    rw [add_zero,hz] at hle
    exact TreeR.not_lt_of_le hle hp
  · intro h
    rw [(ff_sky_defect_zero_iff x).mpr h,zero_add]

theorem cl43_sky_pairing_zero_disjunction_iff (p : N) (k : TreeN)
    (i : Child (r248Arity k)) (ρ : R248Word k) :
    (∀ x y : F, cl43SkyPairing p k i ρ x * cl43SkyPairing p k i ρ y = 𝟘 →
      cl43SkyPairing p k i ρ x = 𝟘 ∨ cl43SkyPairing p k i ρ y = 𝟘) ↔ CL43PairLLPO :=
  cl43_calibrated_zero_disjunction (fun x _ => cl43SkyPairing p k i ρ x) (fun _ y => cl43SkyPairing p k i ρ y)
    (fun x _ => cl43_sky_pairing_zero p k i ρ x) (fun _ y => cl43_sky_pairing_zero p k i ρ y)

theorem cl43_sky_pairing_mutual_exclusion (p : N) (k : TreeN)
    (i : Child (r248Arity k)) (ρ : R248Word k) (x y : F) :
    cl43SkyPairing p k i ρ x * cl43SkyPairing p k i ρ y = 𝟘 ↔
      ¬ (𝟘 < cl43SkyPairing p k i ρ x ∧ 𝟘 < cl43SkyPairing p k i ρ y) :=
  cl43_product_zero_iff_not_both_positive _ _ (cl43_sky_pairing_nonneg p k i ρ x)
    (cl43_sky_pairing_nonneg p k i ρ y)

end LocalStar.Rootless
