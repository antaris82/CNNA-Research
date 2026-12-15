import Phase3_0203.FoilLayeredEnergy
-- CL-90 (claim dff25e69b7f14ba9b880fb223c69cf54): accepted candidate PassiveLayerSupport.lean, body verbatim.

/-!
CL-90 (Paper E, EW-C1). Finite passive layers cannot extinguish an occupied listed arm
when both layer factors are nonzero (resp. apart from zero). Adopted from the ChatGPT
staging draft `knowledge/reports/PAPER_E_CANDIDATES/2026-12-14/PassiveLayerDraft.lean`;
extended by the apartness form, the exact actual read pairing, coexistence of two arms
and explicit zero-factor boundary cases.
-/

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale

/-- Path coefficient: compose the actual `ffLayerBranch` maps along a finite code/bit
path, first entry first. -/
def ffEWLayerPath {ι : Type} (c s : F) :
    List ((ι → Bool) × Bool) → (ι → F) → (ι → F)
  | [], f => f
  | entry :: rest, f =>
      ffEWLayerPath c s rest (ffLayerBranch entry.1 entry.2 c s f)

theorem ff_ew_layer_path_nil {ι : Type} (c s : F) (f : ι → F) :
    ffEWLayerPath c s [] f = f := rfl

theorem ff_ew_layer_path_cons {ι : Type} (c s : F) (entry : (ι → Bool) × Bool)
    (rest : List ((ι → Bool) × Bool)) (f : ι → F) :
    ffEWLayerPath c s (entry :: rest) f =
      ffEWLayerPath c s rest (ffLayerBranch entry.1 entry.2 c s f) := rfl

theorem ff_ew_layer_branch_nonzero {ι : Type} (code : ι → Bool)
    (bit : Bool) (c s : F) (f : ι → F) (i : ι)
    (hc : c ≠ 𝟘) (hs : s ≠ 𝟘) (hf : f i ≠ 𝟘) :
    ffLayerBranch code bit c s f i ≠ 𝟘 := by
  unfold ffLayerBranch
  by_cases h : code i = bit
  · simp only [h, ↓reduceIte]
    exact TreeR.mul_ne_zero' hc hf
  · simp only [h, ↓reduceIte]
    exact TreeR.mul_ne_zero' hs hf

theorem ff_ew_layer_path_nonzero {ι : Type} (c s : F)
    (path : List ((ι → Bool) × Bool)) (f : ι → F) (i : ι)
    (hc : c ≠ 𝟘) (hs : s ≠ 𝟘) (hf : f i ≠ 𝟘) :
    ffEWLayerPath c s path f i ≠ 𝟘 := by
  induction path generalizing f with
  | nil => exact hf
  | cons entry rest ih =>
      exact ih (ffLayerBranch entry.1 entry.2 c s f)
        (ff_ew_layer_branch_nonzero entry.1 entry.2 c s f i hc hs hf)

/-- Constructive form: apartness from zero persists. -/
theorem ff_ew_layer_branch_apart {ι : Type} (code : ι → Bool)
    (bit : Bool) (c s : F) (f : ι → F) (i : ι)
    (hc : RApart c 𝟘) (hs : RApart s 𝟘) (hf : RApart (f i) 𝟘) :
    RApart (ffLayerBranch code bit c s f i) 𝟘 := by
  unfold ffLayerBranch
  by_cases h : code i = bit
  · simp only [h, ↓reduceIte]
    exact TreeR.apart_mul hc hf
  · simp only [h, ↓reduceIte]
    exact TreeR.apart_mul hs hf

theorem ff_ew_layer_path_apart {ι : Type} (c s : F)
    (path : List ((ι → Bool) × Bool)) (f : ι → F) (i : ι)
    (hc : RApart c 𝟘) (hs : RApart s 𝟘) (hf : RApart (f i) 𝟘) :
    RApart (ffEWLayerPath c s path f i) 𝟘 := by
  induction path generalizing f with
  | nil => exact hf
  | cons entry rest ih =>
      exact ih (ffLayerBranch entry.1 entry.2 c s f)
        (ff_ew_layer_branch_apart entry.1 entry.2 c s f i hc hs hf)

/-- The actual projected read of a listed arm is the path coefficient times the arm, and
its pairing with the unit arm is exactly the path coefficient. -/
theorem ff_ew_layer_path_read_pair (p v : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L)
    (c s : F) (path : List ((Child (r248Arity k) → Bool) × Bool))
    (f : Child (r248Arity k) → F) (i : Child (r248Arity k)) (hi : InL i L) :
    B p (ffMCArm p v k i)
      (P p (ffBufferRead v k i) (ffMCArmList p v k L (ffEWLayerPath c s path f))) =
      ffEWLayerPath c s path f i := by
  rw [ff_mc_arm_list_read p v k L hL (ffEWLayerPath c s path f) i hi,
    omegaHaarCompletion_pair_scale_right]
  change ffEWLayerPath c s path f i *
    B p (ffBufferMode p v k (ffBufferWord k i TreeN.zero))
      (ffBufferMode p v k (ffBufferWord k i TreeN.zero)) = _
  rw [(ff_buffer_arm_gram p v k i).1 TreeN.zero, mul_one]

theorem ff_ew_layer_path_actual_read_nonzero (p v : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L)
    (c s : F) (path : List ((Child (r248Arity k) → Bool) × Bool))
    (f : Child (r248Arity k) → F) (i : Child (r248Arity k))
    (hi : InL i L) (hc : c ≠ 𝟘) (hs : s ≠ 𝟘) (hf : f i ≠ 𝟘) :
    P p (ffBufferRead v k i)
      (ffMCArmList p v k L (ffEWLayerPath c s path f)) ≠ Z p := by
  intro hz
  have hh := ff_ew_layer_path_read_pair p v k L hL c s path f i hi
  rw [hz, omegaHaarCompletion_pair_zero_right] at hh
  exact ff_ew_layer_path_nonzero c s path f i hc hs hf hh.symm

/-- Coexistence: two initially occupied listed arms both remain present in the actual
reads at every finite leaf (in particular for distinct arms). -/
theorem ff_ew_layer_path_two_arms_coexist (p v : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L)
    (c s : F) (path : List ((Child (r248Arity k) → Bool) × Bool))
    (f : Child (r248Arity k) → F) (i j : Child (r248Arity k))
    (hi : InL i L) (hj : InL j L) (hc : c ≠ 𝟘) (hs : s ≠ 𝟘)
    (hfi : f i ≠ 𝟘) (hfj : f j ≠ 𝟘) :
    P p (ffBufferRead v k i)
        (ffMCArmList p v k L (ffEWLayerPath c s path f)) ≠ Z p ∧
      P p (ffBufferRead v k j)
        (ffMCArmList p v k L (ffEWLayerPath c s path f)) ≠ Z p :=
  ⟨ff_ew_layer_path_actual_read_nonzero p v k L hL c s path f i hi hc hs hfi,
    ff_ew_layer_path_actual_read_nonzero p v k L hL c s path f j hj hc hs hfj⟩

/-- Boundary: with a zero off-code factor one layer extinguishes the arm. -/
theorem ff_ew_layer_branch_zero_off_factor {ι : Type} (code : ι → Bool)
    (bit : Bool) (c : F) (f : ι → F) (i : ι) (h : code i ≠ bit) :
    ffLayerBranch code bit c 𝟘 f i = 𝟘 := by
  unfold ffLayerBranch
  simp only [h, ↓reduceIte]
  exact zero_mul _

/-- Boundary: with a zero on-code factor one layer extinguishes the arm. -/
theorem ff_ew_layer_branch_zero_on_factor {ι : Type} (code : ι → Bool)
    (bit : Bool) (s : F) (f : ι → F) (i : ι) (h : code i = bit) :
    ffLayerBranch code bit 𝟘 s f i = 𝟘 := by
  unfold ffLayerBranch
  simp only [h, ↓reduceIte]
  exact zero_mul _

/-- Boundary on the actual read: a zero factor on the arm's branch gives the zero read
after one layer, whatever the initial coefficient. -/
theorem ff_ew_layer_zero_factor_actual_read (p v : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L) (c : F)
    (code : Child (r248Arity k) → Bool) (bit : Bool)
    (f : Child (r248Arity k) → F) (i : Child (r248Arity k)) (hi : InL i L)
    (h : code i ≠ bit) :
    P p (ffBufferRead v k i)
      (ffMCArmList p v k L (ffEWLayerPath c 𝟘 [(code, bit)] f)) = Z p := by
  rw [ff_mc_arm_list_read p v k L hL _ i hi]
  change S p (ffLayerBranch code bit c 𝟘 f i) _ = Z p
  rw [ff_ew_layer_branch_zero_off_factor code bit c f i h,
    omegaHaarCompletion_scale_zero]

end LocalStar.Rootless
