import Phase3_0203.FoilLayeredEnergy

open CSR CRing TField TOField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "Z" => omegaHaarCompletion_zero
local notation "S" => omegaHaarCompletion_scale

def ffEWLayerPath {ι : Type} (c s : F) :
    List ((ι → Bool) × Bool) → (ι → F) → (ι → F)
  | [], f => f
  | entry :: rest, f =>
      ffEWLayerPath c s rest (ffLayerBranch entry.1 entry.2 c s f)

theorem ff_ew_layer_branch_nonzero {ι : Type} (code : ι → Bool)
    (bit : Bool) (c s : F) (f : ι → F) (i : ι)
    (hc : c ≠ 𝟘) (hs : s ≠ 𝟘) (hf : f i ≠ 𝟘) :
    ffLayerBranch code bit c s f i ≠ 𝟘 := by
  unfold ffLayerBranch
  by_cases h : code i = bit
  · rw [if_pos h]
    exact TreeR.mul_ne_zero' hc hf
  · rw [if_neg h]
    exact TreeR.mul_ne_zero' hs hf

theorem ff_ew_layer_path_nonzero {ι : Type} (c s : F)
    (path : List ((ι → Bool) × Bool)) (f : ι → F) (i : ι)
    (hc : c ≠ 𝟘) (hs : s ≠ 𝟘) (hf : f i ≠ 𝟘) :
    ffEWLayerPath c s path f i ≠ 𝟘 := by
  induction path generalizing f with
  | nil => exact hf
  | cons entry rest ih =>
      change ffEWLayerPath c s rest
        (ffLayerBranch entry.1 entry.2 c s f) i ≠ 𝟘
      exact ih (ffLayerBranch entry.1 entry.2 c s f)
        (ff_ew_layer_branch_nonzero entry.1 entry.2 c s f i hc hs hf)

theorem ff_ew_layer_path_actual_read_nonzero (p v : N) (k : TreeN)
    (L : List (Child (r248Arity k))) (hL : NodupL L)
    (c s : F) (path : List ((Child (r248Arity k) → Bool) × Bool))
    (f : Child (r248Arity k) → F) (i : Child (r248Arity k))
    (hi : InL i L) (hc : c ≠ 𝟘) (hs : s ≠ 𝟘) (hf : f i ≠ 𝟘) :
    P p (ffBufferRead v k i)
      (ffMCArmList p v k L (ffEWLayerPath c s path f)) ≠ Z p := by
  intro hz
  rw [ff_mc_arm_list_read p v k L hL (ffEWLayerPath c s path f) i hi] at hz
  have hh := congrArg (B p (ffMCArm p v k i)) hz
  rw [omegaHaarCompletion_pair_scale_right,
      omegaHaarCompletion_pair_zero_right] at hh
  change ffEWLayerPath c s path f i *
    B p (ffBufferMode p v k (ffBufferWord k i TreeN.zero))
      (ffBufferMode p v k (ffBufferWord k i TreeN.zero)) = 𝟘 at hh
  rw [(ff_buffer_arm_gram p v k i).1 TreeN.zero,mul_one] at hh
  exact ff_ew_layer_path_nonzero c s path f i hc hs hf hh

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_layer_branch_nonzero
#print axioms LocalStar.Rootless.ff_ew_layer_path_nonzero
#print axioms LocalStar.Rootless.ff_ew_layer_path_actual_read_nonzero
