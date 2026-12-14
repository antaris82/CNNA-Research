import Phase3_0202.FoilMultiChannelSpectrum
import Phase3_0201.FoilO4GlobalClock
import Phase3_0201.FoilR249SiblingRotations

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless
open PolyId

local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "D" => omegaHaarCompletion_difference
local notation "A" => omegaHaarCompletion_add
local notation "Z" => omegaHaarCompletion_zero
local notation "K" => omegaHaarCompletion_commutator
local notation "E" => omegaHaarCompletion_energy
local notation "V" => ffMCSibV
local notation "L" => ffGapAdjacent

def ffEWSiblingCompression (p : N) (k : TreeN) (i : Child (r248Arity k)) (x : H p) : H p :=
    P p (r249Base p k) (P p (ffMCSibCut p k i) x)

def ffEWSiblingCrossQ (k : TreeN) : QStar :=
    -((inv (r249P k)*inv (r249P k))*inv (r249P k))

theorem ff_ew_sibling_cross_coefficient (k : TreeN) :
    L k * (-inv (r249M k)) = ffEWSiblingCrossQ k := by
  rw [mul_neg,ffEWSiblingCrossQ]
  apply congrArg Neg.neg
  rw [ff_foil_adjacent_native_lambda]
  calc
    _ = (inv (r249P k)*inv (r249P k)) *
        (inv (r249P k)*(inv (r249M k)*r249M k)) := by
      let a := PE.var o
      let b := PE.var TreeN.one
      let d := PE.var (TreeN.succ TreeN.one)
      have h : polyCheck (((a*a)*(b*a))*d) ((a*a)*(a*(d*b))) = true := by decide +kernel
      exact polyCheck_sound (ρ := lookup [inv (r249P k),r249M k,inv (r249M k)]) h
    _ = _ := by
      rw [inv_mul_cancel' (TField.natCast_succ_ne_zero (K := QStar) k),mul_one]

theorem ff_ew_sibling_compression_self (p : N) (k : TreeN)
    (i : Child (r248Arity k)) :
    ffEWSiblingCompression p k i (V p k i) = S p (ofQ (L k)) (V p k i) := by
  unfold ffEWSiblingCompression
  rw [ff_mc_sibling_compressed,r249_amp_selected,mul_one]

theorem ff_ew_sibling_compression_cross (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    ffEWSiblingCompression p k i (V p k j) =
      S p (ofQ (ffEWSiblingCrossQ k)) (V p k i) := by
  unfold ffEWSiblingCompression
  rw [ff_mc_sibling_compressed,r249_amp_other k j i h,ff_ew_sibling_cross_coefficient]

theorem ff_ew_sibling_compression_scale (p : N) (k : TreeN)
    (i : Child (r248Arity k)) (a : F) (x : H p) :
    ffEWSiblingCompression p k i (S p a x) = S p a (ffEWSiblingCompression p k i x) := by
  unfold ffEWSiblingCompression
  rw [omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]

theorem ff_ew_sibling_visible_gram (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    B p (V p k i) (V p k j) = ofQ (-inv (r249M k)) := by
  change B p (r249Block p k [] (r249Amplitude k i)) (r249Eval p k [] j) = _
  rw [r249_eval_pair p k [] j _ (r249_amp_balanced k i),
      r249_amp_other k i j (Ne.symm h)]

theorem ff_ew_sibling_order_reads (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    B p (V p k i) (ffEWSiblingCompression p k i
      (ffEWSiblingCompression p k j (V p k j))) =
        ofQ (L k) * ofQ (ffEWSiblingCrossQ k) ∧
    B p (V p k i) (ffEWSiblingCompression p k j
      (ffEWSiblingCompression p k i (V p k j))) =
        (ofQ (ffEWSiblingCrossQ k)*ofQ (ffEWSiblingCrossQ k)) *
          ofQ (-inv (r249M k)) := by
  constructor
  · rw [ff_ew_sibling_compression_self,ff_ew_sibling_compression_scale,
      ff_ew_sibling_compression_cross p k i j h,
      omegaHaarCompletion_scale_mul,omegaHaarCompletion_pair_scale_right,
      r249_eval_unit,mul_one]
  · rw [ff_ew_sibling_compression_cross p k i j h,ff_ew_sibling_compression_scale,
      ff_ew_sibling_compression_cross p k j i (Ne.symm h),
      omegaHaarCompletion_scale_mul,omegaHaarCompletion_pair_scale_right,
      ff_ew_sibling_visible_gram p k i j h]

private theorem ew_eta_eval (p : N) (k : TreeN) (i : Child (r248Arity k)) :
    r249Eta p k [i] = V p k i := by
  rw [r249_eta_cons]
  change A p (S p _ (Z p)) (V p k i) = V p k i
  rw [omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]

theorem ff_ew_sibling_generator_dark (p : N) (k : TreeN) (i : Child (r248Arity k)) :
    P p (r249Base p k) (K p (r249Base p k) (ffMCSibCut p k i) (V p k i)) = Z p := by
  unfold omegaHaarCompletion_commutator
  rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,
      r249_eval_fixed p k [] i]
  exact (omegaHaarCompletion_difference_zero_iff p _ _).mpr rfl

theorem ff_ew_sibling_generator_cross (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    K p (r249Base p k) (ffMCSibCut p k i) (V p k j) =
      S p (ofQ (-inv (r249M k)))
        (K p (r249Base p k) (ffMCSibCut p k i) (V p k i)) := by
  let d := K p (r249Base p k) (ffMCSibCut p k i) (V p k i)
  have hz : B p d (V p k j) = 𝟘 := by
    calc
      _ = B p d (P p (r249Base p k) (V p k j)) :=
        congrArg (B p d) (r249_eval_fixed p k [] j).symm
      _ = B p (P p (r249Base p k) d) (V p k j) :=
        (omegaHaarCompletion_reminimize_selfAdjoint p (r249Base p k) d (V p k j)).symm
      _ = 𝟘 := by
        change B p (P p (r249Base p k)
          (K p (r249Base p k) (ffMCSibCut p k i) (V p k i))) (V p k j) = _
        rw [ff_ew_sibling_generator_dark,omegaHaarCompletion_pair_zero_left]
  have hk := ff_o4_global_commutator_two_modes p k i (V p k j)
  change K p (r249Base p k) (ffMCSibCut p k i) (V p k j) =
    D p (S p (B p (r249Eta p k [i]) (V p k j))
      (K p (r249Base p k) (ffMCSibCut p k i) (r249Eta p k [i])))
      (S p (B p (K p (r249Base p k) (ffMCSibCut p k i) (r249Eta p k [i])) (V p k j))
        (r249Eta p k [i])) at hk
  rw [ew_eta_eval] at hk
  change K p (r249Base p k) (ffMCSibCut p k i) (V p k j) =
    D p (S p (B p (V p k i) (V p k j)) d) (S p (B p d (V p k j)) (V p k i)) at hk
  rw [hk,ff_ew_sibling_visible_gram p k i j h,hz,omegaHaarCompletion_scale_zero]
  apply omegaHaarCompletion_pair_ext p
  intro t
  rw [omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_zero_right,
      neg_zero,add_zero]

theorem ff_ew_sibling_generator_cross_energy (p : N) (k : TreeN)
    (i j : Child (r248Arity k)) (h : i ≠ j) :
    E p (K p (r249Base p k) (ffMCSibCut p k i) (V p k j)) =
      (ofQ (-inv (r249M k))*ofQ (-inv (r249M k))) *
        ofQ (ffAngleEnergyQ (L k)) := by
  have he := (ff_o4_visible_unit_attains p k i).2
  change E p (K p (r249Base p k) (ffMCSibCut p k i) (r249Eta p k [i])) =
    ofQ (ffAngleEnergyQ (L k)) at he
  rw [ew_eta_eval] at he
  rw [ff_ew_sibling_generator_cross p k i j h,omegaHaarCompletion_energy_scale,he]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_ew_sibling_cross_coefficient
#print axioms LocalStar.Rootless.ff_ew_sibling_compression_cross
#print axioms LocalStar.Rootless.ff_ew_sibling_order_reads
#print axioms LocalStar.Rootless.ff_ew_sibling_generator_cross
#print axioms LocalStar.Rootless.ff_ew_sibling_generator_cross_energy
