import DotPositiveEffectLimit
import DotSameInstrumentMix

open CSR CRing TField TOField TreeR ListOps LocalStar LocalStar.Rootless
open CNNA.PaperERegeneration CNNA.DotPositiveEffectLimit
namespace CNNA.DotHiddenEffectMixture

local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
local notation "N" => OmegaNode o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "Sum" => SComplex.sumRL
local notation "J" => c109Half

def averageEffect {I : Type} (p : N) (w : I → F) (L : I → H p → H p) (x : H p) : List I → H p
  | [] => Z p
  | i::l => A p (S p (w i) (L i x)) (averageEffect p w L x l)

theorem average_pair {I : Type} (p : N) (l : List I) (w : I → F) (L : I → H p → H p)
    (x y : H p) : B p x (averageEffect p w L y l) = Sum l (fun i => w i*B p x (L i y)) := by
  induction l with
  | nil => exact omegaHaarCompletion_pair_zero_right p _
  | cons i l ih =>
    rw [averageEffect,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_scale_right,ih]
    rfl

theorem convex_effect {I : Type} (p : N) (l : List I) (w : I → F) (L : I → H p → H p)
    (h : ∀ i, InL i l → Effect p (L i)) (hw : ∀ i, InL i l → 𝟘 ≤ w i) (hn : Sum l w = 𝟙) :
    Effect p (fun x => averageEffect p w L x l) := by
  constructor
  · intro x y
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_add_right,average_pair,average_pair,average_pair,← SComplex.sumRL_add]
    apply SComplex.sumRL_congr l
    intro i hi
    rw [(h i hi).add,omegaHaarCompletion_pair_add_right,left_distrib]
  · intro t x
    apply omegaHaarCompletion_pair_ext p
    intro z
    rw [omegaHaarCompletion_pair_scale_right,average_pair,average_pair,← SComplex.sumRL_mul_left]
    apply SComplex.sumRL_congr l
    intro i hi
    rw [(h i hi).scale,omegaHaarCompletion_pair_scale_right,mul_left_comm]
  · intro x y
    rw [omegaHaarCompletion_pair_comm p _ y,average_pair,average_pair]
    apply SComplex.sumRL_congr l
    intro i hi
    rw [(h i hi).symmetric,omegaHaarCompletion_pair_comm p (L i x) y]
  · intro x
    rw [average_pair]
    exact SComplex.sumRL_nonneg l (fun i hi => CNNA.DotActiveDetector.prod_nonneg (hw i hi) ((h i hi).lower x))
  · intro x
    rw [average_pair]
    have hb := SComplex.sumRL_le (f:=fun i => w i*B p x (L i x)) (g:=fun i => w i*B p x x) l
      (fun i hi => TreeR.mul_le_mul_of_nonneg_left (hw i hi) ((h i hi).upper x))
    have he : Sum l (fun i => w i*B p x x) = B p x x := by
      have hh := SComplex.sumRL_congr l (f:=fun i => w i*B p x x) (g:=fun i => B p x x*w i)
        (fun i _ => mul_comm _ _)
      rw [hh,SComplex.sumRL_mul_left,hn,mul_one]
    rw [he] at hb
    exact hb

theorem actual_hidden_effect_cap {I : Type} (p : N) (g : FFLateralSite) (l : List I) (w : I → F)
    (L : I → H p → H p)
    (h : ∀ i, InL i l → Effect p (L i)) (hw : ∀ i, InL i l → 𝟘 ≤ w i) (hn : Sum l w = 𝟙)
    (dark : Sum l (fun i => w i*B p (ffDRPPhaseReady p g) (L i (ffDRPPhaseReady p g))) = 𝟘) :
    J*Sum l (fun i => w i*B p (CNNA.PaperERegeneration.Control.partialCell p g)
      (L i (CNNA.PaperERegeneration.Control.partialCell p g))) + J*J ≤ 𝟙 := by
  have he := actual_effect_cap p g (fun x => averageEffect p w L x l) (convex_effect p l w L h hw hn)
    ((average_pair p l w L _ _).trans dark)
  rw [average_pair] at he
  exact he

end CNNA.DotHiddenEffectMixture
