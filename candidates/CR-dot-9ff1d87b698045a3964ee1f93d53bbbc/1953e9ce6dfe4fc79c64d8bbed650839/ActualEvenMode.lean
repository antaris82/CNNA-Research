import EvenPlaneCoordinates
import Phase3_0220.CL218NativeCompoundFrame

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ActualEvenMode
open PolyId
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Q" => QStar
local notation "J" k => Child (r248Arity k)
local notation "P" => omegaHaarCompletion_reminimize
local notation "S" => omegaHaarCompletion_scale
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "V" => StarCompression.visible
local notation "E" => StarCompression.star
local notation "T" => StarCompression.turn
local notation "u" => StarCompression.gain
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ

def mode (p : N) (k m : TreeN) (f : (J k) → F) (z : Q × Q) : H p :=
    A p (S p (ofQ z.1) (V p k f)) (S p (ofQ z.2) (E p k m (V p k f)))

theorem mode_step (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) (z : Q × Q) :
    T p k m (mode p k m f z) = mode p k m f (EvenPlaneCoordinates.stepMode (u k m) z) := by
    have h := NativeCompoundFrame.turn_mode_actions p k m (V p k f) (ofQ (u k m))
      (StarCompression.visible_fixed p k f) (StarCompression.compression p k m hkm f)
    unfold mode
    rw [NativeCompoundFrame.turn_add,NativeCompoundFrame.turn_scale,NativeCompoundFrame.turn_scale,h.1,h.2]
    apply omegaHaarCompletion_pair_ext p
    intro w
    repeat first | rw [omegaHaarCompletion_pair_add_right] | rw [omegaHaarCompletion_pair_scale_right]
    unfold EvenPlaneCoordinates.stepMode EvenPlaneCoordinates.four AdjacentEvenQuarter.twice
    repeat first | rw [ofQ_add] | rw [ofQ_mul] | rw [ofQ_neg] | rw [ofQ_one]
    have ht : omegaRealTwo = (𝟙 : F)+𝟙 := by
      have hh := omegaRealTwo_mul_eq_add (𝟙 : F)
      rw [mul_one] at hh
      exact hh
    rw [ht]
    let L := PE.var o
    let X := PE.var TreeN.one
    let Y := PE.var TreeN.two
    let K := PE.var (s TreeN.two)
    let M := PE.var (s (s TreeN.two))
    let Two := PE.one+PE.one
    have cert : polyCheck
      (X*(((Two*Two*L + -Two)+PE.one)*K + (-Two)*M) + Y*((Two*L)*K + (PE.one + -Two)*M))
      ((((L+L)+(L+L)+ -PE.one)*X+(L+L)*Y)*K + (-(X+X)+ -Y)*M) = true := by decide +kernel
    exact polyCheck_sound (ρ := lookup [ofQ (u k m),ofQ z.1,ofQ z.2,B p w (V p k f),B p w (E p k m (V p k f))]) cert

theorem adjacent_gain (k : TreeN) : u k (s k) = AdjacentEvenQuarter.gain (r249P k) := by
    unfold StarCompression.gain AdjacentEvenQuarter.gain
    have h : r249P (s k) + -r249P k = (𝟙 : Q) := by
      change (𝟙+r249P k) + -r249P k = 𝟙
      rw [add_sub_cancel_right]
    rw [h,one_mul]
    change inv (r249P k)*inv (r249P k) = inv (r249P k*r249P k)
    have hp : r249P k ≠ 𝟘 := TField.natCast_succ_ne_zero (s k)
    exact (TOField.inv_mul_distrib hp hp).symm

def doubleStep (p : N) (k m : TreeN) (x : H p) := T p k m (T p k m x)

def coordEmbed (p : N) (k m : TreeN) (f : (J k) → F) (z : Q × Q) : H p :=
    mode p k m f (EvenPlaneCoordinates.embed (u k m) z)

theorem double_mode (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) (z : Q × Q) :
    doubleStep p k m (coordEmbed p k m f z) =
      coordEmbed p k m f (RationalQuarterCrossing.step (AdjacentEvenQuarter.doubleCos (u k m)) z) := by
    unfold doubleStep coordEmbed
    rw [mode_step p k m hkm,mode_step p k m hkm,EvenPlaneCoordinates.double_mode]

theorem embed_initial (p : N) (k m : TreeN) (f : (J k) → F) :
    coordEmbed p k m f (𝟙,𝟘) = V p k f := by
    unfold coordEmbed mode
    rw [EvenPlaneCoordinates.embed_initial,ofQ_one,ofQ_zero,omegaHaarCompletion_scale_one,
      omegaHaarCompletion_scale_zero,omegaHaarCompletion_add_zero]

theorem orbit_bind (p : N) (k m : TreeN) (hkm : TreeN.PathLE k m) (f : (J k) → F) (n : TreeN) :
    UnaryPath.iterate (doubleStep p k m) n (V p k f) =
      coordEmbed p k m f (RationalQuarterCrossing.orbit (AdjacentEvenQuarter.doubleCos (u k m)) n (𝟙,𝟘)) := by
    induction n with
    | nil => exact (embed_initial p k m f).symm
    | cons i n ih =>
      cases i
      change doubleStep p k m (UnaryPath.iterate (doubleStep p k m) n (V p k f)) =
        coordEmbed p k m f (RationalQuarterCrossing.step (AdjacentEvenQuarter.doubleCos (u k m))
          (RationalQuarterCrossing.orbit (AdjacentEvenQuarter.doubleCos (u k m)) n (𝟙,𝟘)))
      rw [ih,double_mode p k m hkm]

end LocalStar.Rootless.ActualEvenMode
