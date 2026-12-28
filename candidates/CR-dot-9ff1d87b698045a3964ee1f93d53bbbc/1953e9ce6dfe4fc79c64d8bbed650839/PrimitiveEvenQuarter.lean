import ActualEvenDistance
import PrimitiveStarParity

open CSR CRing TreeR
namespace LocalStar.Rootless.PrimitiveEvenQuarter
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "Cut" => OmegaHaarAnchorIndex
local notation "J" k => Child (r248Arity k)
local notation "B" => omegaHaarCompletion_pair
local notation "V" => StarCompression.visible
local notation "u" => StarCompression.gain
local notation "s" => TreeN.succ

def doubleCuts (p : N) (k m : TreeN) : List Cut :=
    PrimitiveStarParity.turnCuts p k m ++ PrimitiveStarParity.turnCuts p k m

def repeatedCuts (p : N) (k m : TreeN) : TreeN → List Cut
    | [] => []
    | _::n => repeatedCuts p k m n ++ doubleCuts p k m

theorem run_append (p : N) (w v : List Cut) (x : H p) :
    p3psWord p (w++v) x = p3psWord p v (p3psWord p w x) := by
    unfold p3psWord
    rw [List.foldl_append]

theorem run_repeated (p : N) (k m n : TreeN) (x : H p) :
    p3psWord p (repeatedCuts p k m n) x = UnaryPath.iterate (ActualEvenMode.doubleStep p k m) n x := by
    induction n with
    | nil => rfl
    | cons i n ih =>
      cases i
      rw [repeatedCuts,run_append,ih,doubleCuts,PrimitiveStarParity.primitive_two_turns]
      rfl

def quarterCuts (p : N) (k m : TreeN) : List Cut :=
    repeatedCuts p k m (s (RationalQuarterCrossing.quarterIndex (AdjacentEvenQuarter.doubleCos (u k m))))

theorem quarter_on_plane (p : N) (k m : TreeN) (hkm : TreeN.PathLT k m) (f : (J k) → F)
    (hwidth : AdjacentEvenQuarter.eight (u k m) ≤ 𝟙) :
    r73HaarSqDist p (p3psWord p (quarterCuts p k m) (V p k f)) (ActualEvenDistance.eta p k m f) ≤
      ofQ (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.eight (u k m)))) * B p (V p k f) (V p k f) := by
    unfold quarterCuts
    rw [run_repeated]
    exact ActualEvenDistance.quarter_on_plane p k m hkm f hwidth

theorem quarter_adjacent (p : N) (k : TreeN) (hk : TreeN.PathLE TreeN.one k) (f : (J k) → F) :
    r73HaarSqDist p (p3psWord p (quarterCuts p k (s k)) (V p k f)) (ActualEvenDistance.eta p k (s k) f) ≤
      ofQ (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.eight (AdjacentEvenQuarter.gain (r249P k))))) * B p (V p k f) (V p k f) := by
    have h := quarter_on_plane p k (s k) (TreeN.lt_succ_self k) f (ActualEvenDistance.adjacent_width k hk)
    rw [ActualEvenMode.adjacent_gain] at h
    exact h

end LocalStar.Rootless.PrimitiveEvenQuarter
