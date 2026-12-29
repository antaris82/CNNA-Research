import NativeMixOrbit

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.NativeMixBinding
open ConjugateCompiler NativeMixOrbit NativeMixEntry NativeMixTurn

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Edge" => OmegaOrientedEdge TreeN.zero
local notation "F" => TreeR QStar
local notation "Cut" => OmegaHaarAnchorIndex
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "J" b => Child (r248Arity b)
local notation "run" => PrimitiveConjugateMark.run
local notation "d" => r86C_haarDist
local notation "cap" => MarkerModulus.precision
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale

def sourceMark (v : N) (b : TreeN) (j : J b) : Mark :=
    ⟨(v,j.idx),[r249Base v b]⟩
def targetMark (e : Edge) : Mark := ⟨e,[]⟩

theorem sibling_pair (p v : N) (b : TreeN) (i j : J b) (h : i ≠ j) :
    B p (normal p (sourceMark v b j)) (normal p (targetMark (v,i.idx))) =
      ofQ (siblingBeta b) := by
    change B p (run p [r249Base v b] (U p (v,j.idx))) (U p (v,i.idx)) = _
    rw [omegaHaarCompletion_pair_comm]
    exact sibling_entry p v b i j h

theorem child_pair (p v : N) (b : TreeN) (j c : J b) :
    B p (normal p (sourceMark v b j)) (normal p (targetMark (omegaStep TreeN.zero v j.idx,c.idx))) =
      ofQ (childBeta b) := by
    change B p (run p [r249Base v b] (U p (v,j.idx))) (U p (omegaStep TreeN.zero v j.idx,c.idx)) = _
    rw [omegaHaarCompletion_pair_comm]
    exact child_entry p v b j c

theorem sibling_orbit (p v : N) (b : TreeN) (i j : J b) (h : i ≠ j) (n : TreeN) (z : QStar × QStar) :
    let g := sourceMark v b j
    let l := targetMark (v,i.idx)
    let beta := siblingBeta b
    program p (repeats g l n) (NativeMixOrbit.embed p (normal p g) (normal p l) beta z) =
      NativeMixOrbit.embed p (normal p g) (normal p l) beta (RationalQuarterCrossing.orbit (cosine beta) n z) :=
    orbit_bind p _ _ _ (sibling_pair p v b i j h) n z

theorem child_orbit (p v : N) (b : TreeN) (j c : J b) (n : TreeN) (z : QStar × QStar) :
    let g := sourceMark v b j
    let l := targetMark (omegaStep TreeN.zero v j.idx,c.idx)
    let beta := childBeta b
    program p (repeats g l n) (NativeMixOrbit.embed p (normal p g) (normal p l) beta z) =
      NativeMixOrbit.embed p (normal p g) (normal p l) beta (RationalQuarterCrossing.orbit (cosine beta) n z) :=
    orbit_bind p _ _ _ (child_pair p v b j c) n z

theorem uniform_repeated_word (p : N) (g h : Mark) (beta : QStar) (n k : TreeN) :
    let x := z p (normal p g) (normal p h) (ofQ beta)
    let y := normal p h
    ∃ w : List Cut, ∀ a b : F, SComplex.absR a ≤ 𝟙 → SComplex.absR b ≤ 𝟙 →
      d p (run p w (A p (S p a x) (S p b y)))
        (program p (repeats g h n) (A p (S p a x) (S p b y))) ≤ cap k :=
    PlaneCompiler.compile_plane p (repeats g h n) _ _ k

end LocalStar.Rootless.NativeMixBinding
