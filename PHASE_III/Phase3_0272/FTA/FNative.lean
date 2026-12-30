import Phase3_0272.FTA.FLists
import Phase3_0272.FTA.FCoeffs

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

structure Solution (a : Z) (cs : List Z) where
    roots : List Z
    degree : Word.depth roots = Word.depth cs
    coefficients : expand (value a) (roots.map value) = cs.map value
    factorization : ∀ z, horner (value a) (cs.map value) z = factors (value a) (roots.map value) z
    vanishes : ∀ r, r ∈ roots → horner (value a) (cs.map value) (value r) = 𝟘
    radiusBound : Q
    nodes : TreeN → List Point
    cardinal : ∀ j, Word.depth (nodes j) = Word.depth cs
    inside : ∀ j u, u ∈ nodes j → M (embedded u) ≤ ofQ radiusBound
    error : ∀ j u, M (embedded u) ≤ ofQ radiusBound →
        NativePhaseMetric.dist (horner (value a) (cs.map value) (embedded u))
            (value a * splitAt (nodes j) u) ≤ δ j

theorem amplify (a : Z) (m : TreeN) (hm : coarse a ≤ natCast (twoPow m)) (j : TreeN)
        (x y : C) (h : NativePhaseMetric.dist x y ≤ δ (j+m)) :
        NativePhaseMetric.dist (value a*x) (value a*y) ≤ δ j := by
    change M (value a*x + -(value a*y)) ≤ _
    rw [← mul_neg,← left_distrib,times]
    have ha := TreeR.le_trans (coarseBound a) (ofQ_le_ofQ hm)
    refine TreeR.le_trans (mm (nz _) (nz _) ha h) ?_
    unfold δ
    rw [← ofQ_mul,natCast_twoPow_mul_eps_add]
    exact refl _

def solve (a b : Z) (h : value a * value b = 𝟙) (cs : List Z) : Solution a cs := by
    let rs := unitFactors a b h cs
    let m := dyadicCap (coarse a)
    exact {
        roots := rs.val
        degree := rs.property.1
        coefficients := unitCoefficients a b h cs
        factorization := rs.property.2
        vanishes := everyEntry _ _ rs
        radiusBound := disc rs.val
        nodes := fun j => nodesAt rs.val (j+m.val)
        cardinal := fun _ => (depthMap _ rs.val).trans rs.property.1
        inside := fun _ u hu => inDisc rs.val _ u hu
        error := fun j u hu => by
            rw [rs.property.2,← factorScale]
            exact amplify a _ m.property j _ _ (errorAt rs.val (j+m.val) u hu)
    }

theorem Solution.residual {a : Z} {cs : List Z} (sol : Solution a cs) (j : TreeN)
        (u : Point) (hu : u ∈ sol.nodes j) :
        M (horner (value a) (cs.map value) (embedded u)) ≤ δ j := by
    have H := sol.error j u (sol.inside j u hu)
    rw [zero_on_list _ _ hu,mul_zero] at H
    change M (horner (value a) (cs.map value) (embedded u) + -(𝟘:C)) ≤ _ at H
    rw [neg_zero,add_zero] at H
    exact H

theorem Solution.nonempty {a c : Z} {cs : List Z} (sol : Solution a (c::cs)) (j : TreeN) :
        ∃ u, u ∈ sol.nodes j := by
    have h := sol.cardinal j
    cases e : sol.nodes j with
    | nil => rw [e] at h; cases h
    | cons x xs => exact ⟨x,.head _⟩

end CNNA.WordPolar.Track.FTA
