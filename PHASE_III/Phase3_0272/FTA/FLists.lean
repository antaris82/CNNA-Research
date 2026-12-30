import Phase3_0272.FTA.FDisc

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
namespace CNNA.WordPolar.Track.FTA

local notation "s" => TreeN.succ
local notation "o" => TreeN.zero
local notation "Q" => QStar
local notation "M" => r86D_complexModulus
open SComplex

theorem difference (a c x y : C) :
        a*x + -(c*y) = (a + -c)*x + c*(x + -y) := by
    rw [right_distrib,neg_mul,left_distrib,mul_neg,add_assoc,← add_assoc (-(c*x)),
        neg_add_cancel,zero_add]

theorem minusPair (z x y : C) : (z + -x) + -(z + -y) = y + -x := by
    rw [neg_sub',add_comm y,add_add_add_comm,add_neg_cancel,zero_add,add_comm]

theorem productErr (b : Q) (rs : List Z) (h : 𝟙 + weight (rs.map value) ≤ ofQ b)
        (k : TreeN) (u : Point) (hu : M (embedded u) ≤ ofQ b) :
        M (factors 𝟙 (rs.map value) (embedded u)) ≤ ofQ (budget b (Word.depth rs)) ∧
        M (factors 𝟙 (rs.map value) (embedded u) + -splitAt (grid rs k) u) ≤
            δ k * ofQ (budget b (Word.depth rs)) := by
    have hb := TreeR.le_trans (nz _) hu
    induction rs with
    | nil =>
        change M (𝟙:C) ≤ ofQ 𝟙 ∧ M ((𝟙:C) + -𝟙) ≤ δ k * ofQ 𝟙
        rw [oneM,ofQ_one,add_neg_cancel,zeroM,mul_one]
        exact ⟨refl _,weak (dp _)⟩
    | cons r rs ih =>
        let z := embedded u
        let a := z + -value r
        let c := z + -embedded (sample k r)
        let x := factors 𝟙 (rs.map value) z
        let y := splitAt (grid rs k) u
        let E := (ofQ (budget b (Word.depth rs)) : F)
        let T := (ofQ b + ofQ b : F)
        rw [List.map_cons,weight] at h
        have htail := TreeR.le_trans (al 𝟙 (plus' (nz (value r)))) h
        have hr := TreeR.le_trans (al 𝟙 (plus (wn _))) h
        have hac : M (a + -c) ≤ δ k := by
            unfold a c
            rw [minusPair]
            exact sampleErr _ _
        have ha : M a ≤ T := by
            have hh := triangle z (-value r)
            rw [negM] at hh
            exact TreeR.le_trans hh (aa hu (TreeR.le_trans (plus' (weak z1)) hr))
        have hc : M c ≤ T := by
            have hh := triangle z (-embedded (sample k r))
            rw [negM] at hh
            exact TreeR.le_trans hh (aa hu (TreeR.le_trans (addGap _ (value r))
                (TreeR.le_trans (aa (TreeR.le_trans (sampleErr _ k) (unitD k)) (refl _)) hr)))
        have hx := ih htail
        have eb : (ofQ (budget b (Word.depth (r::rs))) : F) = (𝟙 + T)*E := by
            change (ofQ ((𝟙 + (b+b))*budget b (Word.depth rs)) : F) = _
            rw [ofQ_mul,ofQ_add,ofQ_add,ofQ_one]
        rw [eb]
        change M (a*x) ≤ (𝟙+T)*E ∧ M (a*x + -(c*y)) ≤ δ k * ((𝟙+T)*E)
        constructor
        · rw [times]
          exact mm (nz _) (nz _) (TreeR.le_trans ha (plus' (weak z1))) hx.1
        · rw [difference]
          refine TreeR.le_trans (triangle _ _) ?_
          rw [times,times]
          have eq : δ k * ((𝟙+T)*E) = δ k * E + T * (δ k * E) := by
              rw [right_distrib,one_mul,left_distrib,mul_left_comm (δ k) T]
          rw [eq]
          exact aa (mm (nz _) (nz _) hac hx.1) (mm (nz _) (nz _) hc hx.2)

def refinement (rs : List Z) (j : TreeN) :=
    fit (disc rs) (discPositive rs) (Word.depth rs) j

def nodesAt (rs : List Z) (j : TreeN) := grid rs (refinement rs j).val

theorem errorAt (rs : List Z) (j : TreeN) (u : Point) (hu : M (embedded u) ≤ ofQ (disc rs)) :
        NativePhaseMetric.dist (factors 𝟙 (rs.map value) (embedded u)) (splitAt (nodesAt rs j) u) ≤ δ j :=
    TreeR.le_trans (productErr _ rs (discBound rs) _ u hu).2 (refinement rs j).property

def producer (c : Z) (cs : List Z) :
        Approximation (value c::cs.map value) (Word.depth (cs.map value)) := by
    let rs := monicFactors (c::cs)
    let d := Word.depth (cs.map value)
    exact {
        nodes := fun i => nodesAt rs.val (precision d i)
        cardinal := fun _ => (depthMap _ rs.val).trans
            (rs.property.1.trans (congrArg TreeN.succ (depthMap value cs).symm))
        region := fun u => M (embedded u) ≤ ofQ (disc rs.val)
        inside := fun _ u hu => inDisc rs.val _ u hu
        error := fun i u hu => by
            have hh := rs.property.2 (embedded u)
            change horner 𝟙 (value c::cs.map value) (embedded u) = _ at hh
            rw [hh]
            exact errorAt rs.val (precision d i) u hu
    }

theorem approximateMonic : ApproximateMonic := by
    intro c cs
    obtain ⟨x,hx⟩ := named c
    obtain ⟨xs,hs⟩ := namedList cs
    rw [← hx,← hs]
    exact ⟨producer x xs⟩

theorem viaLists : UnitSplitting := from_approximate approximateMonic

end CNNA.WordPolar.Track.FTA
