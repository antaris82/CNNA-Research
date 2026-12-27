import Phase3_0271.D3BandAlgebra
import Phase3_0271.D3ProfileRadius

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open LocalStar.SComplex CNNA.PaperFNativeBinary CNNA.PaperELag CNNA.PaperEWaiting
open CNNA.PaperEWaiting.ActualIntervals CNNA.PaperEWaiting.CosineBands CNNA.PaperEWaiting.LinearBands
open CNNA.PaperEWaiting.BandAlgebra CNNA.PaperEWaiting.ProfileRadius CNNA.PaperEWaiting.ProfileQuadratic
open CNNA.PaperEPrototype.ReturnStep

namespace CNNA.PaperEWaiting.ProfileBands
local notation "F" => TreeR QStar
local notation "o" => TreeN.zero
set_option maxRecDepth 4096
set_option maxHeartbeats 200000

private theorem nn_and_or {A B C X Y Z : Prop} (h : ¬(A∨B∧C))
    (ha : ¬A→X) (hb : ¬B→Y) (hc : ¬C→Z) : ¬¬(X∧(Y∨Z)) := by
  have x:=ha (fun a=>h (Or.inl a))
  apply nn_map (nn_not_and (fun b=>h (Or.inr b)))
  intro q
  exact ⟨x,q.elim (fun z=>Or.inl (hb z)) (fun z=>Or.inr (hc z))⟩

private theorem nn_or_and {A B C X Y Z : Prop} (h : ¬(A∧(B∨C)))
    (ha : ¬A→X) (hb : ¬B→Y) (hc : ¬C→Z) : ¬¬(X∨(Y∧Z)) := by
  apply nn_map (nn_not_and h)
  intro q
  rcases q with a|a
  · exact Or.inl (ha a)
  · exact Or.inr ⟨hb (fun z=>a (Or.inl z)),hc (fun z=>a (Or.inr z))⟩

def value (a b : F) (k : TreeN) : F := a*phaseX k+b*phaseY k

structure ProfilePair (half : Bool) (a b d : F) where
  below : Band half (fun k=>value a b k<d) (fun k=>value a b k≤d)
  above : Band half (fun k=>d<value a b k) (fun k=>d≤value a b k)

theorem profile_pair (j : Child (r248Arity o)) (half side : Bool) (a b d : F)
    (ha : RApart a 𝟘) (hP : 𝟘<a*a+b*b)
    (hside : ∀ k, onHalf half k → if side then 𝟘≤b*phaseY k else b*phaseY k≤𝟘) :
    Nonempty (ProfilePair half a b d) := by
  let P:=a*a+b*b
  let R:=radius a b
  let c:=clipRadius R d
  have hR:=radius_square a b hP
  have hC:=radius_clamp_range R d (TreeR.le_of_lt hR.1)
  have hsquare:=square_bounded c R hC
  have hr : R*R=P := hR.2
  have hq0 : 𝟘≤P+ -(c*c) := real_sub_nonneg (hr ▸ hsquare)
  let q:=r84C_sqrtR (P+ -(c*c))
  let B:=r84C_sqrtR (b*b)
  have hq : q*q=P+ -(c*c) := r84C_sqrtR_square _ hq0
  have hB : B*B=b*b := r84C_sqrtR_square _ (c109_mul_self_nonneg b)
  have hqp : 𝟘≤q:=r84C_sqrtR_nonneg _
  have hBp : 𝟘≤B:=r84C_sqrtR_nonneg _
  let L:=a*c+ -(B*q)
  let U:=a*c+B*q
  obtain ⟨A⟩:=linear_pair j half a c ha
  obtain ⟨AL⟩:=linear_pair j half P L (Or.inr hP)
  obtain ⟨AU⟩:=linear_pair j half P U (Or.inr hP)
  have hEq (k : TreeN) := profile_cuts a b c (phaseX k) (phaseY k) q B
    (phase_unit_actual j k) hP hq hB hqp hBp
  have hBound (k : TreeN) : -R≤value a b k ∧ value a b k≤R :=
    signal_bounded a b _ _ (phase_unit_actual j k) hP
  cases side
  · let BLo := (belowBand A).or ((aboveBand AL).and (belowBand AU))
    let BHi := (aboveBand A).and ((belowBand AL).or (aboveBand AU))
    refine ⟨⟨BLo.map ?_ ?_,BHi.map ?_ ?_⟩⟩
    · intro k hs z
      have ht:=((hEq k).2 (hside k hs)).2.2 z
      exact radius_low_inner (hBound k).1 ht
    · intro k hs z
      have hz:=radius_low_outer (hBound k).2 z
      have h:=((hEq k).2 (hside k hs)).1
      have hn : ¬(c<a*phaseX k ∧ (P*phaseX k<L ∨ U<P*phaseX k)) :=
        fun t=>TreeR.not_lt_of_le hz (h.2 t)
      exact nn_or_and hn TreeR.le_of_not_lt TreeR.le_of_not_lt TreeR.le_of_not_lt
    · intro k hs z
      have ht:=((hEq k).2 (hside k hs)).1.2 z
      exact radius_high_inner (hBound k).2 ht
    · intro k hs z
      have hz:=radius_high_outer (hBound k).1 z
      have h:=((hEq k).2 (hside k hs)).2
      have hn : ¬(a*phaseX k<c ∨ (L<P*phaseX k ∧ P*phaseX k<U)) :=
        fun t=>TreeR.not_lt_of_le hz (h.2 t)
      exact nn_and_or hn TreeR.le_of_not_lt TreeR.le_of_not_lt TreeR.le_of_not_lt
  · let BLo := (belowBand A).and ((belowBand AL).or (aboveBand AU))
    let BHi := (aboveBand A).or ((aboveBand AL).and (belowBand AU))
    refine ⟨⟨BLo.map ?_ ?_,BHi.map ?_ ?_⟩⟩
    · intro k hs z
      have ht:=((hEq k).1 (hside k hs)).1.2 z
      exact radius_low_inner (hBound k).1 ht
    · intro k hs z
      have hz:=radius_low_outer (hBound k).2 z
      have h:=((hEq k).1 (hside k hs)).2
      have hn : ¬(c<a*phaseX k ∨ (L<P*phaseX k ∧ P*phaseX k<U)) :=
        fun t=>TreeR.not_lt_of_le hz (h.2 t)
      exact nn_and_or hn TreeR.le_of_not_lt TreeR.le_of_not_lt TreeR.le_of_not_lt
    · intro k hs z
      have ht:=((hEq k).1 (hside k hs)).2.2 z
      exact radius_high_inner (hBound k).2 ht
    · intro k hs z
      have hz:=radius_high_outer (hBound k).1 z
      have h:=((hEq k).1 (hside k hs)).1
      have hn : ¬(a*phaseX k<c ∧ (P*phaseX k<L ∨ U<P*phaseX k)) :=
        fun t=>TreeR.not_lt_of_le hz (h.2 t)
      exact nn_or_and hn TreeR.le_of_not_lt TreeR.le_of_not_lt TreeR.le_of_not_lt

end CNNA.PaperEWaiting.ProfileBands
