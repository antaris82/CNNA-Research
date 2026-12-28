import ActualQuarterEdge
import PrimitiveEvenQuarter
import PrimitiveConjugateMark

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.ActualQuarterEdgeWord
local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "J" k => Child (r248Arity k)
local notation "B" => omegaHaarCompletion_pair
local notation "U" => r163EdgeUnit
local notation "V" => StarCompression.visible
local notation "G" => omegaHaarCompletion_neg
local notation "d" => r86C_haarDist
local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "run" => PrimitiveConjugateMark.run
local notation "basis" => ActualQuarterEdge.basis
local notation "eta" => ActualEvenDistance.eta
local notation "q" k => r249P k

def word (p : N) (k : TreeN) : List OmegaHaarAnchorIndex :=
    p3dnReverseWord (PrimitiveEvenQuarter.quarterCuts p k (s k))

def rootError (k : TreeN) : F := r84C_sqrtR (ofQ (inv (q k)+inv (q k)))
def planeError (k : TreeN) : F := r84C_sqrtR (ofQ (AdjacentEvenQuarter.twice
    (AdjacentEvenQuarter.twice (AdjacentEvenQuarter.eight (AdjacentEvenQuarter.gain (q k))))))
def freshError (k : TreeN) : F := r84C_sqrtR (ofQ (AdjacentEvenQuarter.twice
    (AdjacentEvenQuarter.twice (inv (q (s k))))))

theorem dist_bound (p : N) (x y : H p) (e : F) (h : r73HaarSqDist p x y ≤ e) :
    d p x y ≤ r84C_sqrtR e := by
    change r84C_sqrtR (r73HaarSqDist p x y) ≤ r84C_sqrtR e
    exact r85D_sqrt_mono _ _ (r73_sqDist_nonneg p x y) (TreeR.le_trans (r73_sqDist_nonneg p x y) h) h

theorem root_bound (p : N) (k : TreeN) (j : (J k)) :
    d p (U p (p,j.idx)) (G p (V p k (basis j))) ≤ rootError k := by
    have h := dist_bound p (V p k (basis j)) (G p (U p (p,j.idx))) _
      (by rw [ActualQuarterEdge.root_sqdist]; exact TreeR.le_refl _)
    have he := PrimitiveConjugateMark.signed_dist p true (G p (U p (p,j.idx))) (V p k (basis j))
    change d p (G p (G p (U p (p,j.idx)))) (G p (V p k (basis j))) = _ at he
    rw [PrimitiveConjugateMark.neg_twice,r87C_haarDist_comm p (G p (U p (p,j.idx)))] at he
    rw [he]
    exact h

theorem plane_bound (p : N) (k : TreeN) (hk : TreeN.PathLE TreeN.one k) (j : (J k)) :
    d p (run p (word p k) (V p k (basis j))) (eta p k (s k) (basis j)) ≤ planeError k := by
    have h := PrimitiveEvenQuarter.quarter_adjacent p k hk (basis j)
    rw [p3ps_word_existing,ActualQuarterEdge.eval_visible,r249_eval_unit,mul_one] at h
    have hv := ActualQuarterEdge.eval_visible p k j
    rw [← hv] at h
    exact dist_bound p _ _ _ h

theorem fresh_bound (p : N) (k : TreeN) (j : (J k)) :
    d p (eta p k (s k) (basis j)) (U p (ActualQuarterEdge.freshEdge p k j)) ≤ freshError k :=
    dist_bound p _ _ _ (ActualQuarterEdge.fresh_sqdist p k j)

theorem edge_quarter (p : N) (k : TreeN) (hk : TreeN.PathLE TreeN.one k) (j : (J k)) :
    d p (run p (word p k) (U p (p,j.idx))) (G p (U p (ActualQuarterEdge.freshEdge p k j))) ≤
      rootError k + (planeError k + freshError k) := by
    apply TreeR.le_trans (r87C_haarDist_triangle p _ (run p (word p k) (G p (V p k (basis j)))) _)
    apply TreeR.add_le_add
    · rw [PrimitiveConjugateMark.run_dist]
      exact root_bound p k j
    · have h := PrimitiveConjugateMark.run_signed p (word p k) true (V p k (basis j))
      change run p (word p k) (G p (V p k (basis j))) = G p (run p (word p k) (V p k (basis j))) at h
      rw [h]
      apply TreeR.le_trans (r87C_haarDist_triangle p _ (G p (eta p k (s k) (basis j))) _)
      apply TreeR.add_le_add
      · have hh := PrimitiveConjugateMark.signed_dist p true (run p (word p k) (V p k (basis j))) (eta p k (s k) (basis j))
        change d p (G p (run p (word p k) (V p k (basis j)))) (G p (eta p k (s k) (basis j))) = _ at hh
        rw [hh]
        exact plane_bound p k hk j
      · have hh := PrimitiveConjugateMark.signed_dist p true (eta p k (s k) (basis j)) (U p (ActualQuarterEdge.freshEdge p k j))
        change d p (G p (eta p k (s k) (basis j))) (G p (U p (ActualQuarterEdge.freshEdge p k j))) = _ at hh
        rw [hh]
        exact fresh_bound p k j

end LocalStar.Rootless.ActualQuarterEdgeWord
