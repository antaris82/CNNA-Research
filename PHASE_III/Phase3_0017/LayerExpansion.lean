import Phase3_0016.LayerComparison
import Phase3_0007.ChainCoordinates
import Phase3_0014.DirectedCoupling
import Foundation.RealListSums

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground
local notation "S" => SComplex.sumRL
local notation "P" => p3gPrefix

def p3qTruncWeight (m : TreeN) (d : TreeN → TreeR QStar) (i : TreeN) : TreeR QStar :=
  if TreeN.PathLT i m then d i else 𝟘

def p3qGap (m : TreeN) (d : TreeN → TreeR QStar) (i : TreeN) : TreeR QStar :=
  p3qTruncWeight m d i + -p3qTruncWeight m d (TreeN.succ i)

def p3qLayerWeight (L : List TreeN) (g : TreeN → TreeR QStar) (i : TreeN) : TreeR QStar :=
  S L (fun r => if TreeN.PathLT i (TreeN.succ r) then g r else 𝟘)

theorem p3q_layer_telescopes (m i : TreeN) (f : TreeN → TreeR QStar) :
    p3qLayerWeight (P m) (fun r => f r + -f (TreeN.succ r)) i = if TreeN.PathLT i m then f i + -f m else 𝟘 := by
  induction m with
  | nil => unfold p3qLayerWeight; rw [show (([] : TreeN)) = TreeN.zero from rfl,ite_eq_right (TreeN.not_lt_zero i)] <;> rfl
  | cons u m ih =>
    cases u
    change (if TreeN.PathLT i (TreeN.succ m) then f m + -f (TreeN.succ m) else 𝟘) +
      p3qLayerWeight (P m) (fun r => f r + -f (TreeN.succ r)) i = if TreeN.PathLT i (TreeN.succ m) then f i + -f (TreeN.succ m) else 𝟘
    rw [ih]
    rcases TreeN.lt_or_eq_or_gt i m with h | h | h
    · have h' := TreeN.lt_trans h (TreeN.lt_succ_self m)
      simp only [ite_eq_left h',ite_eq_left h]
      rw [add_comm (f m + -f (TreeN.succ m)),add_assoc,← add_assoc (-f m),neg_add_cancel,zero_add]
    · subst i
      simp only [ite_eq_left (TreeN.lt_succ_self m),ite_eq_right (TreeN.lt_irrefl m),add_zero]
    · have hn := TreeN.not_lt_of_le (TreeN.le_of_lt h)
      have hn' := TreeN.not_lt_of_le (TreeN.succ_le_of_lt h)
      simp only [ite_eq_right hn',ite_eq_right hn,add_zero]

theorem p3q_gap_recovers (m i : TreeN) (d : TreeN → TreeR QStar) (hi : TreeN.PathLT i m) :
    p3qLayerWeight (P m) (p3qGap m d) i = d i := by
  unfold p3qGap
  rw [p3q_layer_telescopes,ite_eq_left hi]
  unfold p3qTruncWeight
  rw [ite_eq_left hi,ite_eq_right (TreeN.lt_irrefl m),neg_zero,add_zero]

theorem p3q_cut_sum (m r : TreeN) (h : TreeN.PathLE (TreeN.succ r) m) (f : TreeN → TreeR QStar) :
    S (P m) (fun i => if TreeN.PathLT i (TreeN.succ r) then f i else 𝟘) = S (P (TreeN.succ r)) f := by
  calc
    _ = S (P (TreeN.succ r)) (fun i => if TreeN.PathLT i (TreeN.succ r) then f i else 𝟘) :=
      (SComplex.sumRL_sub_carrier (p3g_prefix_nodup _) (p3g_prefix_nodup _) (fun i hi =>
        (p3g_prefix_mem m i).2 (TreeN.lt_of_lt_of_le ((p3g_prefix_mem _ _).1 hi) h)) (f := fun i => if TreeN.PathLT i (TreeN.succ r) then f i else 𝟘) (fun i _ hi =>
        ite_eq_right (fun hn => hi ((p3g_prefix_mem _ _).2 hn)))).symm
    _ = _ := SComplex.sumRL_congr _ (fun i hi => ite_eq_left ((p3g_prefix_mem _ _).1 hi))

theorem p3q_expand_weight (m : TreeN) (L : List TreeN) (g f : TreeN → TreeR QStar)
    (h : ∀ r, InL r L → TreeN.PathLE (TreeN.succ r) m) :
    S (P m) (fun i => p3qLayerWeight L g i * f i) = S L (fun r => g r * S (P (TreeN.succ r)) f) := by
  calc
    _ = S (P m) (fun i => S L (fun r => if TreeN.PathLT i (TreeN.succ r) then g r * f i else 𝟘)) := by
      apply SComplex.sumRL_congr
      intro i _
      unfold p3qLayerWeight
      rw [mul_comm,← SComplex.sumRL_mul_left]
      apply SComplex.sumRL_congr
      intro r _
      by_cases hi : TreeN.PathLT i (TreeN.succ r)
      · simp only [ite_eq_left hi,mul_comm (f i) (g r)]
      · simp only [ite_eq_right hi,mul_zero]
    _ = S L (fun r => S (P m) (fun i => if TreeN.PathLT i (TreeN.succ r) then g r * f i else 𝟘)) :=
      SComplex.sumRL_swap (fun i r => if TreeN.PathLT i (TreeN.succ r) then g r * f i else 𝟘) L (P m)
    _ = _ := by
      apply SComplex.sumRL_congr
      intro r hr
      rw [p3q_cut_sum m r (h r hr), SComplex.sumRL_mul_left]

theorem p3q_layer_expansion (m : TreeN) (g : TreeN → TreeR QStar) (t : TreeN → TreeN → TreeR QStar) :
    p3pWeightedScore (P m) (p3qLayerWeight (P m) g) t =
      p3pLayerScore (P m) g (fun r s => p3pDoubleSum (P (TreeN.succ r)) (P (TreeN.succ s)) t) := by
  let d := p3qLayerWeight (P m) g
  have h : ∀ r, InL r (P m) → TreeN.PathLE (TreeN.succ r) m := fun r hr => TreeN.succ_le_of_lt ((p3g_prefix_mem m r).1 hr)
  unfold p3pWeightedScore p3pLayerScore p3pDoubleSum
  change S (P m) (fun i => S (P m) (fun j => (d i*d j)*t i j)) = _
  calc
    _ = S (P m) (fun i => d i*S (P m) (fun j => d j*t i j)) := by
      apply SComplex.sumRL_congr
      intro i _
      rw [← SComplex.sumRL_mul_left]
      apply SComplex.sumRL_congr
      intro j _
      exact mul_assoc _ _ _
    _ = S (P m) (fun r => g r*S (P (TreeN.succ r)) (fun i => S (P m) (fun j => d j*t i j))) :=
      p3q_expand_weight m (P m) g _ h
    _ = S (P m) (fun r => g r*S (P (TreeN.succ r)) (fun i => S (P m) (fun s => g s*S (P (TreeN.succ s)) (t i)))) := by
      apply SComplex.sumRL_congr
      intro r _
      apply congrArg (fun z => g r*z)
      apply SComplex.sumRL_congr
      intro i _
      exact p3q_expand_weight m (P m) g (t i) h
    _ = S (P m) (fun r => g r*S (P m) (fun s => S (P (TreeN.succ r)) (fun i => g s*S (P (TreeN.succ s)) (t i)))) := by
      apply SComplex.sumRL_congr
      intro r _
      apply congrArg (fun z => g r*z)
      exact SComplex.sumRL_swap (fun i s => g s*S (P (TreeN.succ s)) (t i)) (P m) (P (TreeN.succ r))
    _ = _ := by
      apply SComplex.sumRL_congr
      intro r _
      rw [← SComplex.sumRL_mul_left]
      apply SComplex.sumRL_congr
      intro s _
      rw [SComplex.sumRL_mul_left,← mul_assoc]

theorem p3q_actual_layer_identity (m : TreeN) (d : TreeN → TreeR QStar) (t : TreeN → TreeN → TreeR QStar) :
    p3pWeightedScore (P m) d t =
      p3pLayerScore (P m) (p3qGap m d) (fun r s => p3pDoubleSum (P (TreeN.succ r)) (P (TreeN.succ s)) t) := by
  calc
    _ = p3pWeightedScore (P m) (p3qLayerWeight (P m) (p3qGap m d)) t := by
      unfold p3pWeightedScore p3pDoubleSum
      apply SComplex.sumRL_congr
      intro i hi
      apply SComplex.sumRL_congr
      intro j hj
      dsimp only; rw [p3q_gap_recovers m i d ((p3g_prefix_mem _ _).1 hi),p3q_gap_recovers m j d ((p3g_prefix_mem _ _).1 hj)]
    _ = _ := p3q_layer_expansion m (p3qGap m d) t

theorem p3q_gap_positive (m i : TreeN) (d : TreeN → TreeR QStar) (hi : TreeN.PathLT i m)
    (hp : ∀ i, 𝟘 < d i) (hd : ∀ i, d (TreeN.succ i) < d i) : 𝟘 < p3qGap m d i := by
  unfold p3qGap p3qTruncWeight
  rw [ite_eq_left hi]
  by_cases h : TreeN.PathLT (TreeN.succ i) m
  · rw [ite_eq_left h]
    have he := TreeR.add_lt_add_right (-d (TreeN.succ i)) (hd i)
    rw [add_neg_cancel] at he
    exact he
  · rw [ite_eq_right h,neg_zero,add_zero]
    exact hp i

theorem p3q_response_gap_positive (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b) (m i : TreeN)
    (hi : TreeN.PathLT i m) : 𝟘 < p3qGap m (fun j => TreeR.ofQ (p3fIncrementQ b (x::ρ) j)) i := by
  apply p3q_gap_positive m i _ hi
  · intro j; rw [← TreeR.ofQ_zero]; exact TreeR.ofQ_lt_ofQ (p3f_incrementQ_pos b x ρ j)
  · intro j; exact p3n_increment_decreases b x ρ j (TreeN.succ j) (TreeN.lt_succ_self j)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3qTruncWeight
#print axioms LocalStar.Rootless.p3qGap
#print axioms LocalStar.Rootless.p3qLayerWeight
#print axioms LocalStar.Rootless.p3q_layer_telescopes
#print axioms LocalStar.Rootless.p3q_gap_recovers
#print axioms LocalStar.Rootless.p3q_cut_sum
#print axioms LocalStar.Rootless.p3q_expand_weight
#print axioms LocalStar.Rootless.p3q_layer_expansion
#print axioms LocalStar.Rootless.p3q_actual_layer_identity
#print axioms LocalStar.Rootless.p3q_gap_positive
#print axioms LocalStar.Rootless.p3q_response_gap_positive
