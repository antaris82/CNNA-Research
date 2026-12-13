import Phase3_0094.HaarCoordinateTrace
import Rootless_Global.G296BalancedShellCurrent

open CSR CRing TField FinSum ListOps
namespace LocalStar.Rootless
open Energy

abbrev p3csHaarIndex (b : TreeN) := Word (Child (TreeN.succ b)) × Child b

abbrev p3csHaarMatrix (b : TreeN) := p3csHaarIndex b → p3csHaarIndex b → QStar

def p3csHaarIndexList (b : TreeN) : List (Word (Child (TreeN.succ b))) → List (p3csHaarIndex b)
  | [] => []
  | u::L => appL (mapL (fun j => (u,j)) (Child.enum b)) (p3csHaarIndexList b L)

theorem p3cs_haar_index_sum (b : TreeN) (L : List (Word (Child (TreeN.succ b))))
    (f : p3csHaarIndex b → QStar) :
    sumL (p3csHaarIndexList b L) f = sumL L (fun u => sumC b (fun j => f (u,j))) := by
  induction L with
  | nil => rfl
  | cons u L ih =>
    change sumL (appL (mapL (fun j => (u,j)) (Child.enum b)) (p3csHaarIndexList b L)) f =
      sumC b (fun j => f (u,j)) + sumL L (fun v => sumC b (fun j => f (v,j)))
    have h : sumL (Child.enum b) (fun j => f (u,j)) = sumC b (fun j => f (u,j)) :=
      (sumL_eq_sumList _ _).trans (sumC_eq_fold b _).symm
    rw [sumL_appL,Ground.sumL_mapL,ih,h]

def p3csHaarInverseMatrix (b : TreeN) : p3csHaarMatrix b :=
  fun i j => (p3coInverseSpectralPot (p3coContrastMode b j.1 j.2)).fn (Child.shift UnitChild.only i.2 :: i.1)

theorem p3cs_haar_inverse_matrix_entry (b : TreeN) (u v : Word (Child (TreeN.succ b))) (i j : Child b) :
    p3csHaarInverseMatrix b (u,i) (v,j) =
      pt u v * (inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) * delta i 𝟙 j) := by
  by_cases h : v = u
  · subst v
    rw [pt_self,one_mul]
    exact p3cr_haar_block_inverse_entry b u i j
  · rw [pt_ne h,zero_mul]
    change inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) *
      (p3coContrastMode b v j).fn (Child.shift UnitChild.only i :: u) = 𝟘
    rw [p3cp_contrast_value b v j]
    change inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) *
      (if u = v then p3coContrastAmplitude b j (Child.shift UnitChild.only i).idx else 𝟘) = 𝟘
    rw [ite_eq_right (fun e => h e.symm),mul_zero]

def p3csHaarTrace (b : TreeN) (L : List (Word (Child (TreeN.succ b)))) (A : p3csHaarMatrix b) : QStar :=
  sumL (p3csHaarIndexList b L) (fun i => A i i)

def p3csHaarMul (b : TreeN) (L : List (Word (Child (TreeN.succ b))))
    (A B : p3csHaarMatrix b) : p3csHaarMatrix b :=
  fun i j => sumL (p3csHaarIndexList b L) (fun k => A i k * B k j)

def p3csHaarId (b : TreeN) : p3csHaarMatrix b := fun i j => pt i.1 j.1 * delta i.2 𝟙 j.2

theorem p3cs_haar_inverse_trace (b : TreeN) (L : List (Word (Child (TreeN.succ b)))) :
    p3csHaarTrace b L (p3csHaarInverseMatrix b) = sumL L (fun u => natCast b * inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u))) := by
  unfold p3csHaarTrace
  rw [p3cs_haar_index_sum]
  apply sumL_congr
  intro u _
  exact p3cr_haar_block_inverse_trace b u

theorem p3cs_haar_trace_cyclic (b : TreeN) (L : List (Word (Child (TreeN.succ b)))) (A B : p3csHaarMatrix b) :
    p3csHaarTrace b L (p3csHaarMul b L A B) = p3csHaarTrace b L (p3csHaarMul b L B A) := by
  unfold p3csHaarTrace p3csHaarMul
  rw [sumL_swap (p3csHaarIndexList b L) (p3csHaarIndexList b L) (fun i j => A i j * B j i)]
  exact sumL_congr (fun _ _ => sumL_congr (fun _ _ => mul_comm _ _))

theorem p3cs_haar_mul_assoc (b : TreeN) (L : List (Word (Child (TreeN.succ b)))) (A B C : p3csHaarMatrix b) :
    p3csHaarMul b L (p3csHaarMul b L A B) C = p3csHaarMul b L A (p3csHaarMul b L B C) := by
  funext i j
  unfold p3csHaarMul
  let S := p3csHaarIndexList b L
  calc
    sumL S (fun k => sumL S (fun t => A i t * B t k) * C k j) =
        sumL S (fun k => sumL S (fun t => (A i t * B t k) * C k j)) :=
      sumL_congr (fun k _ => (sumL_mul_right S (C k j) _).symm)
    _ = sumL S (fun t => sumL S (fun k => (A i t * B t k) * C k j)) := sumL_swap S S _
    _ = sumL S (fun t => A i t * sumL S (fun k => B t k * C k j)) := by
      apply sumL_congr
      intro t _
      rw [← sumL_mul_left]
      exact sumL_congr (fun k _ => mul_assoc _ _ _)

private theorem identityRead (b : TreeN) (L : List (Word (Child (TreeN.succ b)))) (hL : NodupL L)
    (A : p3csHaarMatrix b) (u : Word (Child (TreeN.succ b))) (hu : InL u L) (i : Child b) (j : p3csHaarIndex b) :
    p3csHaarMul b L (p3csHaarId b) A (u,i) j = A (u,i) j := by
  unfold p3csHaarMul
  rw [p3cs_haar_index_sum]
  have he : sumL L (fun v => sumC b (fun k => p3csHaarId b (u,i) (v,k) * A (v,k) j)) =
      sumL L (fun v => pt u v * A (v,i) j) := by
    apply sumL_congr
    intro v _
    change sumC b (fun k => (pt u v * delta i 𝟙 k) * A (v,k) j) = _
    rw [sumC_congr (g := fun k => pt u v * (delta i 𝟙 k * A (v,k) j)) (fun k => mul_assoc _ _ _),
      sumC_mul_left,LocalStar.sumC_delta_mul]
  rw [he]
  exact sumL_pt_mem hL hu _

theorem p3cs_haar_identity_trace (b : TreeN) (L : List (Word (Child (TreeN.succ b)))) (hL : NodupL L)
    (A : p3csHaarMatrix b) : p3csHaarTrace b L (p3csHaarMul b L (p3csHaarId b) A) = p3csHaarTrace b L A := by
  unfold p3csHaarTrace
  rw [p3cs_haar_index_sum b L (fun i => p3csHaarMul b L (p3csHaarId b) A i i),
    p3cs_haar_index_sum b L (fun i => A i i)]
  apply sumL_congr
  intro u hu
  exact sumC_congr (fun i => identityRead b L hL A u hu i (u,i))

theorem p3cs_haar_full_similarity (b : TreeN) (L : List (Word (Child (TreeN.succ b)))) (hL : NodupL L)
    (A U V : p3csHaarMatrix b)
    (h : ∀ u, InL u L → ∀ v, InL v L → ∀ i j,
      p3csHaarMul b L V U (u,i) (v,j) = p3csHaarId b (u,i) (v,j)) :
    p3csHaarTrace b L (p3csHaarMul b L (p3csHaarMul b L U A) V) = p3csHaarTrace b L A := by
  rw [p3cs_haar_trace_cyclic b L (p3csHaarMul b L U A) V,← p3cs_haar_mul_assoc]
  have he : p3csHaarTrace b L (p3csHaarMul b L (p3csHaarMul b L V U) A) =
      p3csHaarTrace b L (p3csHaarMul b L (p3csHaarId b) A) := by
    unfold p3csHaarTrace
    rw [p3cs_haar_index_sum b L (fun i => p3csHaarMul b L (p3csHaarMul b L V U) A i i),
      p3cs_haar_index_sum b L (fun i => p3csHaarMul b L (p3csHaarId b) A i i)]
    apply sumL_congr
    intro u hu
    apply sumC_congr
    intro i
    change sumL (p3csHaarIndexList b L) (fun k => p3csHaarMul b L V U (u,i) k * A k (u,i)) =
      sumL (p3csHaarIndexList b L) (fun k => p3csHaarId b (u,i) k * A k (u,i))
    rw [p3cs_haar_index_sum b L (fun k => p3csHaarMul b L V U (u,i) k * A k (u,i)),
      p3cs_haar_index_sum b L (fun k => p3csHaarId b (u,i) k * A k (u,i))]
    apply sumL_congr
    intro v hv
    apply sumC_congr
    intro j
    rw [h u hu v hv i j]
  exact he.trans (p3cs_haar_identity_trace b L hL A)

theorem p3cs_haar_inverse_action (b : TreeN) (L : List (Word (Child (TreeN.succ b))))
    (hL : NodupL L) (a : p3csHaarIndex b → QStar) (u : Word (Child (TreeN.succ b)))
    (hu : InL u L) (i : Child b) :
    sumL (p3csHaarIndexList b L) (fun j => p3csHaarInverseMatrix b (u,i) j * a j) =
      inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)) * a (u,i) := by
  rw [p3cs_haar_index_sum]
  let r := inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u))
  have he : sumL L (fun v => sumC b (fun j => p3csHaarInverseMatrix b (u,i) (v,j) * a (v,j))) =
      sumL L (fun v => pt u v * (r * a (v,i))) := by
    apply sumL_congr
    intro v _
    have hp : ∀ j, p3csHaarInverseMatrix b (u,i) (v,j) * a (v,j) =
        pt u v * (r * (delta i 𝟙 j * a (v,j))) := by
      intro j
      rw [p3cs_haar_inverse_matrix_entry,mul_assoc (pt u v),mul_assoc (inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u)))]
    rw [sumC_congr hp,sumC_mul_left,sumC_mul_left,LocalStar.sumC_delta_mul]
  rw [he]
  exact sumL_pt_mem hL hu _

theorem p3cs_haar_inverse_actual_action (b : TreeN) (p : FinPot (TreeN.succ b))
    (u : Word (Child (TreeN.succ b))) (hu : InL u (omegaHaarCoefficientList _ p)) (i : Child b) :
    sumL (p3csHaarIndexList b (omegaHaarCoefficientList _ p)) (fun j =>
      p3csHaarInverseMatrix b (u,i) j * p.fn (Child.shift UnitChild.only j.2 :: j.1)) =
      (p3coInverseSpectralPot p).fn (Child.shift UnitChild.only i :: u) :=
  p3cs_haar_inverse_action b _ (omegaHaarCoefficientList_nodup _ p) _ u hu i

private theorem levelSumMatch (q n : TreeN) (f : Word (Child q) → QStar) :
    sumL (Ground.levelL q n) f = omegaWordLevelSum q n f := by
  induction n generalizing f with
  | nil => exact add_zero _
  | cons c n ih =>
    cases c
    change sumL (bindL Ground.kids (Ground.levelL q n)) f = omegaWordLevelSum q (TreeN.succ n) f
    rw [sumL_bindL,sumL_congr (fun w _ => Ground.sumL_kids w f),ih,← omegaWordLevelSum_succ_front]

theorem p3cs_haar_ball_trace (b N : TreeN) :
    p3csHaarTrace b (Ground.ballL (TreeN.succ b) N) (p3csHaarInverseMatrix b) = p3coTraceOne b (TreeN.succ N) := by
  rw [p3cs_haar_inverse_trace]
  let f : Word (Child (TreeN.succ b)) → QStar := fun u => natCast b * inv (omegaHaarEnergyRate (TreeN.succ b) (Word.depth u))
  have hlev (n : TreeN) : sumL (Ground.levelL (TreeN.succ b) n) f = p3coTraceOneLevel b n := by
    rw [levelSumMatch]
    unfold p3coTraceOneLevel
    apply omegaWordLevelSum_congr
    intro u
    exact (p3cr_haar_block_inverse_trace b u).symm
  change sumL (Ground.ballL (TreeN.succ b) N) f = _
  induction N with
  | nil =>
    change sumL (Ground.levelL (TreeN.succ b) TreeN.zero) f = 𝟘 + p3coTraceOneLevel b TreeN.zero
    rw [zero_add,hlev]
  | cons c n ih =>
    cases c
    change sumL (appL (Ground.ballL (TreeN.succ b) n) (Ground.levelL (TreeN.succ b) (TreeN.succ n))) f =
      p3coTraceOne b (TreeN.succ n) + p3coTraceOneLevel b (TreeN.succ n)
    rw [sumL_appL,ih,hlev]

theorem p3cs_haar_ball_trace_count (b N : TreeN) (hb : TreeN.PathLT TreeN.zero b) :
    p3csHaarTrace b (Ground.ballL (TreeN.succ b) N) (p3csHaarInverseMatrix b) = natCast (TreeN.succ N) :=
  (p3cs_haar_ball_trace b N).trans (p3co_trace_one_count b (TreeN.succ N) hb)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3csHaarIndex
#print axioms LocalStar.Rootless.p3csHaarMatrix
#print axioms LocalStar.Rootless.p3csHaarIndexList
#print axioms LocalStar.Rootless.p3cs_haar_index_sum
#print axioms LocalStar.Rootless.p3csHaarInverseMatrix
#print axioms LocalStar.Rootless.p3cs_haar_inverse_matrix_entry
#print axioms LocalStar.Rootless.p3csHaarTrace
#print axioms LocalStar.Rootless.p3csHaarMul
#print axioms LocalStar.Rootless.p3csHaarId
#print axioms LocalStar.Rootless.p3cs_haar_inverse_trace
#print axioms LocalStar.Rootless.p3cs_haar_trace_cyclic
#print axioms LocalStar.Rootless.p3cs_haar_mul_assoc
#print axioms LocalStar.Rootless.p3cs_haar_identity_trace
#print axioms LocalStar.Rootless.p3cs_haar_full_similarity

#print axioms LocalStar.Rootless.p3cs_haar_inverse_action
#print axioms LocalStar.Rootless.p3cs_haar_inverse_actual_action

#print axioms LocalStar.Rootless.p3cs_haar_ball_trace
#print axioms LocalStar.Rootless.p3cs_haar_ball_trace_count
