import Phase3_0074.FixedMarking
import Phase3_0073.TwoCenterNormalFit

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (p v : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion p
local notation "E" => omegaHaarCompletion_pair p
local notation "N" => p3boMarkedNormal p v
local notation "sc" => omegaHaarCompletion_scale p
local notation "df" => omegaHaarCompletion_difference p
local notation "e" => r163EdgeUnit p (omegaParent TreeN.zero v,omegaIncoming TreeN.zero v)

structure P3bxDisjointMarks (q : TreeN) (L : List (List TreeN)) : Prop where
  nodup : NodupL L
  block : ∀ C, InL C L → NodupL C ∧ countL C = q
  separated : ∀ C D, InL C L → InL D L → C ≠ D → ∀ i, InL i D → ¬ InL i C

def p3bxFreshMarks (q : TreeN) : TreeN → List (List TreeN)
  | [] => []
  | _::m => let L := p3bxFreshMarks q m; omegaFreshChildFamily (bindL id L) q :: L

theorem p3bx_fresh_marks_count (q : TreeN) : ∀ m, countL (p3bxFreshMarks q m) = m := by
  intro m
  induction m with
  | nil => rfl
  | cons z m ih =>
    cases z
    change TreeN.succ (countL (p3bxFreshMarks q m)) = TreeN.succ m
    exact congrArg TreeN.succ ih

theorem p3bx_fresh_marks_spec (q : TreeN) : ∀ m, P3bxDisjointMarks (TreeN.succ q) (p3bxFreshMarks (TreeN.succ q) m) := by
  intro m
  induction m with
  | nil => exact ⟨trivial,fun _ h => h.elim,fun _ _ h => h.elim⟩
  | cons z m ih =>
    cases z
    let L := p3bxFreshMarks (TreeN.succ q) m
    let C := omegaFreshChildFamily (bindL id L) (TreeN.succ q)
    have hC : NodupL C ∧ countL C = TreeN.succ q :=
      ⟨omegaFreshChildFamily_nodup _ _,omegaFreshChildFamily_count _ _⟩
    have hf : ∀ D, InL D L → ∀ i, InL i C → ¬ InL i D := by
      intro D hD i hi hd
      exact omegaFreshChildFamily_disjoint (bindL id L) (TreeN.succ q) i hi
        ((LocalStar.inL_bindL_iff id L i).mpr ⟨D,hD,hd⟩)
    have hn : ¬ InL C L := by
      intro h
      let i := omegaFreshChildLabel (appL (bindL id L) (omegaFreshChildFamily (bindL id L) q))
      have hi : InL i C := Or.inl rfl
      exact hf C h i hi hi
    change P3bxDisjointMarks (TreeN.succ q) (C::L)
    refine ⟨⟨hn,ih.nodup⟩,?_,?_⟩
    · intro A hA
      cases hA with
      | inl he => rw [he]; exact hC
      | inr ht => exact ih.block A ht
    · intro A B hA hB hne i hi hj
      cases hA with
      | inl he =>
        subst A
        cases hB with
        | inl he => exact hne he.symm
        | inr ht => exact hf B ht i hj hi
      | inr ht =>
        cases hB with
        | inl he =>
          subst B
          exact hf A ht i hi hj
        | inr hu => exact ih.separated A B ht hu hne i hi hj

theorem p3bx_marked_incoming_pair (cs : List TreeN) (hc : NodupL cs) : E (N cs) (sc (-𝟙) e) = 𝟙 := by
  have h := p3bq_incoming_normal_pair p (omegaParent TreeN.zero v) (omegaIncoming TreeN.zero v) cs hc
  rw [omegaStep_parent] at h
  rw [omegaHaarCompletion_pair_scale_right,h,neg_mul_neg,one_mul]

theorem p3bx_block_row (q : TreeN) (L : List (List TreeN)) (h : P3bxDisjointMarks q L)
    (C : List TreeN) (hC : InL C L) :
    SComplex.sumRL L (fun D => E (N C) (N D)) = TreeR.ofQ (natCast q) + TreeR.ofQ (natCast (countL L)) := by
  calc
    _ = SComplex.sumRL L (fun D => TreeR.ofQ (pt C D) * TreeR.ofQ (natCast q) + 𝟙) := by
      apply SComplex.sumRL_congr
      intro D hD
      by_cases he : D = C
      · subst D
        rw [pt_self,TreeR.ofQ_one,one_mul,p3bw_marked_normal_energy p v C (h.block C hC).1,(h.block C hC).2]
        change TreeR.ofQ ((𝟙 : QStar) + natCast q) = _
        rw [TreeR.ofQ_add,TreeR.ofQ_one,add_comm (𝟙 : TreeR QStar)]
      · rw [p3bx_disjoint_marked_pair p v C D (h.block C hC).1 (h.separated C D hC hD (fun h' => he h'.symm)),pt_ne he,TreeR.ofQ_zero,zero_mul,zero_add]
    _ = _ := by
      rw [SComplex.sumRL_add,SComplex.sumRL_pt_mem h.nodup hC,r164RealSumOnes]

def p3bxMarkFit (L : List (List TreeN)) (s : TreeR QStar) : H :=
  p3bFiniteLinearSum p L N (fun _ => s)

theorem p3bx_block_fit_normal (q : TreeN) (L : List (List TreeN)) (h : P3bxDisjointMarks q L) (s : TreeR QStar)
    (hs : s*(TreeR.ofQ (natCast q) + TreeR.ofQ (natCast (countL L))) = 𝟙) :
    p3buNormalEquation p L N (fun _ => s) (sc (-𝟙) e) := by
  intro C hC
  rw [SComplex.sumRL_mul_left,p3bx_block_row p v q L h C hC,hs,p3bx_marked_incoming_pair p v C (h.block C hC).1]

theorem p3bx_block_fit_energy (q : TreeN) (L : List (List TreeN)) (h : P3bxDisjointMarks q L) (s : TreeR QStar)
    (hs : s*(TreeR.ofQ (natCast q) + TreeR.ofQ (natCast (countL L))) = 𝟙) :
    E (p3bxMarkFit p v L s) (p3bxMarkFit p v L s) = s * TreeR.ofQ (natCast (countL L)) := by
  let X := sc (-𝟙) e
  let U := p3bxMarkFit p v L s
  have h0 := p3bu_normal_residual_span p L N (fun _ => s) (fun _ => s) X (p3bx_block_fit_normal p v q L h s hs)
  change E (df X U) U = 𝟘 at h0
  rw [omegaHaarCompletion_pair_difference_left] at h0
  have he : E X U = E U U := CRing.eq_of_add_neg_eq_zero h0
  change E U U = _
  rw [← he]
  unfold U p3bxMarkFit
  rw [p3b_finite_linear_sum_pair,SComplex.sumRL_mul_left]
  rw [SComplex.sumRL_congr L (fun C hC => (omegaHaarCompletion_pair_comm p X (N C)).trans (p3bx_marked_incoming_pair p v C (h.block C hC).1)),r164RealSumOnes]

theorem p3bx_block_fit_error (q : TreeN) (L : List (List TreeN)) (h : P3bxDisjointMarks q L) (s : TreeR QStar)
    (hs : s*(TreeR.ofQ (natCast q) + TreeR.ofQ (natCast (countL L))) = 𝟙) :
    let X := sc (-𝟙) e
    let U := p3bxMarkFit p v L s
    E (df X U) (df X U) = s * TreeR.ofQ (natCast q) := by
  dsimp only
  let X := sc (-𝟙) e
  let U := p3bxMarkFit p v L s
  have hX : E X X = 𝟙 := by
    unfold X
    rw [omegaHaarCompletion_pair_scale_left,omegaHaarCompletion_pair_scale_right,r163EdgeUnit_pair_self,mul_one,neg_mul_neg,one_mul]
  have he := p3bu_normal_source_energy p L N (fun _ => s) X X (p3bx_block_fit_normal p v q L h s hs) (fun _ _ => rfl)
  change E X X = E U U + E (df X U) (df X U) at he
  have hU := p3bx_block_fit_energy p v q L h s hs
  change E U U = _ at hU
  rw [hX,hU] at he
  apply CRing.add_left_cancel (a := s * TreeR.ofQ (natCast (countL L)))
  calc
    _ = 𝟙 := he.symm
    _ = _ := by rw [add_comm (s * TreeR.ofQ (natCast (countL L))) (s * TreeR.ofQ (natCast q)),← left_distrib,hs]

theorem p3bx_fresh_fit_exact (q m : TreeN) :
    let L := p3bxFreshMarks (TreeN.succ q) m
    let s := TreeR.ofQ (inv (natCast (TreeN.succ q) + natCast m))
    let D := df (sc (-𝟙) e) (p3bxMarkFit p v L s)
    E D D = TreeR.ofQ (inv (natCast (TreeN.succ q) + natCast m) * natCast (TreeN.succ q)) := by
  dsimp only
  let L := p3bxFreshMarks (TreeN.succ q) m
  let s : TreeR QStar := TreeR.ofQ (inv (natCast (TreeN.succ q) + natCast m))
  have hpos : (𝟘 : QStar) < natCast (TreeN.succ q) + natCast m :=
    by rw [← natCast_add,TreeN.succ_add]; exact natCast_pos (TreeN.zero_lt_succ (q+m))
  have hs : s*(TreeR.ofQ (natCast (TreeN.succ q)) + TreeR.ofQ (natCast (countL L))) = 𝟙 := by
    rw [show countL L = m from p3bx_fresh_marks_count _ _,← TreeR.ofQ_add]
    unfold s
    rw [← TreeR.ofQ_mul,inv_mul_cancel' (LocalStar.ne_zero_of_pos hpos),TreeR.ofQ_one]
  exact (p3bx_block_fit_error p v (TreeN.succ q) L (p3bx_fresh_marks_spec q m) s hs).trans (TreeR.ofQ_mul _ _).symm

theorem p3bx_fresh_fit_precision (q k : TreeN) :
    let m := TreeN.succ q * twoPow k
    let L := p3bxFreshMarks (TreeN.succ q) m
    let s := TreeR.ofQ (inv (natCast (TreeN.succ q) + natCast m))
    let D := df (sc (-𝟙) e) (p3bxMarkFit p v L s)
    E D D ≤ TreeR.ofQ (eps (K := QStar) k) := by
  dsimp only
  rw [p3bx_fresh_fit_exact p v q (TreeN.succ q * twoPow k)]
  apply TreeR.ofQ_le_ofQ
  let a : QStar := natCast (TreeN.succ q)
  let t : QStar := natCast (twoPow k)
  have ha : 𝟘 < a := natCast_pos (TreeN.zero_lt_succ q)
  have ht : 𝟘 < t := natCast_twoPow_pos k
  have hpos : 𝟘 < a*t := TOField.mul_pos ha ht
  have hle : a*t ≤ a+a*t := by
    rw [add_comm a (a*t)]
    exact le_add_of_nonneg_right (le_of_lt ha)
  rw [natCast_mul]
  change inv (a+a*t)*a ≤ inv t
  calc
    _ ≤ inv (a*t)*a := mul_le_mul_of_nonneg_right (le_of_lt ha) (inv_le_inv hpos hle)
    _ = _ := by
      rw [inv_mul_distrib (ne_zero_of_pos ha) (ne_zero_of_pos ht),mul_right_comm,inv_mul_cancel' (ne_zero_of_pos ha),one_mul]

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.P3bxDisjointMarks
#print axioms LocalStar.Rootless.p3bxFreshMarks
#print axioms LocalStar.Rootless.p3bx_fresh_marks_count
#print axioms LocalStar.Rootless.p3bx_fresh_marks_spec
#print axioms LocalStar.Rootless.p3bx_marked_incoming_pair
#print axioms LocalStar.Rootless.p3bx_block_row
#print axioms LocalStar.Rootless.p3bxMarkFit
#print axioms LocalStar.Rootless.p3bx_block_fit_normal
#print axioms LocalStar.Rootless.p3bx_block_fit_energy
#print axioms LocalStar.Rootless.p3bx_block_fit_error
#print axioms LocalStar.Rootless.p3bx_fresh_fit_exact

#print axioms LocalStar.Rootless.p3bx_fresh_fit_precision
