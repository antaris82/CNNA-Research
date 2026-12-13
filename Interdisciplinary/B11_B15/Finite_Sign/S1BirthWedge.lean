import LocalStar.ComplexStructure
import LocalStar.ResponseGenesisBirthHistoryStages

open CSR CRing TField TOField FinSum

namespace LocalStar

variable {b : TreeN}

structure BirthData (A B : Child b → Bool) (n : Child b) : Prop where
  old_subset : ∀ i, A i = true → B i = true
  unique_added : (fun i => B i && !A i) = single n

theorem BirthData.new_absent {A B : Child b → Bool} {n : Child b}
    (H : BirthData A B n) : A n = false := by
  have hx : (fun i => B i && !A i) n = single n n :=
    congrArg (fun f : Child b → Bool => f n) H.unique_added
  rw [single_self] at hx
  change (B n && Bool.not (A n)) = true at hx
  have hnot : Bool.not (A n) = true :=
    (Bool.and_eq_true_iff.mp hx).2
  have bool_not_true_false :
      ∀ x : Bool, Bool.not x = true → x = false := by
    intro x h
    cases x with
    | false => rfl
    | true => cases h
  exact bool_not_true_false (A n) hnot

theorem birth_comm_full {A B : Child b → Bool} {n : Child b}
    (H : BirthData A B n) (u w : LV b) :
    comm (respR B) (respR A) u w =
      wedge (sigR (single n)) (sigR A) u w := by
  rw [comm_respR_wedge_nested H.old_subset u w, H.unique_added]

theorem birth_comm_child {A B : Child b → Bool} {n : Child b}
    (H : BirthData A B n) (i j : Child b) :
    comp (comm (respR B) (respR A)) i j =
      cwedge (ind1 (single n)) (ind1 A) i j := by
  change comm (respR B) (respR A) (LV.leaf i) (LV.leaf j) = _
  rw [birth_comm_full H (LV.leaf i) (LV.leaf j)]
  rfl

theorem birth_gram_det (A : Child b → Bool) (n : Child b)
    (hn : A n = false) :
    gramDet (ind1 (single n)) (ind1 A) = card (K := QStar) b A := by
  have h1 : ChildModule.dot (ind1 (single n)) (ind1 (single n)) = 𝟙 := by
    rw [dot_ind_single]
    change ind (K := QStar) (single n n) = 𝟙
    rw [single_self]
    rfl
  have h2 : ChildModule.dot (ind1 (single n)) (ind1 A) = 𝟘 := by
    rw [dot_ind_single]
    change ind (K := QStar) (A n) = 𝟘
    rw [hn]
    rfl
  have h3 : ChildModule.dot (ind1 A) (ind1 A) = card (K := QStar) b A := by
    change sumC b (fun i => ind (K := QStar) (A i) * ind (A i)) = _
    rw [sumC_congr (fun i => ind_mul_self (K := QStar) (A i))]
    exact (card_eq_sum (K := QStar) b A).symm
  unfold gramDet
  rw [h1, h2, h3, one_mul, zero_mul, neg_zero, add_zero]

theorem birth_gram_pos {A B : Child b → Bool} {n : Child b}
    (H : BirthData A B n) {old : Child b} (hOld : A old = true) :
    𝟘 < gramDet (ind1 (single n)) (ind1 A) := by
  rw [birth_gram_det A n H.new_absent]
  exact card_pos (K := QStar) hOld

theorem birth_comm_sq_plane {A B : Child b → Bool} {n : Child b}
    (H : BirthData A B n) (α β : QStar) (i : Child b) :
    cact (comp (comm (respR B) (respR A)))
        (cact (comp (comm (respR B) (respR A)))
          (fun j => α * ind1 (single n) j + β * ind1 A j)) i =
      -(card (K := QStar) b A) *
        (α * ind1 (single n) i + β * ind1 A i) := by
  have hM : comp (comm (respR B) (respR A)) =
      cwedge (ind1 (single n)) (ind1 A) := by
    funext j k
    exact birth_comm_child H j k
  rw [hM, cwedge_sq_plane, birth_gram_det A n H.new_absent]

theorem birth_comm_skew {A B : Child b → Bool} {n : Child b}
    (_H : BirthData A B n) :
    IsSkewC (comp (comm (respR B) (respR A))) :=
  comp_skew (comm_skew (respR_symm B) (respR_symm A))

end LocalStar

