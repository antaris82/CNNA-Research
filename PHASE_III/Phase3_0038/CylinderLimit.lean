import Phase3_0038.PrefixBridge
import TreeAnalysis.CompletenessStrength

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless

structure P3amScale (K : Type) [TOField K] where
  weight : TreeN → K
  positive : ∀ n, 𝟘 < weight n
  decreasing : ∀ i j, TreeN.PathLT i j → weight j < weight i
  modulus : TreeN → TreeN
  small : ∀ k n, TreeN.PathLE (modulus k) n → weight n ≤ eps k

section
variable {K α : Type} [TOField K] [DecidableEq α]

theorem p3am_scale_antitone (S : P3amScale K) (n m : TreeN) (h : TreeN.PathLE n m) : S.weight m ≤ S.weight n := by
  rcases TreeN.eq_or_lt_of_le h with he | hl
  · rw [he]
    exact TOField.le_refl _
  · exact TOField.le_of_lt (S.decreasing n m hl)

def p3amUpper (S : P3amScale K) (r s : Ray α) (n : TreeN) : K := S.weight (p3amPrefixCap r s n)

theorem p3am_upper_symm (S : P3amScale K) (r s : Ray α) (n : TreeN) : p3amUpper S r s n = p3amUpper S s r n := by
  unfold p3amUpper
  rw [p3am_cap_symm r s n]

theorem p3am_upper_triangle (S : P3amScale K) (r s t : Ray α) (n : TreeN) :
    p3amUpper S r t n ≤ p3amUpper S r s n ∨ p3amUpper S r t n ≤ p3amUpper S s t n := by
  unfold p3amUpper
  rcases TreeN.le_or_lt (p3amPrefixCap r s n) (p3amPrefixCap s t n) with h | h
  · exact Or.inl (p3am_scale_antitone S _ _ (p3am_cap_trans r s t n _ (TreeN.le_refl _) h))
  · exact Or.inr (p3am_scale_antitone S _ _ (p3am_cap_trans r s t n _ (TreeN.le_of_lt h) (TreeN.le_refl _)))

theorem p3am_upper_ordered (S : P3amScale K) (r s : Ray α) (n m : TreeN) (h : TreeN.PathLE n m) :
    p3amUpper S r s m ≤ p3amUpper S r s n ∧ p3amUpper S r s n ≤ p3amUpper S r s m + S.weight n := by
  refine ⟨p3am_scale_antitone S _ _ (p3am_cap_mono r s n m h),?_⟩
  letI : Decidable (Ray.Agree n r s) := Ray.decAgree n r s
  by_cases ha : Ray.Agree n r s
  · unfold p3amUpper
    rw [(p3am_cap_full_iff r s n).2 ha]
    have he := TOField.le_add_of_nonneg_right (x := S.weight n) (TOField.le_of_lt (S.positive (p3amPrefixCap r s m)))
    rw [add_comm (S.weight n)] at he
    exact he
  · unfold p3amUpper
    rw [p3am_cap_stable r s n m h ha]
    exact TOField.le_add_of_nonneg_right (TOField.le_of_lt (S.positive n))

theorem p3am_upper_error (S : P3amScale K) (r s : Ray α) (n m : TreeN) (h : TreeN.PathLE n m) :
    abs (p3amUpper S r s n + -p3amUpper S r s m) ≤ S.weight n := by
  have he := p3am_upper_ordered S r s n m h
  rw [TOField.abs_of_zero_le (TOField.sub_nonneg_of_le he.1)]
  apply TOField.sub_le_of_le_add
  rw [add_comm]
  exact he.2

theorem p3am_upper_modulus (S : P3amScale K) (r s : Ray α) : IsModulus (p3amUpper S r s) S.modulus := by
  intro k n m hn hm
  rcases TreeN.le_or_lt n m with h | h
  · exact TOField.le_trans (p3am_upper_error S r s n m h) (S.small k n hn)
  · rw [TOField.abs_sub_comm]
    exact TOField.le_trans (p3am_upper_error S r s m n (TreeN.le_of_lt h)) (S.small k m hm)

def p3amULName (S : P3amScale K) (r s : Ray α) : CSeq K := ⟨p3amUpper S r s,S.modulus,p3am_upper_modulus S r s⟩

def p3amUL (S : P3amScale K) (r s : Ray α) : TreeR K := mkR (p3amULName S r s)

theorem p3am_ul_close (S : P3amScale K) (r s : Ray α) (k n : TreeN) (h : TreeN.PathLE (S.modulus k) n) :
    RClose (ofQ (p3amUpper S r s n)) (p3amUL S r s) (eps k) :=
  TreeR.mkR_close_seq (p3amULName S r s) h

theorem p3am_ul_bounds (S : P3amScale K) (r s : Ray α) (n : TreeN) :
    p3amUL S r s ≤ ofQ (p3amUpper S r s n) ∧
    ofQ (p3amUpper S r s n) ≤ p3amUL S r s + ofQ (S.weight n) := by
  constructor
  · apply TreeR.le_of_forall_le_add_eps
    intro k
    let m := TreeN.maxN n (S.modulus k)
    have hc := (p3am_ul_close S r s k m (TreeN.le_maxN_right _ _)).2
    have hb := (p3am_upper_ordered S r s n m (TreeN.le_maxN_left _ _)).1
    exact TreeR.le_trans hc (TreeR.add_le_add_right _ (TreeR.ofQ_le_ofQ hb))
  · apply TreeR.le_of_forall_le_add_eps
    intro k
    let m := TreeN.maxN n (S.modulus k)
    have hc := (p3am_ul_close S r s k m (TreeN.le_maxN_right _ _)).1
    have hb := TreeR.ofQ_le_ofQ (p3am_upper_ordered S r s n m (TreeN.le_maxN_left _ _)).2
    rw [TreeR.ofQ_add] at hb
    have he := TreeR.le_trans hb (TreeR.add_le_add_right (ofQ (S.weight n)) hc)
    rw [add_right_comm] at he
    exact he

theorem p3am_ul_nonneg (S : P3amScale K) (r s : Ray α) : 𝟘 ≤ p3amUL S r s := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  have hc := (p3am_ul_close S r s k (S.modulus k) (TreeN.le_refl _)).1
  rw [← TreeR.ofQ_zero]
  exact TreeR.le_trans (TreeR.ofQ_le_ofQ (TOField.le_of_lt (S.positive (p3amPrefixCap r s (S.modulus k))))) hc

theorem p3am_ul_stable (S : P3amScale K) (r s : Ray α) (n : TreeN) (h : ¬ Ray.Agree n r s) :
    p3amUL S r s = ofQ (p3amUpper S r s n) := by
  apply TreeR.le_antisymm (p3am_ul_bounds S r s n).1
  apply TreeR.le_of_forall_le_add_eps
  intro k
  let m := TreeN.maxN n (S.modulus k)
  have he := (p3am_ul_close S r s k m (TreeN.le_maxN_right _ _)).1
  unfold p3amUpper at he
  rw [p3am_cap_stable r s n m (TreeN.le_maxN_left _ _) h] at he
  exact he

theorem p3am_ul_agree_iff (S : P3amScale K) (r s : Ray α) (n : TreeN) :
    p3amUL S r s ≤ ofQ (S.weight n) ↔ Ray.Agree n r s := by
  constructor
  · intro h
    letI : Decidable (Ray.Agree n r s) := Ray.decAgree n r s
    by_cases ha : Ray.Agree n r s
    · exact ha
    · have hlt : TreeN.PathLT (p3amPrefixCap r s n) n := by
        rcases TreeN.eq_or_lt_of_le (p3am_cap_bound r s n) with he | hl
        · exact False.elim (ha ((p3am_cap_full_iff r s n).1 he))
        · exact hl
      rw [p3am_ul_stable S r s n ha] at h
      exact False.elim (TOField.not_lt_of_le (TreeR.le_of_ofQ_le h) (S.decreasing _ _ hlt))
  · intro h
    have he := (p3am_ul_bounds S r s n).1
    unfold p3amUpper at he
    rw [(p3am_cap_full_iff r s n).2 h] at he
    exact he

theorem p3am_ul_zero_iff (S : P3amScale K) (r s : Ray α) : p3amUL S r s = 𝟘 ↔ r = s := by
  constructor
  · intro h
    apply Ray.eq_of_agree_all
    intro n
    apply (p3am_ul_agree_iff S r s n).1
    rw [h,← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (S.positive n))
  · intro h
    subst s
    apply TreeR.le_antisymm _ (p3am_ul_nonneg S r r)
    apply TreeR.le_of_forall_le_add_eps
    intro k
    rw [zero_add]
    exact TreeR.le_trans ((p3am_ul_agree_iff S r r (S.modulus k)).2 (Ray.agree_refl _ _))
      (TreeR.ofQ_le_ofQ (S.small k _ (TreeN.le_refl _)))

theorem p3am_ul_symm (S : P3amScale K) (r s : Ray α) : p3amUL S r s = p3amUL S s r := by
  have h := TreeR.ofQ_seq_converges (p3amULName S r s)
  have h' := TreeR.ofQ_seq_converges (p3amULName S s r)
  change TreeR.ConvergesTo (fun n => ofQ (p3amUpper S r s n)) (p3amUL S r s) at h
  change TreeR.ConvergesTo (fun n => ofQ (p3amUpper S s r n)) (p3amUL S s r) at h'
  have he : (fun n => ofQ (p3amUpper S r s n)) = (fun n => ofQ (p3amUpper S s r n)) :=
    funext (fun n => congrArg (fun q : K => ofQ q) (p3am_upper_symm S r s n))
  rw [he] at h
  exact TreeR.limit_unique h h'

theorem p3am_ul_strong (S : P3amScale K) (r s t : Ray α) (z : TreeR K)
    (hr : p3amUL S r s ≤ z) (hs : p3amUL S s t ≤ z) : p3amUL S r t ≤ z := by
  apply TreeR.le_of_forall_le_add_eps
  intro k
  let n := S.modulus k
  have hc := (p3am_ul_bounds S r t n).1
  rcases p3am_upper_triangle S r s t n with h | h
  · exact TreeR.le_trans hc (TreeR.le_trans (TreeR.ofQ_le_ofQ h)
      (TreeR.le_trans (p3am_ul_close S r s k n (TreeN.le_refl _)).1 (TreeR.add_le_add_right _ hr)))
  · exact TreeR.le_trans hc (TreeR.le_trans (TreeR.ofQ_le_ofQ h)
      (TreeR.le_trans (p3am_ul_close S s t k n (TreeN.le_refl _)).1 (TreeR.add_le_add_right _ hs)))

theorem p3am_ul_positive_of_not_agree (S : P3amScale K) (r s : Ray α) (n : TreeN) (h : ¬ Ray.Agree n r s) :
    𝟘 < p3amUL S r s := by
  rw [p3am_ul_stable S r s n h,← TreeR.ofQ_zero]
  exact TreeR.ofQ_lt_ofQ (S.positive (p3amPrefixCap r s n))

theorem p3am_ul_triangle (S : P3amScale K) (r s t : Ray α) :
    p3amUL S r t ≤ p3amUL S r s + p3amUL S s t := by
  apply p3am_ul_strong S r s t
  · have h := TreeR.add_le_add_left (p3amUL S r s) (p3am_ul_nonneg S s t)
    rw [add_zero] at h
    exact h
  · have h := TreeR.add_le_add_right (p3amUL S s t) (p3am_ul_nonneg S r s)
    rw [zero_add] at h
    exact h

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.P3amScale
#print axioms LocalStar.Rootless.p3am_scale_antitone
#print axioms LocalStar.Rootless.p3amUpper
#print axioms LocalStar.Rootless.p3am_upper_symm
#print axioms LocalStar.Rootless.p3am_upper_triangle
#print axioms LocalStar.Rootless.p3am_upper_ordered
#print axioms LocalStar.Rootless.p3am_upper_error
#print axioms LocalStar.Rootless.p3am_upper_modulus
#print axioms LocalStar.Rootless.p3amULName
#print axioms LocalStar.Rootless.p3amUL
#print axioms LocalStar.Rootless.p3am_ul_close
#print axioms LocalStar.Rootless.p3am_ul_bounds
#print axioms LocalStar.Rootless.p3am_ul_nonneg
#print axioms LocalStar.Rootless.p3am_ul_stable
#print axioms LocalStar.Rootless.p3am_ul_agree_iff
#print axioms LocalStar.Rootless.p3am_ul_zero_iff
#print axioms LocalStar.Rootless.p3am_ul_symm
#print axioms LocalStar.Rootless.p3am_ul_strong
#print axioms LocalStar.Rootless.p3am_ul_positive_of_not_agree
#print axioms LocalStar.Rootless.p3am_ul_triangle
