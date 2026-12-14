import SkewSixCertificate

namespace LocalStar.CNNA27
open CSR CRing TField

set_option maxHeartbeats 5000000
set_option maxRecDepth 3000

abbrev twoQ : QStar := 𝟙+𝟙
abbrev fourQ : QStar := twoQ*twoQ
abbrev sixQ : QStar := threeQ+threeQ

private theorem skew_zero {p : QStar} (h : p = -p) : p = 𝟘 := by
  apply mul_left_cancel' (LocalStar.two_ne_zero' : twoQ ≠ 𝟘)
  rw [LocalStar.two_mul',mul_zero]
  exact (congrArg (fun z => z+p) h).trans (neg_add_cancel p)

theorem skew_ident (v : Mat 6) (h : ∀ i j, v i j = -v j i) : iSkew v = v := by
  funext i j
  unfold iSkew
  by_cases e : i=j
  · subst j
    rw [ite_eq_left rfl,skew_zero (h i i)]
  · rw [ite_eq_right e]
    by_cases hlt : i<j
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt,← h i j]

private theorem frob_eye (p : QStar) : frob (eyeM (n := 6) p) = sixQ*sq p := by
  unfold frob eyeM
  have he : ∀ i : Fin 6, sumF 6 (fun j => sq (if i=j then p else 𝟘)) = sq p := by
    intro i
    rw [← sum_delta i (sq p)]
    apply congrArg (sumF 6)
    funext j
    by_cases h : i=j
    · rw [ite_eq_left h,ite_eq_left h.symm]
    · rw [ite_eq_right h,ite_eq_right (Ne.symm h),sq,zero_mul]
  simp only [he]
  change sq p + (sq p + (sq p + (sq p + (sq p + (sq p + 𝟘))))) = _
  unfold sixQ threeQ
  cnna27_ring

private theorem frob_diag_of_gram (A : Mat 6) {p : QStar}
    (h : mulM (trM A) A = eyeM p) : frob A = sixQ*p := by
  calc
    _ = sumF 6 (fun i => mulM (trM A) A i i) := sum_swap _
    _ = _ := by
      rw [h]
      simp only [eyeM,ite_true]
      change p+(p+(p+(p+(p+(p+𝟘))))) = _
      unfold sixQ threeQ
      cnna27_ring

theorem skew_six_square {p : QStar} (hp : p ≠ 𝟘) (A : Mat 6)
    (hS : ∀ i j, A i j = -A j i) (hG : mulM (trM A) A = eyeM p) :
    ∃ r : QStar, sq r = p := by
  let k := adj A
  let r := inv p*pf6 A
  have hK : mulM A k = eyeM (pf6 A) := by
    have h := adj_mul A
    rw [skew_ident A hS] at h
    exact h
  have hL : scM p k = scM (pf6 A) (trM A) := calc
    _ = mulM (mulM (trM A) A) k := by rw [hG,eye_left]
    _ = mulM (trM A) (mulM A k) := mul_assocM _ _ _
    _ = _ := by rw [hK,eye_right]
  have hkr : k = scM r (trM A) := by
    funext i j
    have h := congrFun (congrFun hL i) j
    change p*k i j = pf6 A*A j i at h
    apply mul_left_cancel' hp
    change p*k i j = p*(r*A j i)
    unfold r
    rw [← mul_assoc,← mul_assoc,mul_inv_cancel' hp,one_mul]
    exact h
  have hA := frob_diag_of_gram A hG
  have hN := norm_identity A
  rw [skew_ident A hS,hG] at hN
  change sq (frob A) = fourQ*frob k + twoQ*frob (eyeM p) at hN
  rw [hkr,frob_sc,frob_tr,hA,frob_eye] at hN
  have hc : fourQ*(sixQ*p) ≠ 𝟘 := by
    intro h
    have he : (fourQ*sixQ)*p = 𝟘 := by rw [mul_assoc,h]
    have hn : (fourQ*sixQ : QStar) ≠ 𝟘 := by
      intro q
      have qz := TOField.le_of_eq q
      exact False.elim ((by decide : ¬ (fourQ*sixQ : QStar) ≤ 𝟘) qz)
    exact hp (eq_zero_of_mul_eq_zero_left hn he)
  refine ⟨r,mul_left_cancel' hc ?_⟩
  calc
    _ = (fourQ*(sq r*(sixQ*p))+twoQ*(sixQ*sq p)) + -(twoQ*(sixQ*sq p)) := by cnna27_ring
    _ = sq (sixQ*p) + -(twoQ*(sixQ*sq p)) := by rw [← hN]
    _ = _ := by unfold sq sixQ threeQ fourQ twoQ; cnna27_ring

private theorem three_ne : (threeQ : QStar) ≠ 𝟘 := by
  intro h
  exact three_not_square 𝟘 ((zero_mul (𝟘 : QStar)).trans h.symm)

private theorem seven_ne : (sevenQ : QStar) ≠ 𝟘 := by
  intro h
  exact seven_not_square 𝟘 ((zero_mul (𝟘 : QStar)).trans h.symm)

private theorem times_square_nonsquare {p s : QStar} (hs : s ≠ 𝟘)
    (h : ∀ x : QStar, sq x ≠ p) (x : QStar) : sq x ≠ p*sq s := by
  intro hx
  apply h (x*inv s)
  unfold sq at hx ⊢
  rw [LocalStar.FiveSq.id_q1,hx,mul_assoc,← LocalStar.FiveSq.id_q1,
      mul_inv_cancel' hs,one_mul,mul_one]

theorem gram_four_discriminant_nonsquare (x : QStar) :
    sq x ≠ threeQ*(threeQ*threeQ) :=
  times_square_nonsquare three_ne three_not_square x

theorem gram_eight_discriminant_nonsquare (x : QStar) :
    sq x ≠ sevenQ*sq (sevenQ*sevenQ*sevenQ) := by
  have h : sevenQ*sevenQ*sevenQ ≠ 𝟘 := by
    intro he
    have hh := eq_zero_of_mul_eq_zero_left seven_ne (by rw [← mul_assoc]; exact he)
    exact seven_ne (eq_zero_of_mul_eq_zero_left seven_ne hh)
  exact times_square_nonsquare h seven_not_square x

theorem no_four : ¬ Nonempty (Composition 3 threeQ) := by
  intro ⟨c⟩
  have hz := skew_zero (a_skew three_ne c 0 0)
  have he := a_gram three_ne c 0 0
  change A c 0 0*A c 0 0 + (A c 1 0*A c 1 0+𝟘) = threeQ at he
  rw [hz,zero_mul,zero_add,add_zero] at he
  exact three_not_square _ he

theorem no_eight : ¬ Nonempty (Composition 7 sevenQ) := by
  intro ⟨c⟩
  have hg : mulM (trM (A c)) (A c) = eyeM sevenQ := by
    funext i j
    exact a_gram seven_ne c i j
  obtain ⟨r,hr⟩ := skew_six_square seven_ne (A c) (a_skew seven_ne c) hg
  exact seven_not_square r hr

end LocalStar.CNNA27
