import Phase3_0212.NativeSixPfaffian
import Phase3_0212.ThreeSevenNonsquare
-- CL-27 (claim 5552422826914b14a2b3864e80670f31): accepted candidate NativeSixObstruction.lean, body verbatim, intra-candidate imports renamed to Phase3_0212; integrated as native module Phase3_0212.NativeSixObstruction.

namespace LocalStar.CNNA27

private abbrev clCertZero : PolyId.PE := PolyId.PE.zero
private abbrev clCertOne : PolyId.PE := PolyId.PE.one
private abbrev clCertA : PolyId.PE := PolyId.PE.var (TreeN.zero)
private abbrev clCertB : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.zero))
private abbrev clCertC : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.succ (TreeN.zero)))
private abbrev clCertD : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))
private abbrev clCertE : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero)))))
private abbrev clCertF : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.zero))))))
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

theorem skew_ident (v : LocalStar.COp sixPath) (h : ∀ i j, v i j = -v j i) : iSkew v = v := by
  funext i j
  unfold iSkew
  by_cases e : i=j
  · subst j
    rw [ite_eq_left rfl,skew_zero (h i i)]
  · rw [ite_eq_right e]
    by_cases hlt : TreeN.PathLT i.idx j.idx
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right hlt,← h i j]

private theorem frob_eye (p : QStar) : frob (eyeM (n := sixPath) p) = sixQ*sq p := by
  unfold frob
  simp only [eye_apply]
  have he : ∀ i : Child sixPath, FinSum.sumC sixPath (fun j => sq (if i=j then p else 𝟘)) = sq p := by
    intro i
    rw [← FinSum.sumC_delta sixPath i (sq p)]
    apply congrArg (FinSum.sumC sixPath)
    funext j
    by_cases h : i=j
    · rw [h,ite_eq_left rfl,FinSum.delta_self]
    · rw [ite_eq_right h,FinSum.delta_ne _ (Ne.symm h),sq,zero_mul]
  simp only [he]
  simp only [FinSum.sumC_first,FinSum.sumC_nil]
  change sq p + (sq p + (sq p + (sq p + (sq p + (sq p + 𝟘))))) = _
  unfold sixQ threeQ
  exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [sq p]) (show PolyId.polyCheck (clCertA + (clCertA + (clCertA + (clCertA + (clCertA + (clCertA + clCertZero)))))) ((((clCertOne + clCertOne) + clCertOne) + ((clCertOne + clCertOne) + clCertOne)) * clCertA) = true from by decide +kernel))

private theorem frob_diag_of_gram (A : LocalStar.COp sixPath) {p : QStar}
    (h : FullLie.mulC (trM A) A = eyeM p) : frob A = sixQ*p := by
  calc
    _ = FinSum.sumC sixPath (fun i => FullLie.mulC (trM A) A i i) := FinSum.sumC_swap _ _ _
    _ = _ := by
      rw [h]
      simp only [eye_apply,ite_true]
      simp only [FinSum.sumC_first,FinSum.sumC_nil]
      change p+(p+(p+(p+(p+(p+𝟘))))) = _
      unfold sixQ threeQ
      exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [p]) (show PolyId.polyCheck (clCertA + (clCertA + (clCertA + (clCertA + (clCertA + (clCertA + clCertZero)))))) ((((clCertOne + clCertOne) + clCertOne) + ((clCertOne + clCertOne) + clCertOne)) * clCertA) = true from by decide +kernel))

theorem skew_six_square {p : QStar} (hp : p ≠ 𝟘) (A : LocalStar.COp sixPath)
    (hS : ∀ i j, A i j = -A j i) (hG : FullLie.mulC (trM A) A = eyeM p) :
    ∃ r : QStar, sq r = p := by
  let k := adj A
  let r := inv p*pf6 A
  have hK : FullLie.mulC A k = eyeM (pf6 A) := by
    have h := adj_mul A
    rw [skew_ident A hS] at h
    exact h
  have hL : FullLie.smulC p k = FullLie.smulC (pf6 A) (trM A) := calc
    _ = FullLie.mulC (FullLie.mulC (trM A) A) k := by rw [hG,eye_left]
    _ = FullLie.mulC (trM A) (FullLie.mulC A k) := FullLie.mulC_assoc _ _ _
    _ = _ := by rw [hK,eye_right]
  have hkr : k = FullLie.smulC r (trM A) := by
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
    _ = (fourQ*(sq r*(sixQ*p))+twoQ*(sixQ*sq p)) + -(twoQ*(sixQ*sq p)) := by exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [fourQ, sixQ, p, sq r, twoQ, sq p]) (show PolyId.polyCheck ((clCertA * (clCertB * clCertC)) * clCertD) (((clCertA * (clCertD * (clCertB * clCertC))) + (clCertE * (clCertB * clCertF))) + (-(clCertE * (clCertB * clCertF)))) = true from by decide +kernel))
    _ = sq (sixQ*p) + -(twoQ*(sixQ*sq p)) := by rw [← hN]
    _ = _ := by unfold sq sixQ threeQ fourQ twoQ; exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [p]) (show PolyId.polyCheck ((((((clCertOne + clCertOne) + clCertOne) + ((clCertOne + clCertOne) + clCertOne)) * clCertA) * ((((clCertOne + clCertOne) + clCertOne) + ((clCertOne + clCertOne) + clCertOne)) * clCertA)) + (-((clCertOne + clCertOne) * ((((clCertOne + clCertOne) + clCertOne) + ((clCertOne + clCertOne) + clCertOne)) * (clCertA * clCertA))))) ((((clCertOne + clCertOne) * (clCertOne + clCertOne)) * ((((clCertOne + clCertOne) + clCertOne) + ((clCertOne + clCertOne) + clCertOne)) * clCertA)) * clCertA) = true from by decide +kernel))


theorem native_eight_diagonal_no_composition : ¬ Nonempty (Composition (E sixPath) sevenQ) := by
  rintro ⟨c⟩
  have hp : (sevenQ : QStar) ≠ 𝟘 := of_decide_eq_false (inst := decEqK _ _) rfl
  have h : FullLie.mulC (trM (A c)) (A c) = eyeM sevenQ := by
    funext i j
    rw [eye_apply]
    exact a_gram hp c i j
  obtain ⟨r,hr⟩ := skew_six_square hp (A c) (a_skew hp c) h
  exact seven_not_square r hr

end LocalStar.CNNA27
