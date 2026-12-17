import Phase3_0212.NativeRingCertificate
import LocalStar.FiveNonSquare
-- CL-27 (claim 5552422826914b14a2b3864e80670f31): accepted candidate ThreeSevenNonsquare.lean, body verbatim, intra-candidate imports renamed to Phase3_0212; integrated as native module Phase3_0212.ThreeSevenNonsquare.

namespace LocalStar.CNNA27

private abbrev clCertOne : PolyId.PE := PolyId.PE.one
private abbrev clCertA : PolyId.PE := PolyId.PE.var (TreeN.zero)
private abbrev clCertB : PolyId.PE := PolyId.PE.var (TreeN.succ (TreeN.zero))
open CSR CRing TField TreeZ LocalStar.FiveSq


abbrev threeZ : TreeZ := 𝟙 + 𝟙 + 𝟙
abbrev sevenZ : TreeZ := fourS 𝟙 + threeZ
abbrev threeQ : QStar := 𝟙 + 𝟙 + 𝟙
abbrev sevenQ : QStar := fourS 𝟙 + threeQ

private def pZ (r : TreeZ) : TreeZ := fourS 𝟙 * r + threeZ

private theorem four_middle (x y : TreeZ)
    (h : fourS 𝟙*x + 𝟙 = fourS 𝟙*y + threeZ) : False := by
  have he : (𝟙+𝟙 : TreeZ) * ((x+-y)+(x+-y)) = (𝟙+𝟙 : TreeZ)*𝟙 := calc
    _ = (fourS 𝟙*x + 𝟙) + -(fourS 𝟙*y + 𝟙) := by unfold fourS; exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [x, y]) (show PolyId.polyCheck ((clCertOne + clCertOne) * ((clCertA + (-clCertB)) + (clCertA + (-clCertB)))) ((((((clCertOne + clCertOne) + clCertOne) + clCertOne) * clCertA) + clCertOne) + (-(((((clCertOne + clCertOne) + clCertOne) + clCertOne) * clCertB) + clCertOne))) = true from by decide +kernel))
    _ = (fourS 𝟙*y + threeZ) + -(fourS 𝟙*y + 𝟙) := by rw [h]
    _ = _ := by unfold fourS threeZ; exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [y]) (show PolyId.polyCheck ((((((clCertOne + clCertOne) + clCertOne) + clCertOne) * clCertA) + ((clCertOne + clCertOne) + clCertOne)) + (-(((((clCertOne + clCertOne) + clCertOne) + clCertOne) * clCertA) + clCertOne))) ((clCertOne + clCertOne) * clCertOne) = true from by decide +kernel))
  exact z_double_ne_one (x+-y) (TreeZ.mul_left_cancel (by decide) he)

private theorem halve {r m n : TreeZ} (h : m*m = pZ r*(n*n)) :
    ∃ j k : TreeZ, m=j+j ∧ n=k+k ∧ j*j=pZ r*(k*k) := by
  obtain ⟨j,hj⟩ := z_parity m
  obtain ⟨k,hk⟩ := z_parity n
  rcases hj with hm|hm
  · rcases hk with hn|hn
    · refine ⟨j,k,hm,hn,TreeZ.mul_left_cancel fourZ_ne_zero ?_⟩
      calc
        _ = m*m := by rw [hm]; unfold fourS; exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [j]) (show PolyId.polyCheck ((((clCertOne + clCertOne) + clCertOne) + clCertOne) * (clCertA * clCertA)) ((clCertA + clCertA) * (clCertA + clCertA)) = true from by decide +kernel))
        _ = pZ r*(n*n) := h
        _ = _ := by rw [hn]; unfold fourS; exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [pZ r, k]) (show PolyId.polyCheck (clCertA * ((clCertB + clCertB) * (clCertB + clCertB))) ((((clCertOne + clCertOne) + clCertOne) + clCertOne) * (clCertA * (clCertB * clCertB))) = true from by decide +kernel))
    · exfalso
      have l : m*m = (j*j+j*j)+(j*j+j*j) := by rw [hm]; exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [j]) (show PolyId.polyCheck ((clCertA + clCertA) * (clCertA + clCertA)) (((clCertA * clCertA) + (clCertA * clCertA)) + ((clCertA * clCertA) + (clCertA * clCertA))) = true from by decide +kernel))
      let c := (r+r)*(k+k+𝟙)*(k+k+𝟙) +
        (k*k+k*k+k+k) + (k*k+k*k+k+k) + (k*k+k*k+k+k) + 𝟙
      have g : pZ r*(n*n) = c+c+𝟙 := by rw [hn]; unfold pZ fourS c threeZ; exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [r, k]) (show PolyId.polyCheck ((((((clCertOne + clCertOne) + clCertOne) + clCertOne) * clCertA) + ((clCertOne + clCertOne) + clCertOne)) * (((clCertB + clCertB) + clCertOne) * ((clCertB + clCertB) + clCertOne))) (((((((((clCertA + clCertA) * ((clCertB + clCertB) + clCertOne)) * ((clCertB + clCertB) + clCertOne)) + ((((clCertB * clCertB) + (clCertB * clCertB)) + clCertB) + clCertB)) + ((((clCertB * clCertB) + (clCertB * clCertB)) + clCertB) + clCertB)) + ((((clCertB * clCertB) + (clCertB * clCertB)) + clCertB) + clCertB)) + clCertOne) + (((((((clCertA + clCertA) * ((clCertB + clCertB) + clCertOne)) * ((clCertB + clCertB) + clCertOne)) + ((((clCertB * clCertB) + (clCertB * clCertB)) + clCertB) + clCertB)) + ((((clCertB * clCertB) + (clCertB * clCertB)) + clCertB) + clCertB)) + ((((clCertB * clCertB) + (clCertB * clCertB)) + clCertB) + clCertB)) + clCertOne)) + clCertOne) = true from by decide +kernel))
      exact z_even_ne_odd _ _ (l.symm.trans (h.trans g))
  · rcases hk with hn|hn
    · exfalso
      let c := pZ r*(k*k+k*k)
      have g : pZ r*(n*n) = c+c := by rw [hn]; unfold c; exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [pZ r, k]) (show PolyId.polyCheck (clCertA * ((clCertB + clCertB) * (clCertB + clCertB))) ((clCertA * ((clCertB * clCertB) + (clCertB * clCertB))) + (clCertA * ((clCertB * clCertB) + (clCertB * clCertB)))) = true from by decide +kernel))
      exact z_even_ne_odd _ _ (g.symm.trans (h.symm.trans (by rw [hm]; exact id_d5 j k)))
    · exfalso
      apply four_middle (j*j+j) (r*(n*n)+(k*k+k)+(k*k+k)+(k*k+k))
      calc
        _ = m*m := by rw [hm]; unfold fourS; exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [j]) (show PolyId.polyCheck (((((clCertOne + clCertOne) + clCertOne) + clCertOne) * ((clCertA * clCertA) + clCertA)) + clCertOne) (((clCertA + clCertA) + clCertOne) * ((clCertA + clCertA) + clCertOne)) = true from by decide +kernel))
        _ = pZ r*(n*n) := h
        _ = _ := by rw [hn]; unfold pZ fourS threeZ; exact (PolyId.polyCheck_sound (ρ := PolyId.lookup [r, k]) (show PolyId.polyCheck ((((((clCertOne + clCertOne) + clCertOne) + clCertOne) * clCertA) + ((clCertOne + clCertOne) + clCertOne)) * (((clCertB + clCertB) + clCertOne) * ((clCertB + clCertB) + clCertOne))) (((((clCertOne + clCertOne) + clCertOne) + clCertOne) * ((((clCertA * (((clCertB + clCertB) + clCertOne) * ((clCertB + clCertB) + clCertOne))) + ((clCertB * clCertB) + clCertB)) + ((clCertB * clCertB) + clCertB)) + ((clCertB * clCertB) + clCertB))) + ((clCertOne + clCertOne) + clCertOne)) = true from by decide +kernel))

private theorem zeroBound (r : TreeZ) : ∀ (N : TreeN) (m n : TreeZ),
    TreeN.PathLT (absN n) N → m*m = pZ r*(n*n) → n = 𝟘
  | [], _, _, hN, _ => absurd hN (TreeN.not_lt_zero _)
  | c :: N, m, n, hN, h => by
    cases c
    obtain ⟨j,k,_,hn,h'⟩ := halve h
    match TreeZ.decEq k 𝟘 with
    | isTrue e => rw [hn,e,add_zero]
    | isFalse ne =>
      exfalso
      have hl : TreeN.PathLT (absN k) (absN n) := by
        rw [hn,absN_double]
        exact TreeN.lt_add_of_pos (absN_pos ne)
      exact ne (zeroBound r N j k (TreeN.lt_of_lt_of_le hl (TreeN.le_of_lt_succ hN)) h')

private theorem ofZ_nonsquare (r : TreeZ) (x : QStar) :
    x*x ≠ TreeQ.ofZ (α := ChildOmega) (pZ r) := by
  intro hx
  obtain ⟨f,hf⟩ := TreeQ.exists_ofF x
  have hD := TreeQ.ofZ_den_mul_ofF (α := ChildOmega) f
  rw [← hf] at hD
  have e : TreeQ.ofZ (α := ChildOmega) (f.num*f.num) =
      TreeQ.ofZ (α := ChildOmega) (pZ r*(ofN f.den*ofN f.den)) := by
    rw [TreeQ.ofZ_mul,TreeQ.ofZ_mul,TreeQ.ofZ_mul,← hD,id_q1,hx,mul_comm]
  exact ofN_ne_zero f.pos (zeroBound r (TreeN.succ (absN (ofN f.den))) f.num (ofN f.den)
    (TreeN.lt_succ_self _) (TreeQ.ofZ_injective e))

theorem three_not_square (x : QStar) : x*x ≠ threeQ := by
  have h := ofZ_nonsquare 𝟘 x
  unfold pZ threeZ at h
  rw [mul_zero,zero_add,TreeQ.ofZ_add,TreeQ.ofZ_add,TreeQ.ofZ_one] at h
  exact h

theorem seven_not_square (x : QStar) : x*x ≠ sevenQ := by
  have h := ofZ_nonsquare 𝟙 x
  unfold pZ threeZ fourS at h
  simp only [mul_one,TreeQ.ofZ_add,TreeQ.ofZ_one] at h
  exact h
end LocalStar.CNNA27
