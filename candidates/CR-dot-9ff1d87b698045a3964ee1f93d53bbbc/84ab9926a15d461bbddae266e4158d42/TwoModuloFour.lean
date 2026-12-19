import LocalStar.FiveNonSquare

open CSR CRing TField TreeZ LocalStar.FiveSq LocalStar.PolyId
namespace LocalStar.Rootless.SuccessorNonsquare

def two {K : Type} [Add K] (o : K) : K := o+o
def four {K : Type} [Add K] (o : K) : K := two (two o)
def twoModFour {K : Type} [Add K] [Mul K] (o r : K) : K := four o*r+two o

private theorem evenSquare {K : Type} [CRing K] (j : K) :
    (j+j)*(j+j) = four 𝟙*(j*j) := by
  let J := PE.var TreeN.zero
  have hc : polyCheck ((J+J)*(J+J)) (four PE.one*(J*J)) = true := by decide +kernel
  exact polyCheck_sound (lookup [j]) hc

private theorem oddSquare {K : Type} [CRing K] (j : K) :
    (j+j+𝟙)*(j+j+𝟙) = two (two (j*j+j))+𝟙 := by
  let J := PE.var TreeN.zero
  let O := PE.one
  have hc : polyCheck ((J+J+O)*(J+J+O)) (two (two (J*J+J))+O) = true := by decide +kernel
  exact polyCheck_sound (lookup [j]) hc

private theorem rhsEven {K : Type} [CRing K] (r n : K) :
    twoModFour 𝟙 r*(n*n) = two (((two r)+𝟙)*(n*n)) := by
  let R := PE.var TreeN.zero
  let V := PE.var TreeN.one
  have hc : polyCheck (twoModFour PE.one R*(V*V)) (two (((two R)+PE.one)*(V*V))) = true := by
    decide +kernel
  exact polyCheck_sound (lookup [r,n]) hc

private theorem rhsTwiceOdd {K : Type} [CRing K] (r k : K) :
    twoModFour 𝟙 r*((k+k+𝟙)*(k+k+𝟙)) =
      two 𝟙*(two (r*((k+k+𝟙)*(k+k+𝟙))+two (k*k+k))+𝟙) := by
  let R := PE.var TreeN.zero
  let V := PE.var TreeN.one
  let O := PE.one
  have hc : polyCheck (twoModFour PE.one R*((V+V+O)*(V+V+O)))
      (two O*(two (R*((V+V+O)*(V+V+O))+two (V*V+V))+O)) = true := by decide +kernel
  exact polyCheck_sound (lookup [r,k]) hc

private theorem fourFactor {K : Type} [CRing K] (x : K) : four 𝟙*x = two 𝟙*two x := by
  let V := PE.var TreeN.zero
  have hc : polyCheck (four PE.one*V) (two PE.one*two V) = true := by decide +kernel
  exact polyCheck_sound (lookup [x]) hc

private theorem halve {r m n : TreeZ} (h : m*m = twoModFour 𝟙 r*(n*n)) :
    ∃ j k : TreeZ, n=k+k ∧ j*j=twoModFour 𝟙 r*(k*k) := by
  obtain ⟨j,hj⟩ := z_parity m
  rcases hj with hm|hm
  · obtain ⟨k,hk⟩ := z_parity n
    rcases hk with hn|hn
    · refine ⟨j,k,hn,TreeZ.mul_left_cancel (show (four 𝟙 : TreeZ) ≠ 𝟘 by decide +kernel) ?_⟩
      rw [hm,hn,evenSquare,evenSquare,mul_left_comm (twoModFour 𝟙 r)] at h
      exact h
    · exfalso
      rw [hm,hn,evenSquare,fourFactor,rhsTwiceOdd] at h
      have hh := TreeZ.mul_left_cancel (show (two 𝟙 : TreeZ) ≠ 𝟘 by decide +kernel) h
      exact z_even_ne_odd _ _ hh
  · exfalso
    rw [hm,oddSquare,rhsEven] at h
    exact z_even_ne_odd _ _ h.symm

private theorem zeroBound (r : TreeZ) : ∀ (cap : TreeN) (m n : TreeZ),
    TreeN.PathLT (absN n) cap → m*m = twoModFour 𝟙 r*(n*n) → n = 𝟘
  | [], _, _, h, _ => (TreeN.not_lt_zero _ h).elim
  | c :: cap, m, n, hcap, he => by
    cases c
    obtain ⟨j,k,hn,h⟩ := halve he
    match TreeZ.decEq k 𝟘 with
    | isTrue hz => rw [hn,hz,add_zero]
    | isFalse hnz =>
      exfalso
      have hlt : TreeN.PathLT (absN k) (absN n) := by
        rw [hn,absN_double]
        exact TreeN.lt_add_of_pos (absN_pos hnz)
      exact hnz (zeroBound r cap j k (TreeN.lt_of_lt_of_le hlt (TreeN.le_of_lt_succ hcap)) h)

theorem no_rational_square (r : TreeZ) (x : QStar) :
    x*x ≠ TreeQ.ofZ (α := ChildOmega) (twoModFour 𝟙 r) := by
  intro hx
  obtain ⟨f,hf⟩ := TreeQ.exists_ofF x
  have hD := TreeQ.ofZ_den_mul_ofF (α := ChildOmega) f
  rw [← hf] at hD
  have e : TreeQ.ofZ (α := ChildOmega) (f.num*f.num) =
      TreeQ.ofZ (α := ChildOmega) (twoModFour 𝟙 r*(ofN f.den*ofN f.den)) := by
    rw [TreeQ.ofZ_mul,TreeQ.ofZ_mul,TreeQ.ofZ_mul,← hD,id_q1,hx,mul_comm]
  exact ofN_ne_zero f.pos (zeroBound r (TreeN.succ (absN (ofN f.den))) f.num (ofN f.den)
    (TreeN.lt_succ_self _) (TreeQ.ofZ_injective e))

end LocalStar.Rootless.SuccessorNonsquare
