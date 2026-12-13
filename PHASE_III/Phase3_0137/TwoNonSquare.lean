import LocalStar.FiveNonSquare
import LocalStar.TransverseQuaternion

open CSR CRing TField TOField TreeZ
namespace LocalStar.FiveSq
open PolyId

private theorem p3ep_cert_even :
    polyCheck ((PE.one + PE.one) * X0) (X0 + X0) = true := by decide +kernel

private theorem p3ep_cert_half :
    polyCheck ((X0 + X0) * (X0 + X0))
      ((PE.one + PE.one) * ((PE.one + PE.one) * (X0 * X0))) = true := by decide +kernel

private theorem p3ep_even_product {K : Type} [CRing K] (x : K) :
    (𝟙 + 𝟙) * x = x + x := polyCheck_sound (lookup [x]) p3ep_cert_even

private theorem p3ep_half_product {K : Type} [CRing K] (x : K) :
    (x + x) * (x + x) = (𝟙 + 𝟙) * ((𝟙 + 𝟙) * (x * x)) :=
  polyCheck_sound (lookup [x]) p3ep_cert_half

private theorem p3ep_sq2_even {m n : TreeZ} (h : m * m = (𝟙 + 𝟙) * (n * n)) :
    ∃ j : TreeZ, m = j + j := by
  obtain ⟨j, hj⟩ := z_parity m
  cases hj with
  | inl he => exact ⟨j, he⟩
  | inr ho =>
    rw [ho, id_d5 j n, p3ep_even_product] at h
    exact False.elim (z_even_ne_odd _ _ h.symm)

private theorem p3ep_twoZ_ne_zero : (𝟙 + 𝟙 : TreeZ) ≠ 𝟘 := by decide

theorem p3ep_sq2_halve {m n : TreeZ} (h : m * m = (𝟙 + 𝟙) * (n * n)) :
    ∃ j k : TreeZ, m = j + j ∧ n = k + k ∧ j * j = (𝟙 + 𝟙) * (k * k) := by
  obtain ⟨j, hj⟩ := p3ep_sq2_even h
  have h' := h
  rw [hj, p3ep_half_product] at h'
  have hn := (TreeZ.mul_left_cancel p3ep_twoZ_ne_zero h').symm
  obtain ⟨k, hk⟩ := p3ep_sq2_even hn
  refine ⟨j, k, hj, hk, ?_⟩
  rw [hk, p3ep_half_product] at hn
  exact (TreeZ.mul_left_cancel p3ep_twoZ_ne_zero hn).symm

theorem p3ep_sq2_zero_bound : ∀ (N : TreeN) (m n : TreeZ), TreeN.PathLT (absN n) N →
    m * m = (𝟙 + 𝟙) * (n * n) → n = 𝟘
  | [], _, _, hN, _ => absurd hN (TreeN.not_lt_zero _)
  | c :: N, m, n, hN, h => by
    cases c
    obtain ⟨j, k, _, hn, h'⟩ := p3ep_sq2_halve h
    match TreeZ.decEq k 𝟘 with
    | isTrue e => rw [hn, e, add_zero]
    | isFalse ne =>
      exfalso
      have hlt : TreeN.PathLT (absN k) (absN n) := by
        rw [hn, absN_double]
        exact TreeN.lt_add_of_pos (absN_pos ne)
      exact ne (p3ep_sq2_zero_bound N j k (TreeN.lt_of_lt_of_le hlt (TreeN.le_of_lt_succ hN)) h')

theorem p3ep_two_not_square (x : QStar) : x * x ≠ 𝟙 + 𝟙 := by
  intro hx
  obtain ⟨f, hf⟩ := TreeQ.exists_ofF x
  have hD := TreeQ.ofZ_den_mul_ofF (α := ChildOmega) f
  rw [← hf] at hD
  have e : TreeQ.ofZ (α := ChildOmega) (f.num * f.num) =
      TreeQ.ofZ (α := ChildOmega) ((𝟙 + 𝟙) * (ofN f.den * ofN f.den)) := by
    rw [TreeQ.ofZ_mul, TreeQ.ofZ_mul, TreeQ.ofZ_mul, TreeQ.ofZ_add, TreeQ.ofZ_one, ← hD,
      id_q1, hx, mul_comm]
  have hz := p3ep_sq2_zero_bound (TreeN.succ (absN (ofN f.den))) f.num (ofN f.den)
    (TreeN.lt_succ_self _) (TreeQ.ofZ_injective e)
  exact ofN_ne_zero f.pos hz

private theorem p3ep_cert_eight :
    polyCheck (((PE.one + PE.one) * (PE.one + PE.one) * (PE.one + PE.one)) * (X0 * X0))
      ((PE.one + PE.one) * ((X0 * (PE.one + PE.one)) * (X0 * (PE.one + PE.one)))) = true := by
  decide +kernel

theorem p3ep_eight_not_square (x : QStar) :
    x * x ≠ (𝟙 + 𝟙) * (𝟙 + 𝟙) * (𝟙 + 𝟙) := by
  intro hx
  apply p3ep_two_not_square (x * Quat.h2)
  rw [id_q1, hx]
  have h : ((𝟙 + 𝟙) * (𝟙 + 𝟙) * (𝟙 + 𝟙)) * (Quat.h2 * Quat.h2) =
      (𝟙 + 𝟙) * ((Quat.h2 * (𝟙 + 𝟙)) * (Quat.h2 * (𝟙 + 𝟙))) :=
    polyCheck_sound (lookup [Quat.h2]) p3ep_cert_eight
  rw [h, Quat.h2_two, one_mul, mul_one]

end LocalStar.FiveSq

#print axioms LocalStar.FiveSq.p3ep_sq2_halve
#print axioms LocalStar.FiveSq.p3ep_sq2_zero_bound
#print axioms LocalStar.FiveSq.p3ep_two_not_square
#print axioms LocalStar.FiveSq.p3ep_eight_not_square
