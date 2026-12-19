import SuccessorTransportBound
import LocalStar.PolyIdentity

open CSR CRing TField TOField TreeR
namespace LocalStar.Rootless.SuccessorFreshScale
open SuccessorSupport PolyId

set_option maxHeartbeats 900000

local notation "F" => TreeR QStar

def ratioQ (b : TreeN) : QStar :=
  r249P b * natCast (TreeN.succ b) *
    inv (r249P (TreeN.succ b)) * inv (r249P (TreeN.succ b))

private theorem scalar_ratio {K : Type} [CRing K] (p m j k : K) :
    ((j*j)*(m*j))*(p*m*k*k) = (p*j)*((m*j*k)*(m*j*k)) := by
  let P := PE.var TreeN.zero
  let M := PE.var TreeN.one
  let J := PE.var TreeN.two
  let K := PE.var (TreeN.succ TreeN.two)
  have hc : polyCheck (((J*J)*(M*J))*(P*M*K*K)) ((P*J)*((M*J*K)*(M*J*K))) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [p,m,j,k]) hc

theorem unnormalized_square (b : TreeN) :
    ffExtraScale b (TreeN.succ b) * ffExtraScale b (TreeN.succ b) =
      ffGapAdjacent b * ratioQ b := by
  unfold ffGapAdjacent ratioQ
  rw [p3cy_adjacent_lambda_exact]
  have hp : r249P b ≠ 𝟘 := TField.natCast_succ_ne_zero (TreeN.succ b)
  rw [scalar_ratio,TField.mul_inv_cancel' hp,one_mul]
  rfl

private theorem factor_rearrangement {K : Type} [CRing K] (l n e : K) :
    l*((n*e)*(n*e)*(𝟙+ -l)) = ((n*n)*((𝟙+ -l)*l))*(e*e) := by
  let L := PE.var TreeN.zero
  let N := PE.var TreeN.one
  let E := PE.var TreeN.two
  let U := PE.one
  have hc : polyCheck (L*((N*E)*(N*E)*(U+ -L))) (((N*N)*((U+ -L)*L))*(E*E)) = true := by
    decide +kernel
  exact polyCheck_sound (ρ := lookup [l,n,e]) hc

theorem normalized_square (b : TreeN) (c : Child (r248Arity b)) :
    (freshRead b*freshRead b)*(𝟙+ -ofQ (ffGapAdjacent b)) = ofQ (ratioQ b) := by
  let l := ofQ (ffGapAdjacent b)
  have hu := p3cy_adjacent_angle_strict b c
  have hn : l ≠ 𝟘 := by
    have hh := ofQ_lt_ofQ hu.1
    rw [ofQ_zero] at hh
    intro hz
    change ofQ (ffGapAdjacent b) = 𝟘 at hz
    change (𝟘 : F) < ofQ (ffGapAdjacent b) at hh
    rw [hz] at hh
    exact TreeR.lt_irrefl _ hh
  apply TreeR.mul_left_cancel_of_ne hn
  change l*((freshRead b*freshRead b)*(𝟙+ -l)) = l*ofQ (ratioQ b)
  unfold freshRead
  rw [factor_rearrangement,ff_foil_adjacent_normalizes b c,one_mul,neg_mul_neg,
    ← ofQ_mul,unnormalized_square,ofQ_mul]

def twoQ {K : Type} [Add K] (o : K) : K := o+o
def fourQ {K : Type} [Add K] (o : K) : K := twoQ o+twoQ o
def eightQ {K : Type} [Add K] (o : K) : K := fourQ o+fourQ o
def nineQ {K : Type} [Add K] (o : K) : K := eightQ o+o
def sevenQ {K : Type} [Add K] (o : K) : K := fourQ o+twoQ o+o
def fifteenQ {K : Type} [Add K] (o : K) : K := eightQ o+sevenQ o

private theorem ratio_poly {K : Type} [CRing K] (t : K) :
    let q := twoQ (𝟙 : K)+t
    nineQ 𝟙*(q*(q+ -𝟙)) + -(twoQ 𝟙*((𝟙+q)*(𝟙+q))) =
      t*(sevenQ 𝟙*t+fifteenQ 𝟙) := by
  let T := PE.var TreeN.zero
  let o := PE.one
  let q := twoQ o+T
  have hc : polyCheck (nineQ o*(q*(q+ -o)) + -(twoQ o*((o+q)*(o+q))))
    (T*(sevenQ o*T+fifteenQ o)) = true := by decide +kernel
  exact polyCheck_sound (ρ := lookup [t]) hc

private theorem ratio_lower (b : TreeN) : (twoQ (𝟙 : QStar)) ≤ nineQ 𝟙*ratioQ b := by
  let q := r249P b
  let r := r249P (TreeN.succ b)
  let t : QStar := natCast b
  have hq : q = twoQ 𝟙+t := by
    change 𝟙+(𝟙+t) = (𝟙+𝟙)+t
    rw [add_assoc]
  have hr : r = 𝟙+q := rfl
  have hn : (𝟘 : QStar) ≤ t := natCast_nonneg _
  have n₁ : (𝟘 : QStar) ≤ 𝟙 := TOField.zero_le_one
  have n₂ : (𝟘 : QStar) ≤ twoQ 𝟙 := by
    unfold twoQ
    have hh := TOField.add_le_add n₁ n₁
    rwa [zero_add] at hh
  have n₄ : (𝟘 : QStar) ≤ fourQ 𝟙 := by
    unfold fourQ
    have hh := TOField.add_le_add n₂ n₂
    rwa [zero_add] at hh
  have n₈ : (𝟘 : QStar) ≤ eightQ 𝟙 := by
    unfold eightQ
    have hh := TOField.add_le_add n₄ n₄
    rwa [zero_add] at hh
  have n₇ : (𝟘 : QStar) ≤ sevenQ 𝟙 := by
    unfold sevenQ
    have hh := TOField.add_le_add (TOField.add_le_add n₄ n₂) n₁
    rwa [zero_add,zero_add] at hh
  have n₁₅ : (𝟘 : QStar) ≤ fifteenQ 𝟙 := by
    unfold fifteenQ
    have hh := TOField.add_le_add n₈ n₇
    rwa [zero_add] at hh
  have hmain : twoQ 𝟙*(r*r) ≤ nineQ 𝟙*(q*natCast (TreeN.succ b)) := by
    apply TOField.le_of_sub_nonneg
    change (𝟘 : QStar) ≤ nineQ 𝟙*(q*r249M b) + -(twoQ 𝟙*(r*r))
    rw [← r249_p_minus_one,hr,hq]
    rw [show r249P b = twoQ 𝟙+t from hq]
    change (𝟘 : QStar) ≤ nineQ 𝟙*((twoQ 𝟙+t)*(twoQ 𝟙+t+ -𝟙)) +
      -(twoQ 𝟙*((𝟙+(twoQ 𝟙+t))*(𝟙+(twoQ 𝟙+t))))
    rw [ratio_poly t]
    have hsum := TOField.add_le_add (TOField.mul_nonneg n₇ hn) n₁₅
    rw [zero_add] at hsum
    exact TOField.mul_nonneg hn hsum
  have hrn : (𝟘 : QStar) < r := TOField.natCast_pos (TreeN.zero_lt_succ _)
  have hi := TOField.le_of_lt (TOField.inv_pos hrn)
  have hh := TOField.mul_le_mul_of_nonneg_right (TOField.mul_nonneg hi hi) hmain
  have hc : (r*r)*(inv r*inv r) = 𝟙 := by
    rw [mul_mul_mul_comm,TField.mul_inv_cancel' (LocalStar.ne_zero_of_pos hrn),one_mul]
  rw [mul_assoc (twoQ 𝟙),hc,mul_one,mul_assoc (nineQ 𝟙)] at hh
  unfold ratioQ
  rw [mul_assoc (q*natCast (TreeN.succ b))]
  exact hh

theorem fresh_square_floor (b : TreeN) (c : Child (r248Arity b)) :
    twoQ (𝟙 : F) ≤ nineQ 𝟙*(freshRead b*freshRead b) := by
  have h := ofQ_le_ofQ (ratio_lower b)
  rw [ofQ_mul] at h
  have ht : ofQ (ratioQ b) ≤ freshRead b*freshRead b := by
    rw [← normalized_square b c]
    have hp := TreeR.le_of_lt (ofQ_lt_ofQ (p3cy_adjacent_angle_strict b c).1)
    rw [ofQ_zero] at hp
    have hq := TreeR.add_le_add_left (𝟙 : F) (TreeR.neg_le_neg hp)
    rw [neg_zero,add_zero] at hq
    have hh := TreeR.mul_le_mul_of_nonneg_left (omegaReal_square_nonneg (freshRead b)) hq
    rwa [mul_one] at hh
  have he : ofQ (twoQ (𝟙 : QStar)) = twoQ (𝟙 : F) := by unfold twoQ; rw [ofQ_add,ofQ_one]
  have hf : ofQ (nineQ (𝟙 : QStar)) = nineQ (𝟙 : F) := by
    unfold nineQ eightQ fourQ twoQ
    repeat rw [ofQ_add]
    rw [ofQ_one]
  rw [he,hf] at h
  have hp : (𝟘 : F) ≤ nineQ 𝟙 := by
    rw [← hf,← ofQ_zero]
    apply ofQ_le_ofQ
    exact (by decide +kernel : (𝟘 : QStar) ≤ nineQ 𝟙)
  exact TreeR.le_trans h (TreeR.mul_le_mul_of_nonneg_left hp ht)

theorem approximate_count_floor (p : OmegaNode TreeN.zero) (b : TreeN) (c : Child (r248Arity b))
    (xs : List OmegaHaarAnchorIndex) (eps : F) (heps : 𝟘 ≤ eps)
    (he : omegaHaarCompletion_energy p (omegaHaarCompletion_difference p
      (ffFoilAdjacentTransport p b (TreeN.succ b) c (liftChild b c) (ffFoilAdjacentChart p b c 𝟘 𝟙))
      (p3psWord p xs (ffFoilAdjacentChart p b c 𝟘 𝟙))) ≤ eps*eps) :
    let k := SuccessorWordBudget.budget (selectedEdge p b c) xs
    twoQ (𝟙 : F) ≤ nineQ 𝟙*((k+eps)*(k+eps)) := by
  have h₉ : (𝟘 : F) ≤ nineQ 𝟙 := by
    have hh : ofQ (nineQ (𝟙 : QStar)) = nineQ (𝟙 : F) := by
      unfold nineQ eightQ fourQ twoQ
      repeat rw [ofQ_add]
      rw [ofQ_one]
    rw [← hh,← ofQ_zero]
    exact ofQ_le_ofQ (by decide +kernel : (𝟘 : QStar) ≤ nineQ 𝟙)
  exact TreeR.le_trans (fresh_square_floor (TreeN.succ b) (liftChild b c))
    (TreeR.mul_le_mul_of_nonneg_left h₉ (SuccessorWordBudget.band_square
      (SuccessorTransportBound.approximate_transport_budget p b c xs eps heps he)))

end LocalStar.Rootless.SuccessorFreshScale
