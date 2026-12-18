import Phase3_0212.C105Deficit
-- CL-105 (claim e857e0ff1e844777a4b49880232c1709): accepted candidate file candidates/CL-105/e857e0ff1e844777a4b49880232c1709/C105Obstruction.lean, body verbatim; integrated as native module Phase3_0212.C105Obstruction; intra-candidate import lines renamed to integrated module names.

open CSR CRing TField TOField TreeR ListOps

namespace LocalStar.Rootless

open SComplex

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair

theorem c105_signed_pairing_sum_zero (o : N) (k : TreeN) (x : H o) :
    sumRL (Child.enum (r248Arity k)) (fun i => B o x (ffMCSibV o k i)) = 𝟘 := by
    have h := congrArg (B o x) (c103_full_collective_zero o k)
    unfold ffMCSiblingChart at h
    rw [p3b_finite_linear_sum_pair,omegaHaarCompletion_pair_zero_right] at h
    exact (sumRL_congr _ (fun i _ => by rw [ofQ_one,one_mul])).symm.trans h

theorem c105_weight_zero_iff_read_zero (o : N) (k : TreeN) (x : H o)
    (j : Child (r248Arity k)) :
    c103Weight o k x j = 𝟘 ↔ B o x (ffMCSibV o k j) = 𝟘 := by
    let a := B o x (ffMCSibV o k j)
    constructor
    · intro hw
      have hp := mul_pos (c105_M_pos k) (inv_pos (c105_P_pos k))
      have hc : RApart (ofQ (r249M k*inv (r249P k))) 𝟘 := by
          apply Or.inr
          rw [← ofQ_zero (K := QStar)]
          exact ofQ_lt_ofQ hp
      have hs : a*a = 𝟘 := TreeR.eq_zero_of_mul_eq_zero_of_apart hc hw
      apply TreeR.eq_of_not_apart
      intro ha
      exact (TreeR.ne_of_apart ha) (TreeR.eq_zero_of_mul_eq_zero_of_apart ha hs)
    · intro h
      rw [c103Weight,h,zero_mul,mul_zero]

theorem c105_no_actual_singleton (o : N) (k : TreeN) (x : H o)
    (j : Child (r248Arity k)) (hz : ∀ i, i ≠ j → c103Weight o k x i = 𝟘) :
    c103Weight o k x j = 𝟘 := by
    let L := Child.enum (r248Arity k)
    have hsingle : NodupL [j] := ⟨fun h => h.elim,True.intro⟩
    have hsub : ∀ i, InL i [j] → InL i L := fun i _ => Child.mem_enum _ i
    have he := sumRL_sub_carrier (f := fun i => B o x (ffMCSibV o k i)) hsingle
        (Child.nodup_enum _) hsub (fun i _ hn =>
          (c105_weight_zero_iff_read_zero o k x i).1 (hz i (fun e => hn (Or.inl e))))
    rw [sumRL_single,c105_signed_pairing_sum_zero] at he
    exact (c105_weight_zero_iff_read_zero o k x j).2 he

theorem c105_actual_pairwise_zero_iff (o : N) (k : TreeN) (x : H o) :
    (∀ i j, i ≠ j → c103Weight o k x i * c103Weight o k x j = 𝟘) ↔
      ∀ j, c103Weight o k x j = 𝟘 := by
    constructor
    · intro hp j
      apply TreeR.eq_of_not_apart
      intro hj
      have hz := c105_no_actual_singleton o k x j (fun i hi =>
          TreeR.eq_zero_of_mul_eq_zero_of_apart hj (hp j i (Ne.symm hi)))
      exact TreeR.ne_of_apart hj hz
    · intro hz i j _
      rw [hz i,zero_mul]

theorem c105_actual_positive_budget_obstruction (o : N) (k : TreeN) (x : H o) (b : QStar)
    (hb : 𝟘 < b) (ht : ofQ b ≤ sumRL (Child.enum (r248Arity k)) (c103Weight o k x))
    (hp : ∀ i j, i ≠ j → c103Weight o k x i * c103Weight o k x j = 𝟘) : False := by
    have hz := (c105_actual_pairwise_zero_iff o k x).1 hp
    rw [sumRL_eq_zero _ (fun j _ => hz j),← ofQ_zero (K := QStar)] at ht
    exact TreeR.not_lt_of_le ht (ofQ_lt_ofQ hb)

end LocalStar.Rootless
