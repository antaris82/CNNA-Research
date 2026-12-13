import Finite_Sign.S4aElementaryBirths

open CSR CRing TField TOField FinSum ListOps

namespace LocalStar

open FullLie

variable {b : TreeN}

def skewUnit (i j : Child b) : COp b := fun k l =>
  delta j 𝟙 k * delta i 𝟙 l + -(delta i 𝟙 k * delta j 𝟙 l)

theorem skewUnit_skew (i j : Child b) : IsSkewC (skewUnit i j) := by
  intro k l
  change delta j 𝟙 k * delta i 𝟙 l + -(delta i 𝟙 k * delta j 𝟙 l) =
    -(delta j 𝟙 l * delta i 𝟙 k + -(delta i 𝟙 l * delta j 𝟙 k))
  rw [mul_comm (delta j 𝟙 l) (delta i 𝟙 k),
    mul_comm (delta i 𝟙 l) (delta j 𝟙 k)]
  exact (neg_sub_eq _ _).symm

theorem skewUnit_self (i : Child b) : skewUnit i i = zeroCO := by
  funext k l
  change delta i 𝟙 k * delta i 𝟙 l + -(delta i 𝟙 k * delta i 𝟙 l) = 𝟘
  exact add_neg_cancel _

theorem skewUnit_eq_pairBirth {i j : Child b} (hij : i ≠ j) :
    skewUnit i j = pairBirthOp i j := by
  funext k l
  exact (pairBirthOp_entry hij k l).symm

theorem doubleSum_delta_entry (M : COp b) (k l : Child b) :
    sumC b (fun i => sumC b (fun j =>
      M j i * (delta j 𝟙 k * delta i 𝟙 l))) = M k l := by
  calc
    sumC b (fun i => sumC b (fun j =>
      M j i * (delta j 𝟙 k * delta i 𝟙 l))) =
        sumC b (fun i => M k i * delta i 𝟙 l) := by
          apply sumC_congr
          intro i
          calc
            sumC b (fun j => M j i * (delta j 𝟙 k * delta i 𝟙 l)) =
              sumC b (fun j => (M j i * delta j 𝟙 k) * delta i 𝟙 l) :=
                sumC_congr (fun j => (mul_assoc _ _ _).symm)
            _ = (sumC b (fun j => M j i * delta j 𝟙 k)) * delta i 𝟙 l :=
                sumC_mul_right b _ _
            _ = M k i * delta i 𝟙 l := by
                rw [sumC_mul_delta' k (fun j => M j i)]
    _ = M k l := sumC_mul_delta' l (fun i => M k i)

theorem doubleSum_delta_swap (M : COp b) (k l : Child b) :
    sumC b (fun i => sumC b (fun j =>
      M j i * (delta i 𝟙 k * delta j 𝟙 l))) = M l k := by
  calc
    sumC b (fun i => sumC b (fun j =>
      M j i * (delta i 𝟙 k * delta j 𝟙 l))) =
      sumC b (fun i => sumC b (fun j =>
        M j i * (delta j 𝟙 l * delta i 𝟙 k))) := by
          apply sumC_congr
          intro i
          apply sumC_congr
          intro j
          exact congrArg (M j i * ·) (mul_comm _ _)
    _ = M l k := doubleSum_delta_entry M l k

def opSumC (f : Child b → COp b) : COp b :=
  fun k l => sumC b (fun i => f i k l)

def skewReconstruct (M : COp b) : COp b :=
  smulC half (opSumC (fun i =>
    opSumC (fun j => smulC (M j i) (skewUnit i j))))

theorem skewReconstruct_eq (M : COp b) (hM : IsSkewC M) :
    skewReconstruct M = M := by
  funext k l
  change half * sumC b (fun i => sumC b (fun j =>
    M j i * skewUnit i j k l)) = M k l
  have hs : sumC b (fun i => sumC b (fun j =>
      M j i * skewUnit i j k l)) = M k l + -M l k := by
    calc
      sumC b (fun i => sumC b (fun j =>
          M j i * skewUnit i j k l)) =
        sumC b (fun i => sumC b (fun j =>
          M j i * (delta j 𝟙 k * delta i 𝟙 l) +
            -(M j i * (delta i 𝟙 k * delta j 𝟙 l)))) := by
            apply sumC_congr
            intro i
            apply sumC_congr
            intro j
            change M j i *
                (delta j 𝟙 k * delta i 𝟙 l +
                  -(delta i 𝟙 k * delta j 𝟙 l)) = _
            rw [left_distrib, mul_neg]
      _ = sumC b (fun i => sumC b (fun j =>
          M j i * (delta j 𝟙 k * delta i 𝟙 l))) +
        -sumC b (fun i => sumC b (fun j =>
          M j i * (delta i 𝟙 k * delta j 𝟙 l))) := by
            calc
              _ = sumC b (fun i =>
                    sumC b (fun j => M j i * (delta j 𝟙 k * delta i 𝟙 l)) +
                      -sumC b (fun j => M j i * (delta i 𝟙 k * delta j 𝟙 l))) := by
                        apply sumC_congr
                        intro i
                        exact sumC_sub b _ _
              _ = _ := sumC_sub b _ _
      _ = M k l + -M l k := by
            rw [doubleSum_delta_entry, doubleSum_delta_swap]
  rw [hs, hM l k, neg_neg, ← two_mul', half_two]

inductive PairBirthSpan {b : TreeN} : COp b → Prop where
  | pair {i j : Child b} : i ≠ j → PairBirthSpan (pairBirthOp i j)
  | zero : PairBirthSpan zeroCO
  | add {A B : COp b} : PairBirthSpan A → PairBirthSpan B → PairBirthSpan (addC A B)
  | smul (c : QStar) {A : COp b} : PairBirthSpan A → PairBirthSpan (smulC c A)

theorem skewUnit_mem (i j : Child b) : PairBirthSpan (skewUnit i j) := by
  cases Child.decEq i j with
  | isTrue e =>
    subst j
    rw [skewUnit_self]
    exact PairBirthSpan.zero
  | isFalse hij =>
    rw [skewUnit_eq_pairBirth hij]
    exact PairBirthSpan.pair hij

def opSumList (l : List (COp b)) : COp b :=
  fun k m => sumList (mapL (fun A => A k m) l)

theorem pairSpan_opSumList (l : List (COp b))
    (h : ∀ A, InL A l → PairBirthSpan A) :
    PairBirthSpan (opSumList l) := by
  induction l with
  | nil =>
    change PairBirthSpan zeroCO
    exact PairBirthSpan.zero
  | cons A rest ih =>
    change PairBirthSpan (addC A (opSumList rest))
    exact PairBirthSpan.add (h A (Or.inl rfl))
      (ih (fun M hM => h M (Or.inr hM)))

theorem pairSpan_opSumC (f : Child b → COp b)
    (h : ∀ i, PairBirthSpan (f i)) :
    PairBirthSpan (opSumC f) := by
  have heq : opSumC f = opSumList (mapL f (Child.enum b)) := by
    funext k l
    change sumC b (fun i => f i k l) =
      sumList (mapL (fun M : COp b => M k l) (mapL f (Child.enum b)))
    rw [mapL_mapL]
    exact sumC_eq_fold b (fun i => f i k l)
  rw [heq]
  apply pairSpan_opSumList
  intro M hM
  obtain ⟨i, _, hi⟩ := inL_mapL_inv hM
  rw [hi]
  exact h i

theorem skewReconstruct_mem (M : COp b) :
    PairBirthSpan (skewReconstruct M) := by
  unfold skewReconstruct
  apply PairBirthSpan.smul
  apply pairSpan_opSumC
  intro i
  apply pairSpan_opSumC
  intro j
  exact PairBirthSpan.smul (M j i) (skewUnit_mem i j)

theorem pairBirthSpan_skew {M : COp b} (h : PairBirthSpan M) : IsSkewC M := by
  induction h with
  | pair hij => exact pairBirthOp_skew hij
  | zero =>
    intro i j
    exact neg_zero.symm
  | add hA hB ihA ihB =>
    intro i j
    change _ + _ = -(_ + _)
    rw [ihA i j, ihB i j, neg_add]
  | smul c h ih =>
    intro i j
    change c * _ = -(c * _)
    rw [ih i j, mul_neg]

theorem pairBirthSpan_iff_skew (M : COp b) :
    PairBirthSpan M ↔ IsSkewC M := by
  constructor
  · intro h
    exact pairBirthSpan_skew h
  · intro h
    rw [← skewReconstruct_eq M h]
    exact skewReconstruct_mem M

end LocalStar

