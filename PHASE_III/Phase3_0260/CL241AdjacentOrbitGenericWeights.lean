import Phase3_0260.CL241AdjacentOrbitAffineEqualization

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.AdjacentOrbitGenericWeights
open Energy SComplex

local notation "o" => TreeN.zero
local notation "nx" => TreeN.succ
local notation "L" b => omegaSelectedChildIndices (nx b)
local notation "J" k => Child (r248Arity k)

theorem selectedLabelsMonotone (b k : TreeN) (hk : TreeN.PathLE b k)
    (j : TreeN) (hj : InL j (L b)) : InL j (L k) := by
  apply (omegaSelectedChildIndices_mem_iff _ _).mpr
  exact TreeN.lt_of_lt_of_le ((omegaSelectedChildIndices_mem_iff _ _).mp hj)
    (TreeN.PathLE.succ_le _ _ (TreeN.PathLE.succ_le _ _ hk))

def selectedWeight (b j : TreeN) : QStar := if memB j (L b) = true then 𝟙 else 𝟘

theorem selectedWeightIn (b j : TreeN) (h : InL j (L b)) : selectedWeight b j = 𝟙 := by
  unfold selectedWeight
  rw [ite_eq_left (memB_true h)]

theorem selectedWeightOut (b j : TreeN) (h : ¬ InL j (L b)) : selectedWeight b j = 𝟘 := by
  unfold selectedWeight
  rw [ite_eq_right (by rw [memB_false h]; decide)]

theorem extendSelectedSum (b k : TreeN) (hk : TreeN.PathLE b k) (f : TreeN → TreeR QStar) :
    sumRL (Child.enum (r248Arity b)) (fun j => f j.idx) =
      sumRL (Child.enum (r248Arity k)) (fun j => TreeR.ofQ (selectedWeight b j.idx) * f j.idx) := by
  change sumRL (Child.enum (r248Arity b)) (fun j => f (Child.idx j)) =
    sumRL (Child.enum (r248Arity k)) (fun j => (fun i => TreeR.ofQ (selectedWeight b i) * f i) (Child.idx j))
  rw [← sumRL_mapL (@Child.idx (r248Arity b)) f (Child.enum (r248Arity b)),
    ← sumRL_mapL (@Child.idx (r248Arity k)) (fun i => TreeR.ofQ (selectedWeight b i) * f i) (Child.enum (r248Arity k))]
  change sumRL (L b) f = sumRL (L k) (fun j => TreeR.ofQ (selectedWeight b j) * f j)
  calc
    _ = sumRL (L b) (fun j => TreeR.ofQ (selectedWeight b j) * f j) := by
      apply sumRL_congr
      intro j hj
      rw [selectedWeightIn b j hj,TreeR.ofQ_one,one_mul]
    _ = _ := sumRL_sub_carrier (omegaSelectedChildIndices_nodup _) (omegaSelectedChildIndices_nodup _)
      (selectedLabelsMonotone b k hk) (fun j _ hn => by rw [selectedWeightOut b j hn,TreeR.ofQ_zero,zero_mul])

theorem sumOfSelectedWeights (b k : TreeN) (hk : TreeN.PathLE b k) :
    FinSum.sumC (r248Arity k) (fun j => selectedWeight b j.idx) = r249P b := by
  apply TreeR.ofQ_injective
  have hh := extendSelectedSum b k hk (fun _ => TreeR.ofQ 𝟙)
  simp only [TreeR.ofQ_one,mul_one] at hh
  have h (d : TreeN) (f : (J d) → QStar) :
      sumRL (Child.enum (r248Arity d)) (fun j => TreeR.ofQ (f j)) =
        TreeR.ofQ (FinSum.sumC (r248Arity d) f) := by
    rw [sumRL_ofQ,sumL_eq_sumList,FinSum.sumC_eq_fold]
  rw [← TreeR.ofQ_one (K := QStar),h,h,LocalStar.sumC_const,mul_one] at hh
  exact hh.symm

def meanWeight (b k : TreeN) : QStar := r249P b * inv (r249P k)
def generalContrast (b k : TreeN) (j : J k) : QStar := selectedWeight b j.idx + -meanWeight b k

theorem generalContrastBalanced (b k : TreeN) (hk : TreeN.PathLE b k) :
    FinSum.sumC (r248Arity k) (generalContrast b k) = 𝟘 := by
  unfold generalContrast meanWeight
  rw [FinSum.sumC_add,LocalStar.sumC_const,sumOfSelectedWeights b k hk]
  change r249P b + r249P k * -(r249P b * inv (r249P k)) = 𝟘
  rw [mul_neg,mul_left_comm,LocalStar.mul_inv_self (TField.natCast_succ_ne_zero (K := QStar) (nx k)),
    mul_one,add_neg_cancel]

theorem generalContrastHasDistinct (b k : TreeN) (hk : TreeN.PathLT b k) :
    ∃ i j : J k, generalContrast b k i ≠ generalContrast b k j := by
  let i : J k := ⟨o,TreeN.zero_lt_succ _⟩
  let j : J k := ⟨nx (nx b),TreeN.PathLT.succ_lt _ _ (TreeN.PathLT.succ_lt _ _ hk)⟩
  have h0 : InL i.idx (L b) := (omegaSelectedChildIndices_mem_iff _ _).mpr (TreeN.zero_lt_succ _)
  have h1 : ¬ InL j.idx (L b) := fun h =>
    TreeN.lt_irrefl _ ((omegaSelectedChildIndices_mem_iff _ _).mp h)
  refine ⟨i,j,?_⟩
  unfold generalContrast
  rw [selectedWeightIn _ _ h0,selectedWeightOut _ _ h1]
  intro hh
  exact TField.zero_ne_one (add_right_cancel hh).symm

end LocalStar.Rootless.AdjacentOrbitGenericWeights
