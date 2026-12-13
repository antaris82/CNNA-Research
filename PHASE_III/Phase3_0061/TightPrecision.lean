import Phase3_0059.SplitPrecision
import Phase3_0058.DedupBudget
import Rootless_Global.G598HaarHalfAnglePlane
import LocalStar.ZornCoord

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground PolyId Zorn

local notation "t₂" => omegaRealTwo
local notation "t₃" => ((𝟙 : TreeR QStar)+omegaRealTwo)
local notation "t₆" => (omegaRealTwo*((𝟙 : TreeR QStar)+omegaRealTwo))
local notation "ep" => (fun k : TreeN => TreeR.ofQ (eps (K := QStar) k))

private theorem p3bk_weight_cert : polyCheck
    (let u := PE.one+PE.one; u*((vv i0+vv i1)*(vv i0+vv i1))+(vv i0+ -(u*vv i1))*(vv i0+ -(u*vv i1)))
    (let u := PE.one+PE.one; let v := PE.one+u; v*(vv i0*vv i0)+(u*v)*(vv i1*vv i1)) = true := by decide +kernel

theorem p3bk_doubled_square_bound (a b : TreeR QStar) :
    t₂*((a+b)*(a+b)) ≤ t₃*(a*a)+t₆*(b*b) := by
  have he : t₂*((a+b)*(a+b))+(a+ -(t₂*b))*(a+ -(t₂*b)) = t₃*(a*a)+t₆*(b*b) :=
    polyCheck_sound (ρ := lookup [a,b]) p3bk_weight_cert
  have hn := TreeR.add_le_add_left (t₂*((a+b)*(a+b))) (omegaReal_square_nonneg (a+ -(t₂*b)))
  rw [add_zero,he] at hn
  exact hn

private theorem p3bk_tail_succ (f : TreeN → TreeR QStar) (n m : TreeN) :
    p3gSquareSum f (TreeN.succ m)+ -p3gSquareSum f n =
      f m*f m+(p3gSquareSum f m+ -p3gSquareSum f n) := by
  change (f m*f m+p3gSquareSum f m)+ -p3gSquareSum f n = _
  rw [add_assoc]

theorem p3bk_weighted_tail (f g : TreeN → TreeR QStar) (n m : TreeN) (hm : TreeN.PathLE n m) :
    t₂*(p3gSquareSum (fun i => f i+g i) m+ -p3gSquareSum (fun i => f i+g i) n) ≤
      t₃*(p3gSquareSum f m+ -p3gSquareSum f n)+t₆*(p3gSquareSum g m+ -p3gSquareSum g n) := by
  obtain ⟨j,rfl⟩ := TreeN.exists_of_le hm; clear hm
  induction j with
  | nil =>
    rw [show ([] : TreeN) = TreeN.zero from rfl,TreeN.add_zero,add_neg_cancel,add_neg_cancel,add_neg_cancel,mul_zero,mul_zero,mul_zero,add_zero]
    exact TreeR.le_refl _
  | cons u j ih =>
    cases u
    rw [show (UnitChild.only::j : TreeN) = TreeN.succ j from rfl,TreeN.add_succ,
      p3bk_tail_succ (fun i => f i+g i) n (n+j),p3bk_tail_succ f n (n+j),p3bk_tail_succ g n (n+j),
      left_distrib t₂ ((f (n+j)+g (n+j))*(f (n+j)+g (n+j))),left_distrib t₃ (f (n+j)*f (n+j)),
      left_distrib t₆ (g (n+j)*g (n+j)),add_add_add_comm (t₃*(f (n+j)*f (n+j)))]
    exact TreeR.add_le_add (p3bk_doubled_square_bound (f (n+j)) (g (n+j))) ih

private theorem p3bk_eps_double (k : TreeN) : t₂*ep (TreeN.succ k) = ep k := by
  rw [omegaRealTwo_mul_eq_add,← TreeR.ofQ_add,eps_succ_add]

private theorem p3bk_precision_cert : polyCheck
    (let u := PE.one+PE.one; let v := PE.one+u; v*(u*(u*(u*vv i0)))+(u*v)*vv i0+u*vv i0)
    (let u := PE.one+PE.one; u*(u*(u*(u*(u*vv i0))))) = true := by decide +kernel

theorem p3bk_weighted_precision (k : TreeN) :
    t₃*ep (TreeN.succ k)+t₆*ep (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))) ≤ t₂*ep k := by
  rw [← p3bk_eps_double k,← p3bk_eps_double (TreeN.succ k),← p3bk_eps_double (TreeN.succ (TreeN.succ k)),
    ← p3bk_eps_double (TreeN.succ (TreeN.succ (TreeN.succ k)))]
  let a := ep (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k))))
  have he : t₃*(t₂*(t₂*(t₂*a)))+t₆*a+t₂*a = t₂*(t₂*(t₂*(t₂*(t₂*a)))) :=
    polyCheck_sound (ρ := lookup [a]) p3bk_precision_cert
  change t₃*(t₂*(t₂*(t₂*a)))+t₆*a ≤ t₂*(t₂*(t₂*(t₂*(t₂*a))))
  rw [← he]
  have hn : (𝟘 : TreeR QStar) ≤ a := TreeR.ofQ_le_ofQ (eps_nonneg _)
  have hn₂ := TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg hn
  rw [mul_zero] at hn₂
  have hp := TreeR.add_le_add_left (t₃*(t₂*(t₂*(t₂*a)))+t₆*a) hn₂
  change (t₃*(t₂*(t₂*(t₂*a)))+t₆*a)+𝟘 ≤ _ at hp
  rw [add_zero] at hp
  exact hp

section
variable (o : OmegaNode TreeN.zero) (b : TreeN) (x : Child (r248Arity b)) (ρ : R248Word b)
local notation "H" => R174Vector o
local notation "E" => omegaHaarCompletion_pair o
local notation "U" => p3fUnitIncrement o b (x::ρ)
local notation "D" => omegaHaarCompletion_difference o
local notation "c" => (fun X : H => fun i => E (U i) X)
local notation "B" => p3bdListBudget o b x ρ

def p3bkTightModulus (X : OmegaHaarNamedEnergyCauchy o) (k : TreeN) : TreeN :=
  let j := TreeN.succ k
  let F := (omegaHaarNamedEnergyLimit_truncation o X).cuts j
  let K := p3bdNameBound o X * (B F).1
  TreeN.maxN (B F).2 (TOField.archBound ((K*(p3bArityCoefficient b (Word.depth (x::ρ))*r249NormSq b (Word.depth (x::ρ)))) * inv (eps (K := QStar) j)))

theorem p3bk_positive_square_tail (X : OmegaHaarNamedEnergyCauchy o) (a n m : TreeN)
    (hn : TreeN.PathLE (p3bkTightModulus o b x ρ X (TreeN.succ a)) n) (hm : TreeN.PathLE n m) :
    p3gSquareSum (c (omegaHaarNamedEnergy_class o X)) m+ -p3gSquareSum (c (omegaHaarNamedEnergy_class o X)) n ≤ ep (TreeN.succ a) := by
  let k := TreeN.succ a
  let j := TreeN.succ k
  let F := (omegaHaarNamedEnergyLimit_truncation o X).cuts j
  let A := omegaHaarNamedEnergy_class o X
  let Y := r164EdgeProjection o F A
  let Z := D A Y
  let M := p3bdNameBound o X
  let K := M * (B F).1
  have hF : NodupL F := (omegaHaarNamedEnergyLimit_truncation o X).nodup j
  have hY : r178FiniteSupported o F Y := p3bc_edge_projection_support o F hF A
  have hYbound : E Y Y ≤ TreeR.ofQ M := by
    apply TreeR.le_trans _ (p3bd_name_bound o X)
    rw [omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]
    exact p3b_projection_contraction o (r164EdgeProjection o F) (r164EdgeProjection_selfAdjoint o F) (r164EdgeProjection_idem o F hF) A
  have hK : 𝟘 ≤ K := TOField.mul_nonneg (p3bd_name_bound_nonneg o X) (p3bd_list_budget o b x ρ F).1
  have htail := p3bb_weighted_square_modulus o b x ρ (c Y) K hK (B F).2
    (p3bh_finite_budget_bound o b x ρ F Y hY M hYbound)
  have hy : p3gSquareSum (c Y) m+ -p3gSquareSum (c Y) n ≤ ep j := htail j n m hn hm
  let l := TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ k)))
  have hl : TreeN.PathLE l (TreeN.succ (j+j)) := by
    change TreeN.PathLE (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ a)))))
      (TreeN.succ (TreeN.succ (TreeN.succ a)+TreeN.succ (TreeN.succ a)))
    rw [TreeN.add_succ,TreeN.add_succ,TreeN.succ_add,TreeN.succ_add]
    exact TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.PathLE.succ_le UnitChild.only UnitChild.only (TreeN.le_add a a)))))
  have hZ : E Z Z ≤ ep l := by
    rw [omegaHaarCompletion_pair_self]
    change r73HaarSqDist o A Y ≤ _
    exact TreeR.le_trans (p3bc_named_density o X j) (TreeR.ofQ_le_ofQ (eps_le_eps hl))
  have hz : p3gSquareSum (c Z) m+ -p3gSquareSum (c Z) n ≤ ep l :=
    TreeR.le_trans (p3bd_bessel_tail o b x ρ Z n m) hZ
  have he : c A = (fun i => c Y i+c Z i) := by
    funext i
    change E (U i) A = E (U i) Y + E (U i) (D A Y)
    rw [omegaHaarCompletion_pair_difference_right,add_left_comm,add_neg_cancel,add_zero]
  change p3gSquareSum (c A) m+ -p3gSquareSum (c A) n ≤ ep k
  rw [he]
  have h₃ : (𝟘 : TreeR QStar) ≤ t₃ := by
    have hp := TreeR.add_le_add (TreeR.le_of_lt (TreeR.zero_lt_one : (𝟘 : TreeR QStar) < 𝟙)) omegaRealTwo_nonneg
    rw [zero_add] at hp
    exact hp
  have h₆ : (𝟘 : TreeR QStar) ≤ t₆ := by
    have hp := TreeR.mul_le_mul_of_nonneg_left omegaRealTwo_nonneg h₃
    rw [mul_zero] at hp
    exact hp
  have ht := TreeR.le_trans (p3bk_weighted_tail (c Y) (c Z) n m hm)
    (TreeR.le_trans (TreeR.add_le_add (TreeR.mul_le_mul_of_nonneg_left h₃ hy) (TreeR.mul_le_mul_of_nonneg_left h₆ hz)) (p3bk_weighted_precision k))
  let v := ep TreeN.one
  have hv : (𝟘 : TreeR QStar) ≤ v := TreeR.ofQ_le_ofQ (eps_nonneg _)
  have hh := TreeR.mul_le_mul_of_nonneg_left hv ht
  rw [← mul_assoc v t₂,← mul_assoc v t₂,mul_comm v t₂] at hh
  have hhalf : t₂*v = 𝟙 := r165Two_half
  rw [hhalf,one_mul,one_mul] at hh
  exact hh

def p3bkSafeModulus (X : OmegaHaarNamedEnergyCauchy o) : TreeN → TreeN
  | [] => p3bkTightModulus o b x ρ X TreeN.one
  | u::k => p3bkTightModulus o b x ρ X (u::k)

theorem p3bk_safe_square_tail (X : OmegaHaarNamedEnergyCauchy o) :
    p3gSquareTail (c (omegaHaarNamedEnergy_class o X)) (p3bkSafeModulus o b x ρ X) := by
  intro k n m hn hm
  cases k with
  | nil =>
    exact TreeR.le_trans (p3bk_positive_square_tail o b x ρ X TreeN.zero n m hn hm) (TreeR.ofQ_le_ofQ (eps_succ_le TreeN.zero))
  | cons u k =>
    cases u
    exact p3bk_positive_square_tail o b x ρ X k n m hn hm

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3bk_doubled_square_bound
#print axioms LocalStar.Rootless.p3bk_weighted_tail
#print axioms LocalStar.Rootless.p3bk_weighted_precision
#print axioms LocalStar.Rootless.p3bkTightModulus
#print axioms LocalStar.Rootless.p3bk_positive_square_tail
#print axioms LocalStar.Rootless.p3bkSafeModulus
#print axioms LocalStar.Rootless.p3bk_safe_square_tail
