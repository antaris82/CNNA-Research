import Rootless_Global.G717HaarRegionalDynamics
import Rootless_Global.G703HaarSectorResidualProjection
import RESEARCH_R252_GENERAL_COMPLEX_SUPPORT.R252_RebaseSupport

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "Alg" => R181ResponseAlgebra g
local notation "B" => omegaHaarCompletion_pair g
local notation "S" => omegaHaarCompletion_scale g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "Z" => omegaHaarCompletion_zero g
local notation "rep" => r181AlgebraRep g
local notation "st" => r185VectorState g
local notation "plus" => omegaHaarCompletion_add g

def cnna113CoherentRead (a b : H) (k : TreeR QStar) (X : Alg) : TreeR QStar :=
  k * st (plus a b) X

def cnna113MixtureRead (a b : H) (k : TreeR QStar) (X : Alg) : TreeR QStar :=
  k * (st a X + st b X)

theorem cnna113_coherence_defect (a b : H) (k : TreeR QStar) (X : Alg) :
    cnna113CoherentRead g a b k X = cnna113MixtureRead g a b k X +
      k * (B a (rep X b) + B b (rep X a)) := by
  unfold cnna113CoherentRead cnna113MixtureRead r185VectorState
  rw [r181AlgebraRep_add,omegaHaarCompletion_pair_add_left,
    omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,← left_distrib]
  apply congrArg (fun r : TreeR QStar => k*r)
  let x := B a (rep X a)
  let y := B a (rep X b)
  let z := B b (rep X a)
  let w := B b (rep X b)
  change x + y + (z + w) = x + w + (y + z)
  calc
    _ = x + y + (w + z) := congrArg (fun r => x + y + r) (add_comm z w)
    _ = x + w + (y + z) := add_add_add_comm x y w z

theorem cnna113_hadamard_mixture (a b : H) (k : TreeR QStar) (X : Alg) :
    cnna113CoherentRead g a b k X + cnna113CoherentRead g a (omegaHaarCompletion_neg g b) k X =
      cnna113MixtureRead g a b k X + cnna113MixtureRead g a b k X := by
  let nb := omegaHaarCompletion_neg g b
  have hn : rep X nb = omegaHaarCompletion_neg g (rep X b) := by
    change rep X (omegaHaarCompletion_neg g b) = _
    rw [← r184Scale_minusOne g b, r181AlgebraRep_scale, r184Scale_minusOne]
  have hm : cnna113MixtureRead g a nb k X = cnna113MixtureRead g a b k X := by
    unfold cnna113MixtureRead r185VectorState
    rw [hn]
    change k * (B a (rep X a) + B (omegaHaarCompletion_neg g b) (omegaHaarCompletion_neg g (rep X b))) = _
    rw [omegaHaarCompletion_pair_neg_left,omegaHaarCompletion_pair_neg_right,neg_neg]
  change cnna113CoherentRead g a b k X + cnna113CoherentRead g a nb k X = _
  rw [cnna113_coherence_defect g a b,cnna113_coherence_defect g a nb,hm,hn]
  change (cnna113MixtureRead g a b k X + k * (B a (rep X b) + B b (rep X a))) +
    (cnna113MixtureRead g a b k X +
      k * (B a (omegaHaarCompletion_neg g (rep X b)) + B (omegaHaarCompletion_neg g b) (rep X a))) = _
  rw [omegaHaarCompletion_pair_neg_right,omegaHaarCompletion_pair_neg_left,
    ← neg_add, mul_neg, add_add_add_comm, add_neg_cancel, add_zero]

theorem cnna113_mixture_positive (a b : H) (k : TreeR QStar) (hk : 𝟘 ≤ k) (X : Alg) :
    𝟘 ≤ cnna113MixtureRead g a b k (r181AlgebraMul g (r181AlgebraStar g X) X) := by
  unfold cnna113MixtureRead
  have hp := TreeR.add_le_add (r185VectorState_positive g a X) (r185VectorState_positive g b X)
  rw [add_zero] at hp
  have ht := TreeR.mul_le_mul_of_nonneg_left hk hp
  rw [mul_zero] at ht
  exact ht

theorem cnna113_coherent_positive (a b : H) (k : TreeR QStar) (hk : 𝟘 ≤ k) (X : Alg) :
    𝟘 ≤ cnna113CoherentRead g a b k (r181AlgebraMul g (r181AlgebraStar g X) X) := by
  unfold cnna113CoherentRead
  have ht := TreeR.mul_le_mul_of_nonneg_left hk (r185VectorState_positive g (plus a b) X)
  rw [mul_zero] at ht
  exact ht

theorem cnna113_split_readout (s t : OmegaHaarAnchorIndex) (hst : r185AnchorDisjoint s t)
    (a b : H) (ha : P s a = a) (hb : P t b = b)
    (X : Alg) (hX : r185RegionAlgebra g (fun q => r185ConeRegion s q ∨ r185ConeRegion t q) X)
    (k : TreeR QStar) :
    cnna113CoherentRead g a b k X = cnna113MixtureRead g a b k X := by
  obtain ⟨Y,hY,rfl⟩ := hX
  have hall (q : OmegaHaarAnchorIndex)
      (hq : r185ConeRegion s q ∨ r185ConeRegion t q) (u : H) :
      P s (P q u) = P q (P s u) := by
    cases hq with
    | inl hs =>
      rw [omegaHaarCompletion_reminimize_nested_up g q s hs,
        omegaHaarCompletion_reminimize_nested_down g q s hs]
    | inr ht =>
      have hd := r185AnchorDisjoint_down s t s q (omegaHaarAnchorLE_refl s) ht hst
      rw [omegaHaarCompletion_reminimize_disjoint_zero g s q u hd,
        omegaHaarCompletion_reminimize_disjoint_zero g q s u (r185AnchorDisjoint_symm s q hd)]
  have hc := r185RegionExpr_commute g _ (P s) (omegaHaarCompletion_reminimize_add g s)
    (fun r u => omegaHaarCompletion_reminimize_scale g s u r) hall Y hY
  have hz : P s b = Z := by
    calc
      P s b = P s (P t b) := congrArg (P s) hb.symm
      _ = Z := omegaHaarCompletion_reminimize_disjoint_zero g s t b hst
  have hPa : P s (r181ResponseEval g Y a) = r181ResponseEval g Y a := by rw [hc,ha]
  have hzero : r181ResponseEval g Y Z = Z := by
    calc
      _ = r181ResponseEval g Y (S 𝟘 a) := by rw [omegaHaarCompletion_scale_zero]
      _ = S 𝟘 (r181ResponseEval g Y a) := r181ResponseEval_scale g Y _ _
      _ = _ := omegaHaarCompletion_scale_zero _ _
  have hPb : P s (r181ResponseEval g Y b) = Z := by
    rw [hc,hz,hzero]
  have h1 : B a (r181ResponseEval g Y b) = 𝟘 := by
    calc
      _ = B (P s a) (r181ResponseEval g Y b) := by rw [ha]
      _ = B a (P s (r181ResponseEval g Y b)) := omegaHaarCompletion_reminimize_selfAdjoint g s _ _
      _ = 𝟘 := by rw [hPb,omegaHaarCompletion_pair_zero_right]
  have h2 : B b (r181ResponseEval g Y a) = 𝟘 := by
    calc
      _ = B b (P s (r181ResponseEval g Y a)) := by rw [hPa]
      _ = B (P s b) (r181ResponseEval g Y a) := (omegaHaarCompletion_reminimize_selfAdjoint g s _ _).symm
      _ = 𝟘 := by rw [hz,omegaHaarCompletion_pair_zero_left]
  rw [cnna113_coherence_defect]
  change cnna113MixtureRead g a b k _ + k * (B a (r181ResponseEval g Y b) + B b (r181ResponseEval g Y a)) = _
  rw [h1,h2,add_zero,mul_zero,add_zero]

theorem cnna113_mixture_unit (a b : H) (k : TreeR QStar)
    (hk : k * (B a a + B b b) = 𝟙) :
    cnna113MixtureRead g a b k (r181AlgebraOne g) = 𝟙 := hk

theorem cnna113_coherent_unit (a b : H) (k : TreeR QStar)
    (hk : k * (B a a + B b b) = 𝟙) (hab : B a b = 𝟘) :
    cnna113CoherentRead g a b k (r181AlgebraOne g) = 𝟙 := by
  rw [cnna113_coherence_defect,cnna113_mixture_unit g a b k hk,r181AlgebraOne_rep,
    r181AlgebraOne_rep,omegaHaarCompletion_pair_comm g b a,hab,add_zero,mul_zero,add_zero]

theorem cnna113_swap_reads (a b : H) (k : TreeR QStar) (X : Alg)
    (hk : k * (B a a + B b b) = 𝟙) (hab : B a b = 𝟘)
    (ha : rep X a = b) (hb : rep X b = a) :
    cnna113CoherentRead g a b k X = 𝟙 ∧ cnna113MixtureRead g a b k X = 𝟘 := by
  have hm : cnna113MixtureRead g a b k X = 𝟘 := by
    unfold cnna113MixtureRead r185VectorState
    rw [ha,hb,omegaHaarCompletion_pair_comm g b a,hab,add_zero,mul_zero]
  refine ⟨?_,hm⟩
  rw [cnna113_coherence_defect,hm,ha,hb,zero_add,hk]

theorem cnna113_coherence_push (a b : H) (k : TreeR QStar) (T X : Alg) :
    cnna113CoherentRead g a b k (r181AlgebraMul g (r181AlgebraStar g T) (r181AlgebraMul g X T)) =
      cnna113CoherentRead g (rep T a) (rep T b) k X := by
  unfold cnna113CoherentRead
  rw [r185VectorState_pair,r181AlgebraMul_rep,r181AlgebraRep_add]
  rfl

theorem cnna113_mixture_push (a b : H) (k : TreeR QStar) (T X : Alg) :
    cnna113MixtureRead g a b k (r181AlgebraMul g (r181AlgebraStar g T) (r181AlgebraMul g X T)) =
      cnna113MixtureRead g (rep T a) (rep T b) k X := by
  unfold cnna113MixtureRead
  rw [r185VectorState_pair,r185VectorState_pair,r181AlgebraMul_rep,r181AlgebraMul_rep]
  rfl

def cnna113RegionalRestriction (R : R185Region) (F : Alg → TreeR QStar) :
    {X : Alg // r185RegionAlgebra g R X} → TreeR QStar := fun X => F X.val

theorem cnna113_coherence_no_local_rule (a b : H) (k : TreeR QStar) (T X : Alg)
    (R : R185Region)
    (h : k * (B (rep T a) (rep X (rep T b)) + B (rep T b) (rep X (rep T a))) ≠ 𝟘)
    (hs : cnna113RegionalRestriction g R (cnna113CoherentRead g a b k) =
      cnna113RegionalRestriction g R (cnna113MixtureRead g a b k)) :
    ¬ ∃ rule : ({Y : Alg // r185RegionAlgebra g R Y} → TreeR QStar) → TreeR QStar,
      rule (cnna113RegionalRestriction g R (cnna113CoherentRead g a b k)) =
        cnna113CoherentRead g (rep T a) (rep T b) k X ∧
      rule (cnna113RegionalRestriction g R (cnna113MixtureRead g a b k)) =
        cnna113MixtureRead g (rep T a) (rep T b) k X := by
  rintro ⟨rule,hp,hm⟩
  have he := hp.symm.trans ((congrArg rule hs).trans hm)
  rw [cnna113_coherence_defect] at he
  apply h
  have hh := congrArg (fun r => -cnna113MixtureRead g (rep T a) (rep T b) k X + r) he
  rw [← add_assoc,neg_add_cancel,zero_add] at hh
  exact hh

theorem cnna113_split_restriction (s t : OmegaHaarAnchorIndex) (hst : r185AnchorDisjoint s t)
    (a b : H) (ha : P s a = a) (hb : P t b = b) (k : TreeR QStar) :
    cnna113RegionalRestriction g (fun q => r185ConeRegion s q ∨ r185ConeRegion t q)
      (cnna113CoherentRead g a b k) =
    cnna113RegionalRestriction g (fun q => r185ConeRegion s q ∨ r185ConeRegion t q)
      (cnna113MixtureRead g a b k) := by
  funext X
  exact cnna113_split_readout g s t hst a b ha hb X.val X.property k

end

theorem cnna113_vector_rebase (g t : OmegaNode TreeN.zero) (u : OmegaHaarNamedEnergyCompletion g)
    (X : R181ResponseAlgebra g) :
    r185VectorState t (omegaHaarCompletion_rebase g t u) (r182AlgebraRebase g t X) =
    r185VectorState g u X := by
  induction X using Quot.inductionOn with
  | _ Y =>
    change omegaHaarCompletion_pair t (omegaHaarCompletion_rebase g t u)
      (r181ResponseEval t Y (omegaHaarCompletion_rebase g t u)) = _
    rw [← r182ResponseEval_rebase g t Y u,r252_rebase_pair]
    rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.cnna113CoherentRead
#print axioms LocalStar.Rootless.cnna113MixtureRead
#print axioms LocalStar.Rootless.cnna113_coherence_defect
#print axioms LocalStar.Rootless.cnna113_mixture_positive
#print axioms LocalStar.Rootless.cnna113_coherent_positive
#print axioms LocalStar.Rootless.cnna113_split_readout
#print axioms LocalStar.Rootless.cnna113_mixture_unit
#print axioms LocalStar.Rootless.cnna113_coherent_unit
#print axioms LocalStar.Rootless.cnna113_swap_reads
#print axioms LocalStar.Rootless.cnna113_coherence_push
#print axioms LocalStar.Rootless.cnna113_mixture_push
#print axioms LocalStar.Rootless.cnna113_coherence_no_local_rule
#print axioms LocalStar.Rootless.cnna113_vector_rebase

#print axioms LocalStar.Rootless.cnna113RegionalRestriction
#print axioms LocalStar.Rootless.cnna113_split_restriction

#print axioms LocalStar.Rootless.cnna113_hadamard_mixture
