import Phase3_0091.PairCertification
import Phase3_0070.NamedNormPrecision
import Phase3_0116.PrimitiveWordGroup
import ConsolidatedR67.HaarCompletenessSandwich

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless.JointReadRefinement
open Energy FTree

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "F" => TreeR QStar
local notation "B" => omegaHaarCompletion_pair
local notation "En" => omegaHaarCompletion_energy
local notation "D" => omegaHaarCompletion_difference
local notation "P" => r164EdgeProjection
local notation "E" => OmegaOrientedEdge TreeN.zero
local notation "W" => p3dkPrimitiveWordExpr
local notation "ev" => r181ResponseEval

def precision (k : TreeN) : F := TreeR.ofQ (eps (K := QStar) (TreeN.succ k))

def horizon (p : N) (x v : OmegaHaarNamedEnergyCauchy p) (k l : TreeN) : TreeN :=
  p3btNamedNormModulus p x k + p3btNamedNormModulus p v l

def defect (p : N) (L : List E) (x v : H p) : F :=
  B p x v + -(B p (P p L x) (P p L v))

theorem common_window (p : N) (x v : OmegaHaarNamedEnergyCauchy p) (k l j : TreeN)
    (hj : TreeN.PathLE (horizon p x v k l) j) :
    let a := omegaHaarNamedEnergy_class p x
    let b := omegaHaarNamedEnergy_class p v
    let L := omegaEdgeExhaustion j
    defect p L a b * defect p L a b ≤
      (precision k * precision k) * (precision l * precision l) := by
  intro a b L
  let A := En p (D p a (P p L a))
  let C := En p (D p b (P p L b))
  have hk : TreeN.PathLE (p3btNamedNormModulus p x k) j :=
    TreeN.le_trans (TreeN.le_add _ _) hj
  have hl : TreeN.PathLE (p3btNamedNormModulus p v l) j := by
    apply TreeN.le_trans _ hj
    unfold horizon
    rw [TreeN.add_comm]
    exact TreeN.le_add _ _
  have hx : A ≤ precision k * precision k := p3bt_named_norm_squared_residual p x k j hk
  have hv : C ≤ precision l * precision l := p3bt_named_norm_squared_residual p v l j hl
  have hC : (𝟘 : F) ≤ C := omegaHaarCompletion_energy_nonneg p _
  have hK : (𝟘 : F) ≤ precision k * precision k :=
    TreeR.le_trans (omegaHaarCompletion_energy_nonneg p _) hx
  have hs : defect p L a b * defect p L a b ≤ A * C := by
    unfold defect A C
    rw [← omegaHaarCompletion_pair_self, ← omegaHaarCompletion_pair_self]
    exact p3co_common_cut_pair_bound p L (omegaEdgeExhaustion_nodup j) a b
  apply TreeR.le_trans hs
  have h₀ : A * C ≤ (precision k * precision k) * C := by
    rw [mul_comm A C, mul_comm (precision k * precision k) C]
    exact TreeR.mul_le_mul_of_nonneg_left hC hx
  exact TreeR.le_trans h₀ (TreeR.mul_le_mul_of_nonneg_left hK hv)

theorem word_window (p : N) (w : List OmegaHaarAnchorIndex) (x v : H p)
    (X V : OmegaHaarNamedEnergyCauchy p)
    (hx : omegaHaarNamedEnergy_class p X = ev p (W w) x)
    (hv : omegaHaarNamedEnergy_class p V = ev p (W w) v)
    (k l j : TreeN) (hj : TreeN.PathLE (horizon p X V k l) j) :
    let L := omegaEdgeExhaustion j
    let e := B p x v + -(B p (P p L (ev p (W w) x)) (P p L (ev p (W w) v)))
    e * e ≤ (precision k * precision k) * (precision l * precision l) := by
  intro L e
  have h := common_window p X V k l j hj
  dsimp only at h
  rw [hx,hv] at h
  unfold defect at h
  rw [p3dk_primitive_word_pair p w x v] at h
  exact h

theorem word_window_signed (p : N) (w : List OmegaHaarAnchorIndex) (x v : H p)
    (X V : OmegaHaarNamedEnergyCauchy p)
    (hx : omegaHaarNamedEnergy_class p X = ev p (W w) x)
    (hv : omegaHaarNamedEnergy_class p V = ev p (W w) v)
    (k l j : TreeN) (hj : TreeN.PathLE (horizon p X V k l) j) :
    let L := omegaEdgeExhaustion j
    let e := B p x v + -(B p (P p L (ev p (W w) x)) (P p L (ev p (W w) v)))
    e ≤ precision k * precision l ∧ -e ≤ precision k * precision l := by
  intro L e
  have hp (i : TreeN) : (𝟘 : F) ≤ precision i := by
    unfold precision
    rw [← TreeR.ofQ_zero]
    exact TreeR.ofQ_le_ofQ (TOField.le_of_lt (TOField.eps_pos (K := QStar) (TreeN.succ i)))
  have hn : (𝟘 : F) ≤ precision k * precision l :=
    (TreeR.nonneg_iff _).2 (rnonneg_mul ((TreeR.nonneg_iff _).1 (hp k)) ((TreeR.nonneg_iff _).1 (hp l)))
  have hs : e * e ≤ (precision k * precision l) * (precision k * precision l) := by
    have hr (a b : F) : (a * b) * (a * b) = (a * a) * (b * b) := by
      rw [mul_assoc a b (a*b), ← mul_assoc b a b, mul_comm b a, mul_assoc a b b, ← mul_assoc a a (b*b)]
    rw [hr]
    exact word_window p w x v X V hx hv k l j hj
  refine ⟨r67C_le_of_sq_le e _ hn hs, r67C_le_of_sq_le (-e) _ hn ?_⟩
  rw [neg_mul_neg]
  exact hs

theorem omitted_edge_projection (p : N) (L : List E) (e : E)
    (he : ¬ InL e L) :
    P p L (r163EdgeUnit p e) = omegaHaarCompletion_zero p := by
  unfold r164EdgeProjection
  have h := r164EdgeSum_congr p L (r164EdgeCoord p (r163EdgeUnit p e)) (fun _ => 𝟘)
    (fun f hf => r163EdgeUnit_pair_distinct p e f (fun h => he (h ▸ hf)))
  rw [h]
  apply omegaHaarCompletion_pair_ext p
  intro C
  rw [r164EdgeSum_pair_right,omegaHaarCompletion_pair_zero_right]
  clear he h
  induction L with
  | nil => rfl
  | cons f L ih =>
      change 𝟘 * r164EdgeCoord p C f + SComplex.sumRL L (fun q => 𝟘 * r164EdgeCoord p C q) = 𝟘
      rw [zero_mul,zero_add,ih]

theorem omitted_edge_word_loss (p : N) (L : List E) (w : List OmegaHaarAnchorIndex) (e : E)
    (he : ¬ InL e L) :
    let x := ev p (W (p3dnReverseWord w)) (r163EdgeUnit p e)
    B p x x = 𝟙 ∧ defect p L (ev p (W w) x) (ev p (W w) x) = 𝟙 := by
  intro x
  have h : ev p (W w) x = r163EdgeUnit p e := p3dn_reverse_right_inverse p w _
  constructor
  · unfold x
    rw [p3dk_primitive_word_pair,r163EdgeUnit_pair_self]
  · unfold defect
    rw [h, omitted_edge_projection p L e he, r163EdgeUnit_pair_self,
      omegaHaarCompletion_pair_zero_right,neg_zero,add_zero]

end LocalStar.Rootless.JointReadRefinement
