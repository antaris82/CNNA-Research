import Phase3_0265.BlockLimit
import Phase3_0265.InfiniteRead

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent (mode)
open CNNA.SixArm (Site)
open CNNA.WeakTrain (train outside inside price spare zero_slot)
open CNNA.InfiniteBlocks (offset offset_succ mono)

namespace CNNA.Sparse

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "V" => OmegaHaarNamedEnergyCompletion
local notation "A" => omegaHaarCompletion_add
local notation "B" => omegaHaarCompletion_pair
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "E" => omegaHaarCompletion_energy
local notation "H" => OmegaHaarNamedEnergyCauchy
local notation "J" => omegaHaarNamedEnergy_class
local notation "Q" => r73HaarSqDist
local notation "ep" => (fun k : TreeN => ofQ (eps (K := QStar) k))
local infix:50 " ≤ₚ " => TreeN.PathLE
local infix:50 " <ₚ " => TreeN.PathLT

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable (p : N) (c : Site) (f : TreeN → F)
local notation "W" => ffLateralIn p c.g.second
local notation "T" => train p c o f
local notation "L" => (fun k => T (offset k))
local notation "Nq" => (natCast : TreeN → QStar)

theorem common_prefix (i j : TreeN) (h : i ≤ₚ j) :
    B p (T j) (T i) = E p (T i) := by
    obtain ⟨k,rfl⟩ := TreeN.exists_of_le h
    clear h
    induction k with
    | nil =>
        change B p (T (i+o)) (T i) = _
        rw [TreeN.add_zero,omegaHaarCompletion_pair_self]
    | cons d k ih =>
        cases d
        have h₀ : B p (W (i+k)) (T i) = 𝟘 :=
            outside p c o f i (i+k) (Or.inr (TreeN.le_add i k))
        change B p (T (i+s k)) (T i) = _
        rw [TreeN.add_succ]
        change B p (A p (T (i+k)) (S p (f (i+k)) (W (i+k)))) (T i) = _
        rw [omegaHaarCompletion_pair_add_left,ih,omegaHaarCompletion_pair_scale_left,h₀,mul_zero,add_zero]

theorem distance (i j : TreeN) (h : i ≤ₚ j) :
    Q p (T j) (T i) = E p (T j) + -E p (T i) := by
    rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p (T i) (T j),common_prefix p c f i j h,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,add_neg_cancel,neg_zero,add_zero]

variable (hf : ∀ i j, j <ₚ twoPow i → f (offset i + j) * f (offset i + j) ≤
    ofQ (eps i * eps i : QStar))

section Cost
include hf

theorem segment (k j : TreeN) (hj : j ≤ₚ twoPow k) :
    E p (T (offset k+j)) ≤ ofQ (Nq j * (eps k*eps k)) + E p (T (offset k)) := by
    induction j with
    | nil =>
        change E p (T (offset k+o)) ≤ ofQ ((𝟘 : QStar)*(eps k*eps k)) + _
        rw [TreeN.add_zero,zero_mul,ofQ_zero,zero_add]
        exact TreeR.le_refl _
    | cons d j ih =>
        cases d
        have hj' := TreeN.lt_of_succ_le hj
        change E p (T (offset k+s j)) ≤ ofQ ((𝟙+Nq j)*(eps k*eps k)) + _
        rw [TreeN.add_succ,price,right_distrib,one_mul,ofQ_add,add_assoc]
        exact TreeR.add_le_add (hf k j hj') (ih (TreeN.le_of_lt hj'))

theorem step_bound (n : TreeN) :
    E p (L (s n)) + (ep (s n) + ep (s n)) ≤ E p (L n) + (ep n + ep n) := by
    have h := segment p c f hf n (twoPow n) (TreeN.le_refl _)
    rw [← mul_assoc,natCast_twoPow_mul_eps,one_mul,add_comm (ofQ (eps (K := QStar) n))] at h
    change E p (T (offset (s n))) + (ep (s n) + ep (s n)) ≤ _
    rw [offset_succ,← ofQ_add,eps_succ_add,← add_assoc]
    exact TreeR.add_le_add_right _ h

theorem interval_bound (i j : TreeN) (h : i ≤ₚ j) :
    E p (L j) + (ep j + ep j) ≤ E p (L i) + (ep i + ep i) := by
    obtain ⟨k,rfl⟩ := TreeN.exists_of_le h
    clear h
    induction k with
    | nil =>
        change E p (L (i+o)) + (ep (i+o) + ep (i+o)) ≤ _
        rw [TreeN.add_zero]
        exact TreeR.le_refl _
    | cons d k ih =>
        cases d
        change E p (L (i+s k)) + (ep (i+s k) + ep (i+s k)) ≤ _
        rw [TreeN.add_succ]
        exact TreeR.le_trans (step_bound p c f hf (i+k)) ih

theorem tail_bound (k i j : TreeN) (hi : s k ≤ₚ i) (h : i ≤ₚ j) :
    Q p (L j) (L i) ≤ ep k := by
    have hn := TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) j)
    rw [ofQ_zero] at hn
    have hu := TreeR.add_le_add_left (E p (L j)) (c109_add_nonneg hn hn)
    rw [add_zero] at hu
    have hh := TreeR.add_le_add_right (-E p (L i))
        (TreeR.le_trans hu (interval_bound p c f hf i j h))
    rw [add_comm (E p (L i)),add_assoc,add_neg_cancel,add_zero,← ofQ_add] at hh
    rw [distance p c f _ _ (mono h)]
    exact TreeR.le_trans hh (ofQ_le_ofQ (eps_add_eps_le_of_le hi hi))

theorem cauchy :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (L n)) s := by
    apply (r73_haarCauchy_iff_sqDist p L s).2
    intro k i j hi hj
    rcases TreeN.le_total j i with h|h
    · exact tail_bound p c f hf k j i hj h
    · rw [p3g_sqdist_symm]
      exact tail_bound p c f hf k i j hi h

end Cost

def prefix_name (z : TreeN → CSeq QStar) (u : H p) : TreeN → H p
    | [] => u
    | _ :: j =>
        omegaHaarNamedSum p (prefix_name z u j)
            (omegaHaarNamedScale p (z j)
                (ffNamedBlock p c.g.second.node c.g.second.arity
                    (ffBufferWord c.g.second.arity c.g.second.inlet j)))

theorem prefix_named (z : TreeN → CSeq QStar) (hz : ∀ j, TreeR.mkR (z j) = f j)
    (u : H p) (hu : J p u = Z p) (j : TreeN) :
    J p (prefix_name p c z u j) = T j := by
    induction j with
    | nil => exact hu
    | cons d j ih =>
        change A p (J p (prefix_name p c z u j)) (S p (TreeR.mkR (z j)) (W j)) = _
        rw [ih,hz]
        rfl

theorem read_after (i j : TreeN) (hj : j <ₚ twoPow i) (n : TreeN) (hn : s i ≤ₚ n) :
    B p (W (offset i+j)) (L n) = f (offset i+j) := by
    have he := mono hn
    rw [offset_succ] at he
    have h := TreeN.lt_of_lt_of_le (TreeN.add_lt_add_left (offset i) hj) he
    exact inside p c o f (offset n) (offset i+j) h

include hf in
theorem synthesis (hz : ∃ z : TreeN → CSeq QStar, ∀ j, TreeR.mkR (z j) = f j) :
    ∃ y : V p, (∀ j, B p (mode p c.g.first c.l j) y = 𝟘) ∧
        B p (ffLateralOut p c.g.second o) y = 𝟘 ∧
        ∀ i j, j <ₚ twoPow i → B p (W (offset i+j)) y = f (offset i+j) := by
    obtain ⟨z,hz'⟩ := hz
    obtain ⟨u,hu⟩ : ∃ v : H p, J p v = Z p := Quotient.exists_rep (Z p)
    obtain ⟨y,hy⟩ := omegaHaarCompletion_complete_of_named p L s (cauchy p c f hf)
        (fun n => prefix_name p c z u (offset n)) (fun n => prefix_named p c f z hz' u hu (offset n))
    refine ⟨y,?_,?_,?_⟩
    · intro j
      exact p3g_pair_eventually_constant p L y _ hy _ o
          (fun n _ => spare p c o f (offset n) j)
    · exact p3g_pair_eventually_constant p L y _ hy _ o
          (fun n _ => zero_slot p c o f (offset n))
    · intro i j hj
      exact p3g_pair_eventually_constant p L y _ hy _ (s i) (read_after p c f i j hj)

end CNNA.Sparse
