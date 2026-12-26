import Phase3_0265.InfiniteBlocks

open CSR CRing TField TOField TreeR LocalStar LocalStar.Rootless
open CNNA.SixArm (Site)
open CNNA.WeakTrain

namespace CNNA.InfiniteBlocks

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

set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable (p : N) (c : Site)
local notation "W" => ffLateralIn p c.g.second
local notation "L" => blocks p c
local notation "Seg" => (fun k => packet p c (offset k) k)

theorem later_mode (i j : TreeN) (hj : offset i ≤ₚ j) :
    B p (W j) (L i) = 𝟘 := by
    induction i with
    | nil => exact omegaHaarCompletion_pair_zero_right p _
    | cons h i ih =>
        cases h
        have h₀ := ih (TreeN.le_trans (TreeN.le_add (offset i) (twoPow i)) hj)
        rw [blocks,omegaHaarCompletion_pair_add_right,h₀,zero_add]
        exact outside p c (offset i) (SmallTurns.step i) (twoPow i) j (Or.inr hj)

theorem later_packet (i j : TreeN) (hij : i ≤ₚ j) :
    B p (Seg j) (L i) = 𝟘 := by
    have h (n : TreeN) : B p (train p c (offset j) (SmallTurns.step j) n) (L i) = 𝟘 := by
        induction n with
        | nil => exact omegaHaarCompletion_pair_zero_left p _
        | cons d n ih =>
            rw [train,omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
                later_mode p c i (offset j+n) (TreeN.le_trans (mono hij) (TreeN.le_add _ _)),
                ih,mul_zero,add_zero]
    exact h (twoPow j)

theorem block_price (n : TreeN) :
    E p (L (s n)) = E p (L n) + E p (Seg n) := by
    have h := later_packet p c n n (TreeN.le_refl _)
    have h' := (omegaHaarCompletion_pair_comm p (L n) (Seg n)).trans h
    change E p (A p (L n) (Seg n)) = _
    rw [← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_add_left,
        omegaHaarCompletion_pair_add_right,omegaHaarCompletion_pair_add_right,
        h,h',zero_add,add_zero,omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self]

theorem common_prefix (i j : TreeN) (h : i ≤ₚ j) :
    B p (L j) (L i) = E p (L i) := by
    obtain ⟨k,rfl⟩ := TreeN.exists_of_le h
    clear h
    induction k with
    | nil =>
        change B p (L (i+o)) (L i) = _
        rw [TreeN.add_zero,omegaHaarCompletion_pair_self]
    | cons d k ih =>
        cases d
        change B p (L (i+s k)) (L i) = _
        rw [TreeN.add_succ]
        change B p (A p (L (i+k)) (Seg (i+k))) (L i) = _
        rw [omegaHaarCompletion_pair_add_left,ih,later_packet p c i (i+k) (TreeN.le_add _ _),add_zero]

theorem block_distance (i j : TreeN) (h : i ≤ₚ j) :
    Q p (L j) (L i) = E p (L j) + -E p (L i) := by
    rw [r73HaarSqDist,← omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_difference_left,
        omegaHaarCompletion_pair_difference_right,omegaHaarCompletion_pair_difference_right,
        omegaHaarCompletion_pair_comm p (L i) (L j),common_prefix p c i j h,
        omegaHaarCompletion_pair_self,omegaHaarCompletion_pair_self,add_neg_cancel,neg_zero,add_zero]

theorem step_bound (n : TreeN) :
    E p (L (s n)) + (ep (s n) + ep (s n)) ≤ E p (L n) + (ep n + ep n) := by
    have h := TreeR.add_le_add_right (ep n) (small p c (offset n) n)
    rw [block_price,← ofQ_add,eps_succ_add,add_assoc]
    exact TreeR.add_le_add_left _ h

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
        exact TreeR.le_trans (step_bound p c (i+k)) ih

theorem tail_bound (k i j : TreeN) (hi : s k ≤ₚ i) (h : i ≤ₚ j) :
    Q p (L j) (L i) ≤ ep k := by
    have hn := TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) j)
    rw [ofQ_zero] at hn
    have hu := TreeR.add_le_add_left (E p (L j)) (c109_add_nonneg hn hn)
    rw [add_zero] at hu
    have hh := TreeR.add_le_add_right (-E p (L i))
        (TreeR.le_trans hu (interval_bound p c i j h))
    rw [add_comm (E p (L i)),add_assoc,add_neg_cancel,add_zero,← ofQ_add] at hh
    rw [block_distance p c i j h]
    exact TreeR.le_trans hh (ofQ_le_ofQ (eps_add_eps_le_of_le hi hi))

theorem blocks_cauchy :
    OmegaPinnedRealEnergyCauchy (fun n => omegaHaarNamedEnergyCompletion_pinned p (L n)) s := by
    apply (r73_haarCauchy_iff_sqDist p L s).2
    intro k i j hi hj
    rcases TreeN.le_total j i with h|h
    · exact tail_bound p c k j i hj h
    · rw [p3g_sqdist_symm]
      exact tail_bound p c k i j hi h

def segment_name (u : H p) (k : TreeN) : TreeN → H p
    | [] => u
    | _ :: j =>
        omegaHaarNamedSum p (segment_name u k j)
            (omegaHaarNamedScale p (constSeq (eps (K := QStar) k * inv (SmallTurns.divisor k j)))
                (ffNamedBlock p c.g.second.node c.g.second.arity
                    (ffBufferWord c.g.second.arity c.g.second.inlet (offset k+j))))

theorem segment_named (u : H p) (hu : J p u = Z p) (k j : TreeN) :
    J p (segment_name p c u k j) = train p c (offset k) (SmallTurns.step k) j := by
    induction j with
    | nil => exact hu
    | cons d j ih =>
        change A p (J p (segment_name p c u k j)) (S p (SmallTurns.step k j) (W (offset k+j))) = _
        rw [ih]
        rfl

def block_name (u : H p) : TreeN → H p
    | [] => u
    | _ :: k => omegaHaarNamedSum p (block_name u k) (segment_name p c u k (twoPow k))

theorem block_named (u : H p) (hu : J p u = Z p) (k : TreeN) :
    J p (block_name p c u k) = L k := by
    induction k with
    | nil => exact hu
    | cons d k ih =>
        change A p (J p (block_name p c u k)) (J p (segment_name p c u k (twoPow k))) = _
        rw [ih,segment_named p c u hu]
        rfl

theorem synthesis : ∃ y, OmegaHaarCompletionConverges p L y := by
    obtain ⟨u,hu⟩ : ∃ v : H p, J p v = Z p := Quotient.exists_rep (Z p)
    exact omegaHaarCompletion_complete_of_named p L s (blocks_cauchy p c)
        (block_name p c u) (block_named p c u hu)

end CNNA.InfiniteBlocks
