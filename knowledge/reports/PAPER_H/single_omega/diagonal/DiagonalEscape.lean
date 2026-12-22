import Phase3_0119.EdgeTransport
import Phase3_0069.NamedEdgeModulus
import Rootless_Global.G0tPrimitiveEdgeCut
import TreeNumbers.FoundationsLedger

open CSR CRing TField TOField ListOps TreeR LocalStar LocalStar.Rootless

namespace CNNA.DiagonalEscape

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "J" => TreeZ.ofN
local notation "LE" => TreeN.PathLE
local notation "LT" => TreeN.PathLT
local notation "N" => OmegaNode o
local notation "E" => OmegaOrientedEdge o
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => omegaEdgeExhaustion
local notation "P" => r164EdgeProjection
local notation "T" => p3selTransport
local notation "B" => omegaHaarCompletion_pair
local notation "D" => omegaHaarCompletion_difference
local notation "Q" => omegaHaarCompletion_energy
local notation "Z" => omegaHaarCompletion_zero
local notation "R" => TreeR QStar

def spineEdge (t : TreeN) : E := (.spine (-J t),o)

theorem coords_lower (n : TreeN) (z : TreeZ) (h : InL z (omegaSpineCoords n)) :
        TreeZ.LE (-J n) z := by
    rcases inL_appL_cases _ _ h with hp|hm
    · obtain ⟨k,_,rfl⟩ := inL_mapL_inv hp
      change TreeZ.NonNeg (J k + -(-J n))
      rw [neg_neg,← TreeZ.ofN_add]
      exact TreeZ.nonNeg_ofN _
    · obtain ⟨k,hk,rfl⟩ := inL_mapL_inv hm
      exact TreeZ.neg_le_neg (TreeZ.ofN_le_ofN
          (TreeN.le_of_lt_succ (omegaChildPrefix_lt (s n) k hk)))

theorem stage_lower (n : TreeN) (e : E) (h : InL e (omegaEdgeRawStage n)) :
        TreeZ.LE (-J n) (omegaBase e.1) := by
    obtain ⟨v,hv,he⟩ := (inL_bindL_iff _ _ _).mp h
    obtain ⟨c,_,rfl⟩ := inL_mapL_inv he
    obtain ⟨z,hz,hw⟩ := (inL_bindL_iff _ _ _).mp hv
    obtain ⟨w,_,rfl⟩ := inL_mapL_inv hw
    exact TreeZ.le_trans (coords_lower n z hz) (omegaBase_descend_mono (.spine z) w)

theorem cumulative_lower (n : TreeN) (e : E) (h : InL e (omegaEdgeCumulative n)) :
        TreeZ.LE (-J n) (omegaBase e.1) := by
    induction n with
    | nil => exact stage_lower o e h
    | cons u n ih =>
        cases u
        rw [omegaEdgeCumulative] at h
        rcases inL_appL_cases _ _ h with hs|hp
        · exact stage_lower (s n) e hs
        · exact TreeZ.le_trans (TreeZ.neg_le_neg (TreeZ.ofN_le_ofN (TreeN.le_succ n))) (ih hp)

theorem edge_mem_iff (m t : TreeN) :
        InL (spineEdge t) (W m) ↔ LE t m := by
    constructor
    · intro h
      have hl : TreeZ.LE (-J m) (-J t) :=
          cumulative_lower m _ ((FTree.mem_dedupL _ _).mp h)
      have hd := TreeZ.neg_le_neg hl
      rw [neg_neg,neg_neg] at hd
      exact TreeZ.le_of_ofN_le hd
    · intro h
      apply (FTree.mem_dedupL _ _).mpr
      apply omegaEdgeCumulative_stage
      apply (inL_bindL_iff _ _ _).mpr
      refine ⟨.spine (-J t),?_,inL_mapL (fun c => ((.spine (-J t) : N),c))
          (omegaUpTo_mem (TreeN.zero_le m))⟩
      apply (inL_bindL_iff _ _ _).mpr
      refine ⟨-J t,inL_appL_right _ (inL_mapL (fun i => -J i) (omegaUpTo_mem h)),?_⟩
      exact inL_mapL (fun w => omegaDescend o (.spine (-J t)) w)
          (omegaWordsUpTo_mem (omegaUpTo m) [] m (fun _ hu => hu.elim) (TreeN.zero_le m))

variable (p : N)

def seed := r163EdgeUnit p (spineEdge o)
def orbit (x : H p) : TreeN → H p
    | [] => x
    | _::t => T TreeZ.oneZ p (orbit x t)

def seen (x : H p) (m t : TreeN) := P p (W m) (orbit p x t)
def mass (x : H p) (m t : TreeN) := Q p (seen p x m t)

theorem orbit_seed (t : TreeN) :
        orbit p (seed p) t = r163EdgeUnit p (spineEdge t) := by
    induction t with
    | nil => rfl
    | cons u t ih =>
        cases u
        rw [orbit,ih,p3dq_transport_edge_unit]
        apply congrArg (r163EdgeUnit p)
        change ((.spine (-J t + -TreeZ.oneZ) : N),o) = (.spine (-J (s t)),o)
        rw [← TreeN.add_one,TreeZ.ofN_add,neg_add,TreeZ.ofN_one]
        rfl

theorem orbit_pair (x y : H p) (t : TreeN) :
        B p (orbit p x t) (orbit p y t) = B p x y := by
    induction t with
    | nil => rfl
    | cons u t ih => rw [orbit,orbit,p3sel_transport_pair,ih]

theorem orbit_energy (x : H p) (t : TreeN) :
        Q p (orbit p x t) = Q p x := by
    rw [← omegaHaarCompletion_pair_self,orbit_pair,omegaHaarCompletion_pair_self]

theorem seed_energy : Q p (seed p) = 𝟙 := by
    rw [seed,← omegaHaarCompletion_pair_self,r163EdgeUnit_pair_self]

theorem seen_inside {m t : TreeN} (h : LE t m) :
        seen p (seed p) m t = orbit p (seed p) t := by
    rw [seen,orbit_seed]
    apply (r164EdgeProjection_fixed_iff p _ (omegaEdgeExhaustion_nodup m) _).mpr
    intro e he
    exact r163EdgeUnit_pair_distinct p _ _ (fun h' => he (h' ▸ (edge_mem_iff m t).mpr h))

theorem seen_outside {m t : TreeN} (h : LT m t) :
        seen p (seed p) m t = Z p := by
    rw [seen,orbit_seed,r164EdgeProjection]
    apply omegaHaarCompletion_pair_ext p
    intro y
    rw [r164EdgeSum_pair_right,omegaHaarCompletion_pair_zero_right]
    apply SComplex.sumRL_eq_zero
    intro e he
    have hn : e ≠ spineEdge t := by
        intro heq
        rw [heq] at he
        exact TreeN.not_lt_of_le ((edge_mem_iff m t).mp he) h
    rw [r164EdgeCoord,r163EdgeUnit_pair_distinct p _ _ hn,zero_mul]

theorem exact_threshold (m t : TreeN) :
        mass p (seed p) m t = if LE t m then 𝟙 else 𝟘 := by
    rcases TreeN.le_or_lt t m with h|h
    · rw [mass,seen_inside p h,orbit_energy,seed_energy,ite_eq_left h]
    · have hnot : ¬ LE t m := fun e => TreeN.not_lt_of_le e h
      rw [mass,seen_outside p h,← omegaHaarCompletion_pair_self,
          omegaHaarCompletion_pair_zero_left,ite_eq_right hnot]

theorem adjacent_diagonals (n : TreeN) :
        mass p (seed p) n n = 𝟙 ∧ mass p (seed p) n (s n) = 𝟘 := by
    rw [exact_threshold,exact_threshold,ite_eq_left (TreeN.le_refl n),
        ite_eq_right (fun h => TreeN.not_lt_of_le h (TreeN.lt_succ_self n))]
    exact ⟨rfl,rfl⟩

def stage (a : TreeN → Bool) (n : TreeN) :=
    if a n then s (n+n) else n+n

theorem stage_bounds (a : TreeN → Bool) (n : TreeN) :
        LE (n+n) (stage a n) ∧ LE (stage a n) (s (n+n)) := by
    unfold stage
    cases a n
    · exact ⟨TreeN.le_refl _,TreeN.le_succ _⟩
    · exact ⟨TreeN.le_succ _,TreeN.le_refl _⟩

theorem stage_strict (a : TreeN → Bool) (n : TreeN) :
        LT (stage a n) (stage a (s n)) := by
    have hl := (stage_bounds a (s n)).1
    rw [TreeN.succ_add,TreeN.add_succ] at hl
    exact TreeN.lt_of_le_of_lt (stage_bounds a n).2
        (TreeN.lt_of_lt_of_le (TreeN.lt_succ_self _) hl)

theorem stage_cofinal (a : TreeN → Bool) (n : TreeN) : LE n (stage a n) :=
    TreeN.le_trans (TreeN.le_add n n) (stage_bounds a n).1

theorem code_readout (a : TreeN → Bool) (n : TreeN) :
        mass p (seed p) (stage a n) (s (n+n)) = if a n then 𝟙 else 𝟘 := by
    rw [exact_threshold,stage]
    cases a n
    · exact ite_eq_right (fun h => TreeN.not_lt_of_le h (TreeN.lt_succ_self _))
    · exact ite_eq_left (TreeN.le_refl _)

theorem cofinal_separation (A C : TreeN) :
        ∃ m t, LE A m ∧ LE C t ∧
            mass p (seed p) m t = 𝟘 ∧ mass p (seed p) (s m) t = 𝟙 := by
    let n := TreeN.maxN A C
    exact ⟨n,s n,TreeN.le_maxN_left _ _,
        TreeN.le_trans (TreeN.le_maxN_right _ _) (TreeN.le_succ _),
        (adjacent_diagonals p n).2,(adjacent_diagonals p (s n)).1⟩

theorem no_uniform_approximation :
        ¬ ∃ m, ∀ t, Q p (D p (orbit p (seed p) t) (seen p (seed p) m t)) < 𝟙 := by
    rintro ⟨m,hm⟩
    have hh := hm (s m)
    have hs := p3_projection_energy_split p (P p (W m)) (r164EdgeProjection_selfAdjoint p _)
        (r164EdgeProjection_idem p _ (omegaEdgeExhaustion_nodup m)) (orbit p (seed p) (s m))
    change mass p (seed p) m (s m) +
        Q p (D p (orbit p (seed p) (s m)) (seen p (seed p) m (s m))) =
        Q p (orbit p (seed p) (s m)) at hs
    rw [(adjacent_diagonals p m).2,zero_add,orbit_energy,seed_energy] at hs
    rw [hs] at hh
    exact TreeR.lt_irrefl _ hh

end CNNA.DiagonalEscape
