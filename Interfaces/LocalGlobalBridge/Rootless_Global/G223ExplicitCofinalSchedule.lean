import Rootless_Global.G222CofinalFirstHitEncoding
import Rootless_Global.G219InfiniteSiblingPinning

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! ## Finite enumerators over the project's own carriers -/

theorem omegaChildPrefix_mem :
    ∀ (m k : TreeN), TreeN.PathLT k m → InL k (omegaChildPrefix m)
  | [], k, h => absurd h (TreeN.not_lt_zero k)
  | c :: m, k, h => by
      rw [UnaryPath.cons_eq_extend c m] at h
      cases TreeN.eq_or_lt_of_le (TreeN.le_of_lt_succ h) with
      | inl e => exact Or.inl e
      | inr hl => exact Or.inr (omegaChildPrefix_mem m k hl)

/-- All path counts `≤ n`. -/
def omegaUpTo (n : TreeN) : List TreeN := omegaChildPrefix (TreeN.succ n)

theorem omegaUpTo_mem {k n : TreeN} (h : TreeN.PathLE k n) :
    InL k (omegaUpTo n) :=
  omegaChildPrefix_mem _ k (TreeN.lt_succ_of_le h)

/-- All tree integers of magnitude `≤ n`. -/
def omegaSpineCoords (n : TreeN) : List TreeZ :=
  appL (mapL TreeZ.ofN (omegaUpTo n))
    (mapL (fun k => -TreeZ.ofN k) (omegaUpTo n))

theorem omegaSpineCoords_cover (z : TreeZ) :
    ∃ k : TreeN, ∀ n, TreeN.PathLE k n → InL z (omegaSpineCoords n) := by
  cases TreeZ.nonNeg_or_neg_nonNeg z with
  | inl h =>
      refine ⟨z.pos, ?_⟩
      intro n hn
      rw [TreeZ.nonNeg_eq h]
      exact inL_appL_left _ (inL_mapL TreeZ.ofN (omegaUpTo_mem hn))
  | inr h =>
      refine ⟨(-z).pos, ?_⟩
      intro n hn
      have hz : z = -TreeZ.ofN ((-z).pos) := by
        rw [← TreeZ.nonNeg_eq h, neg_neg]
      rw [hz]
      exact inL_appL_right _
        (inL_mapL (fun k => -TreeZ.ofN k) (omegaUpTo_mem hn))

def omegaWordLen : Word TreeN → TreeN
  | [] => []
  | _ :: w => UnitChild.only :: omegaWordLen w

def omegaWordMax : Word TreeN → TreeN
  | [] => TreeN.zero
  | c :: w => TreeN.maxN c (omegaWordMax w)

theorem omegaWordMax_spec :
    ∀ (w : Word TreeN) (c : TreeN), InL c w →
      TreeN.PathLE c (omegaWordMax w)
  | [], _, h => h.elim
  | d :: w, c, h => by
      change TreeN.PathLE c (TreeN.maxN d (omegaWordMax w))
      cases h with
      | inl e =>
          rw [e]
          exact TreeN.le_maxN_left _ _
      | inr hr =>
          exact TreeN.le_trans (omegaWordMax_spec w c hr)
            (TreeN.le_maxN_right _ _)

/-- All words over the letter list `L` of length at most the fuel. -/
def omegaWordsUpTo (L : List TreeN) : TreeN → List (Word TreeN)
  | [] => [[]]
  | _ :: k =>
      [] :: bindL (fun w => mapL (fun c => c :: w) L) (omegaWordsUpTo L k)

theorem omegaWordsUpTo_mem (L : List TreeN) :
    ∀ (w : Word TreeN) (k : TreeN),
      (∀ c, InL c w → InL c L) →
      TreeN.PathLE (omegaWordLen w) k → InL w (omegaWordsUpTo L k)
  | [], [], _, _ => Or.inl rfl
  | [], _ :: _, _, _ => Or.inl rfl
  | c :: w, [], _, h => by
      change TreeN.PathLE (UnitChild.only :: omegaWordLen w) [] at h
      cases h
  | c :: w, d :: k, hall, h => by
      change TreeN.PathLE (UnitChild.only :: omegaWordLen w) (d :: k) at h
      cases h with
      | succ_le _ _ h' =>
          apply Or.inr
          apply (inL_bindL_iff _ _ _).mpr
          refine ⟨w, omegaWordsUpTo_mem L w k
            (fun a ha => hall a (Or.inr ha)) h', ?_⟩
          exact inL_mapL (fun a => a :: w) (hall c (Or.inl rfl))

/-- Stage `n`: all nodes reached from a spine coordinate of magnitude
    `≤ n` by a descent word of length `≤ n` over labels `≤ n`. -/
def omegaNodeStage (n : TreeN) : List (OmegaNode TreeN.zero) :=
  bindL (fun z => mapL
      (fun w => omegaDescend TreeN.zero (OmegaNode.spine z) w)
      (omegaWordsUpTo (omegaUpTo n) n))
    (omegaSpineCoords n)

theorem omegaNodeStage_descend_cover (z : TreeZ) (w : Word TreeN) :
    ∃ k : TreeN, ∀ n, TreeN.PathLE k n →
      InL (omegaDescend TreeN.zero (OmegaNode.spine z) w)
        (omegaNodeStage n) := by
  obtain ⟨kz, hkz⟩ := omegaSpineCoords_cover z
  refine ⟨TreeN.maxN kz (TreeN.maxN (omegaWordLen w) (omegaWordMax w)), ?_⟩
  intro n hn
  have h1 : TreeN.PathLE kz n := TreeN.le_of_maxN_le_left hn
  have h23 := TreeN.le_of_maxN_le_right hn
  have h2 : TreeN.PathLE (omegaWordLen w) n := TreeN.le_of_maxN_le_left h23
  have h3 : TreeN.PathLE (omegaWordMax w) n := TreeN.le_of_maxN_le_right h23
  apply (inL_bindL_iff _ _ _).mpr
  refine ⟨z, hkz n h1, ?_⟩
  exact inL_mapL
    (fun w => omegaDescend TreeN.zero (OmegaNode.spine z) w)
    (omegaWordsUpTo_mem (omegaUpTo n) w n
      (fun c hc => omegaUpTo_mem
        (TreeN.le_trans (omegaWordMax_spec w c hc) h3)) h2)

/-- Every Ω-node lies in all sufficiently late stages. -/
theorem omegaNodeStage_cover (v : OmegaNode TreeN.zero) :
    ∃ k : TreeN, ∀ n, TreeN.PathLE k n → InL v (omegaNodeStage n) := by
  cases v with
  | spine z => exact omegaNodeStage_descend_cover z []
  | side z c hc w =>
      rw [← omega_side_from_spine z c hc w]
      exact omegaNodeStage_descend_cover z (w ++ [c])

/-! ## The explicit nested cofinal terminal schedule -/

/-- Cumulative schedule: the anchor and all stages up to `n`. -/
def omegaCofinalSchedule (anchor : OmegaNode TreeN.zero) :
    TreeN → List (OmegaNode TreeN.zero)
  | [] => anchor :: omegaNodeStage []
  | c :: n => appL (omegaNodeStage (c :: n)) (omegaCofinalSchedule anchor n)

theorem omegaCofinalSchedule_anchor (anchor : OmegaNode TreeN.zero) :
    ∀ n, InL anchor (omegaCofinalSchedule anchor n)
  | [] => Or.inl rfl
  | _ :: n => inL_appL_right _ (omegaCofinalSchedule_anchor anchor n)

theorem omegaCofinalSchedule_stage (anchor : OmegaNode TreeN.zero)
    (v : OmegaNode TreeN.zero) :
    ∀ n, InL v (omegaNodeStage n) → InL v (omegaCofinalSchedule anchor n)
  | [], h => Or.inr h
  | _ :: _, h => inL_appL_left _ h

theorem omegaCofinalSchedule_nested (anchor : OmegaNode TreeN.zero) :
    ∀ (m n : TreeN), TreeN.PathLE n m →
      ∀ v, InL v (omegaCofinalSchedule anchor n) →
        InL v (omegaCofinalSchedule anchor m)
  | [], n, h, v, hv => by
      cases h
      exact hv
  | c :: m, n, h, v, hv => by
      cases TreeN.eq_or_lt_of_le h with
      | inl e =>
          rw [e] at hv
          exact hv
      | inr hl =>
          rw [UnaryPath.cons_eq_extend c m] at hl
          exact inL_appL_right _
            (omegaCofinalSchedule_nested anchor m n
              (TreeN.le_of_lt_succ hl) v hv)

theorem omegaCofinalSchedule_cofinal (anchor : OmegaNode TreeN.zero)
    (v : OmegaNode TreeN.zero) :
    ∃ n, InL v (omegaCofinalSchedule anchor n) := by
  obtain ⟨k, hk⟩ := omegaNodeStage_cover v
  exact ⟨k, omegaCofinalSchedule_stage anchor v k (hk k (TreeN.le_refl k))⟩

/-- **Closed LPO reduction on Ω.** For the explicit nested, node-cofinal
    terminal schedule: if every bounded-energy potential has a Cauchy
    modulus for its finite free-response energies, then LPO holds.
    No schedule, encoding or support list is assumed. -/
theorem omegaExplicitCofinalModuli_imply_LPO
    (anchor : OmegaNode TreeN.zero)
    (H : ∀ g, omegaBoundedEnergy TreeN.zero g →
      ∃ μ, TOField.IsModulus
        (omegaSolvedTerminalChain anchor (omegaCofinalSchedule anchor)
          (omegaCofinalSchedule_anchor anchor)
          (fun n m h => omegaCofinalSchedule_nested anchor m n h) g).energy μ) :
    TreeR.LPO :=
  omegaCofinalModuli_imply_LPO anchor (omegaCofinalSchedule anchor)
    (omegaCofinalSchedule_anchor anchor)
    (fun n m h => omegaCofinalSchedule_nested anchor m n h)
    (omegaCofinalSchedule_cofinal anchor) H

end Rootless
end LocalStar
