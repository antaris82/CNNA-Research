import Rootless_Global.G333InfiniteEdgeEnergyIsometry
import Rootless_Global.G280CertifiedCutCompletion
import Rootless_Global.G223ExplicitCofinalSchedule

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

/-! # G336 — An explicit exhaustion of all primitive Omega edges

`OmegaNestedRealEdgeData` (G327) asks for nested duplicate-free finite edge
lists covering every primitive Omega edge.  This module constructs such an
exhaustion, so the hypotheses of G327–G333 are inhabited, and shows that
every rational potential with a certified cut (G280), in particular the
harmonic sector dipole, is an instance of the infinite real edge
integration of G332.

No choice principle is used: the exhaustion is a concrete list function. -/

/-- Edges whose base node lies in the explicit node stage `n` and whose
    child label is at most `n`. -/
def omegaEdgeRawStage (n : TreeN) : List (OmegaOrientedEdge TreeN.zero) :=
  bindL (fun v => mapL (fun c => (v, c)) (omegaUpTo n)) (omegaNodeStage n)

theorem omegaEdgeRawStage_cover (e : OmegaOrientedEdge TreeN.zero) :
    ∃ n, InL e (omegaEdgeRawStage n) := by
  obtain ⟨k, hk⟩ := omegaNodeStage_cover e.1
  refine ⟨TreeN.maxN k e.2, ?_⟩
  apply (inL_bindL_iff _ _ _).mpr
  exact ⟨e.1, hk _ (TreeN.le_maxN_left k e.2),
    inL_mapL (fun c => (e.1, c)) (omegaUpTo_mem (TreeN.le_maxN_right k e.2))⟩

/-- Cumulative stages. -/
def omegaEdgeCumulative : TreeN → List (OmegaOrientedEdge TreeN.zero)
  | [] => omegaEdgeRawStage []
  | c :: n => appL (omegaEdgeRawStage (c :: n)) (omegaEdgeCumulative n)

theorem omegaEdgeCumulative_stage (e : OmegaOrientedEdge TreeN.zero) :
    ∀ n, InL e (omegaEdgeRawStage n) → InL e (omegaEdgeCumulative n)
  | [], h => h
  | _ :: _, h => inL_appL_left _ h

theorem omegaEdgeCumulative_nested :
    ∀ (m n : TreeN), TreeN.PathLE n m →
      ∀ e, InL e (omegaEdgeCumulative n) → InL e (omegaEdgeCumulative m)
  | [], n, h, e, he => by
      cases h
      exact he
  | c :: m, n, h, e, he => by
      cases TreeN.eq_or_lt_of_le h with
      | inl heq =>
          rw [heq] at he
          exact he
      | inr hl =>
          rw [UnaryPath.cons_eq_extend c m] at hl
          exact inL_appL_right _
            (omegaEdgeCumulative_nested m n (TreeN.le_of_lt_succ hl) e he)

/-- **The explicit edge exhaustion.** -/
def omegaEdgeExhaustion (n : TreeN) : List (OmegaOrientedEdge TreeN.zero) :=
  FTree.dedupL (omegaEdgeCumulative n)

theorem omegaEdgeExhaustion_nodup (n : TreeN) :
    NodupL (omegaEdgeExhaustion n) :=
  FTree.nodup_dedupL _

theorem omegaEdgeExhaustion_nested (n m : TreeN) (h : TreeN.PathLE n m)
    (e : OmegaOrientedEdge TreeN.zero)
    (he : InL e (omegaEdgeExhaustion n)) : InL e (omegaEdgeExhaustion m) :=
  (FTree.mem_dedupL _ e).mpr
    (omegaEdgeCumulative_nested m n h e ((FTree.mem_dedupL _ e).mp he))

theorem omegaEdgeExhaustion_covers (e : OmegaOrientedEdge TreeN.zero) :
    ∃ n, InL e (omegaEdgeExhaustion n) := by
  obtain ⟨n, hn⟩ := omegaEdgeRawStage_cover e
  exact ⟨n, (FTree.mem_dedupL _ e).mpr (omegaEdgeCumulative_stage e n hn)⟩

/-- Every real edge family carries nested edge data: the structure of G327
    is inhabited for every `g`. -/
def omegaExhaustionEdgeData
    (g : OmegaOrientedEdge TreeN.zero → TreeR QStar) :
    OmegaNestedRealEdgeData where
  value := g
  cut := omegaEdgeExhaustion
  nodup := omegaEdgeExhaustion_nodup
  nested := omegaEdgeExhaustion_nested
  covers := omegaEdgeExhaustion_covers

/-- A family vanishing outside a *given* stage has an explicit tail
    certificate with constant modulus. -/
def omegaStageSupportedTailCertificate (D : OmegaNestedRealEdgeData)
    (N : TreeN) (h : ∀ e, ¬ InL e (D.cut N) → D.value e = 𝟘) :
    OmegaNestedRealTailCertificate D where
  modulus := fun _ => N
  tail := by
    intro k n m hn _
    have hz : SComplex.sumRL (D.cut m) (omegaNestedNewEdgeCost D n) = 𝟘 := by
      apply SComplex.sumRL_eq_zero
      intro e _
      cases hb : memB e (D.cut n) with
      | true =>
          exact omegaNestedNewEdgeCost_old D n e ((memB_iff e (D.cut n)).mp hb)
      | false =>
          have hne : ¬ InL e (D.cut n) := fun hin => by
            have := (memB_iff e (D.cut n)).mpr hin
            rw [hb] at this
            exact Bool.noConfusion this
          rw [omegaNestedNewEdgeCost_new D n e hne,
            h e (fun hN => hne (D.nested N n hn e hN)), CSR.mul_zero]
    rw [hz]
    exact TreeR.ofQ_le_ofQ (eps_nonneg (K := QStar) k)

/-! ## Certified rational potentials are instances of the real integration -/

/-- Nested real edge data of a rational potential with a certified cut:
    the certified cuts are merged with the explicit exhaustion, so that
    every Omega edge is covered. -/
def omegaCertifiedNestedData (U : OmegaNode TreeN.zero → QStar)
    (C : OmegaCertifiedCut U) : OmegaNestedRealEdgeData where
  value := fun e => TreeR.ofQ (omegaEdgeDrop TreeN.zero U e)
  cut := fun n => FTree.dedupL (appL (C.cuts n) (omegaEdgeExhaustion n))
  nodup := fun _ => FTree.nodup_dedupL _
  nested := by
    intro n m h e he
    apply (FTree.mem_dedupL _ e).mpr
    cases inL_appL_cases _ _ ((FTree.mem_dedupL _ e).mp he) with
    | inl hc => exact inL_appL_left _ (C.nested n m h e hc)
    | inr hx => exact inL_appL_right _ (omegaEdgeExhaustion_nested n m h e hx)
  covers := by
    intro e
    obtain ⟨n, hn⟩ := omegaEdgeExhaustion_covers e
    exact ⟨n, (FTree.mem_dedupL _ e).mpr (inL_appL_right _ hn)⟩

theorem omegaCertifiedNestedData_cut_of_certified
    (U : OmegaNode TreeN.zero → QStar) (C : OmegaCertifiedCut U)
    (n : TreeN) (e : OmegaOrientedEdge TreeN.zero) (he : InL e (C.cuts n)) :
    InL e ((omegaCertifiedNestedData U C).cut n) :=
  (FTree.mem_dedupL _ e).mpr (inL_appL_left _ he)

/-- The certified exterior modulus is a quadratic tail certificate for the
    merged data.  The modulus is the given one; nothing is extracted from
    mere boundedness. -/
def omegaCertifiedNestedTail (U : OmegaNode TreeN.zero → QStar)
    (C : OmegaCertifiedCut U) :
    OmegaNestedRealTailCertificate (omegaCertifiedNestedData U C) where
  modulus := C.modulus
  tail := by
    intro k n m hn _
    have hterm : ∀ e, InL e ((omegaCertifiedNestedData U C).cut m) →
        omegaNestedNewEdgeCost (omegaCertifiedNestedData U C) n e ≤
          TreeR.ofQ (omegaPrimitiveExteriorCost U (C.cuts (C.modulus k)) e) := by
      intro e _
      cases hb : memB e ((omegaCertifiedNestedData U C).cut n) with
      | true =>
          rw [omegaNestedNewEdgeCost_old (omegaCertifiedNestedData U C) n e
            ((memB_iff e _).mp hb)]
          apply TreeR.ofQ_le_ofQ
          unfold omegaPrimitiveExteriorCost
          cases ha : memB e (C.cuts (C.modulus k)) with
          | true => exact le_refl _
          | false => exact mul_self_nonneg _
      | false =>
          have hne : ¬ InL e ((omegaCertifiedNestedData U C).cut n) :=
            fun hin => by
              have := (memB_iff e _).mpr hin
              rw [hb] at this
              exact Bool.noConfusion this
          have ha : memB e (C.cuts (C.modulus k)) = false := by
            cases hm : memB e (C.cuts (C.modulus k)) with
            | false => rfl
            | true =>
                exact False.elim (hne
                  (omegaCertifiedNestedData_cut_of_certified U C n e
                    (C.nested (C.modulus k) n hn e ((memB_iff e _).mp hm))))
          have hext : omegaPrimitiveExteriorCost U (C.cuts (C.modulus k)) e =
              omegaEdgeCost TreeN.zero U e := by
            unfold omegaPrimitiveExteriorCost
            rw [ha]
            rfl
          rw [omegaNestedNewEdgeCost_new (omegaCertifiedNestedData U C) n e hne,
            hext]
          change TreeR.ofQ (omegaEdgeDrop TreeN.zero U e) *
              TreeR.ofQ (omegaEdgeDrop TreeN.zero U e) ≤
            TreeR.ofQ (omegaEdgeDrop TreeN.zero U e * omegaEdgeDrop TreeN.zero U e)
          rw [TreeR.ofQ_mul]
          exact TreeR.le_refl _
    have h1 := SComplex.sumRL_le _ hterm
    rw [SComplex.sumRL_ofQ] at h1
    exact TreeR.le_trans h1
      (TreeR.ofQ_le_ofQ
        (C.tail k _ ((omegaCertifiedNestedData U C).nodup m)))

/-- **Bridge.**  The infinite real edge integration of G332, applied to the
    merged data, returns exactly the pinned rational potential. -/
theorem omegaCertifiedNestedLimit_eq_pinned
    (a : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) (C : OmegaCertifiedCut U) :
    omegaNestedRealIntegratedLimit a (omegaCertifiedNestedData U C)
        (omegaCertifiedNestedTail U C) =
      omegaPinnedRationalPotential a U hU := by
  apply Eq.symm
  apply omegaNestedRealIntegratedLimit_unique
  intro e
  change (TreeR.ofQ (U e.1) + -TreeR.ofQ (U a)) +
      -(TreeR.ofQ (U (omegaStep TreeN.zero e.1 e.2)) + -TreeR.ofQ (U a)) =
    TreeR.ofQ (U e.1 + -U (omegaStep TreeN.zero e.1 e.2))
  rw [CRing.sub_sub_sub_cancel, TreeR.ofQ_add, TreeR.ofQ_neg]

/-- The two completions agree: the certified cut limit of G280 is the
    infinite edge integral of G332. -/
theorem omegaCertifiedCutLimit_eq_nestedLimit
    (a : OmegaNode TreeN.zero) (U : OmegaNode TreeN.zero → QStar)
    (hU : omegaBoundedEnergy TreeN.zero U) (C : OmegaCertifiedCut U) :
    omegaCertifiedCutLimit a U C =
      omegaNestedRealIntegratedLimit a (omegaCertifiedNestedData U C)
        (omegaCertifiedNestedTail U C) :=
  (omegaCertifiedCutLimit_identified a U hU C).trans
    (omegaCertifiedNestedLimit_eq_pinned a U hU C).symm

/-! ## The harmonic sector dipole -/

/-- The certified cut of the harmonic sector dipole, packaged. -/
def omegaSectorDipoleCertifiedCut (b : TreeN) (z : TreeZ) (label : TreeN)
    (hl : label ≠ TreeN.zero) :
    OmegaCertifiedCut
      (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole) where
  cuts := omegaSectorEdgeCut TreeN.zero (OmegaNode.side z label hl [])
    (TreeN.succ (TreeN.succ b))
  nodup := omegaSectorEdgeCut_nodup _ _ _
  nested := omegaSectorEdgeCut_nested _ _ _
  modulus := omegaMatchedSideTailModulus b z label hl 𝟙
  tail := omegaSectorDipole_tail_modulus b z label hl

/-- **The dipole is an instance of the infinite real edge integration.** -/
theorem omegaSectorDipole_eq_nestedLimit (b : TreeN) (z : TreeZ)
    (label : TreeN) (hl : label ≠ TreeN.zero) (a : OmegaNode TreeN.zero) :
    omegaNestedRealIntegratedLimit a
        (omegaCertifiedNestedData _ (omegaSectorDipoleCertifiedCut b z label hl))
        (omegaCertifiedNestedTail _ (omegaSectorDipoleCertifiedCut b z label hl)) =
      omegaPinnedRationalPotential a
        (omegaBalancedSidePotential (TreeN.succ b) z label omegaSectorDipole)
        ⟨omegaMatchedSideShellTotal (TreeN.succ b) z label hl 𝟙,
          omegaSectorDipole_global_energy_bound b z label hl⟩ :=
  omegaCertifiedNestedLimit_eq_pinned a _ _ _

end Rootless
end LocalStar
