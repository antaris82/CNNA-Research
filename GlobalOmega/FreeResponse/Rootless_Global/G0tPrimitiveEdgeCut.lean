import Rootless_Global.G0j2GlobalEnergyCore

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

theorem omegaBase_step_mono (v : OmegaNode TreeN.zero) (c : TreeN) :
    TreeZ.LE (omegaBase v) (omegaBase (omegaStep TreeN.zero v c)) := by
  cases v with
  | spine z =>
      by_cases hc : c = TreeN.zero
      · subst c
        change TreeZ.LE z (z + TreeZ.oneZ)
        have h01 : TreeZ.LE TreeZ.zeroZ TreeZ.oneZ :=
          TreeZ.ofN_le_ofN (TreeN.zero_le TreeN.one)
        have h := TreeZ.add_le_add_left z h01
        rw [TreeZ.add_comm' z TreeZ.zeroZ, TreeZ.zero_add' z] at h
        exact h
      · have hs : omegaStep TreeN.zero (OmegaNode.spine z) c =
            OmegaNode.side z c hc [] := by
          change (if h : c = TreeN.zero then
            OmegaNode.spine (z + TreeZ.oneZ) else OmegaNode.side z c h []) = _
          rw [dite_eq_right hc]
        rw [hs]
        exact TreeZ.le_refl z
  | side z d hd w =>
      change TreeZ.LE z z
      exact TreeZ.le_refl z

theorem omegaBase_descend_mono (v : OmegaNode TreeN.zero) :
    (w : Word TreeN) →
      TreeZ.LE (omegaBase v)
        (omegaBase (omegaDescend TreeN.zero v w))
  | [] => TreeZ.le_refl (omegaBase v)
  | c :: w =>
      TreeZ.le_trans (omegaBase_descend_mono v w)
        (omegaBase_step_mono (omegaDescend TreeN.zero v w) c)

theorem omegaSpineCone_iff_base_le (z : TreeZ)
    (v : OmegaNode TreeN.zero) :
    OmegaInCone TreeN.zero (OmegaNode.spine z) v ↔
      TreeZ.LE z (omegaBase v) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := h
    have hb := omegaBase_descend_mono (OmegaNode.spine z) w
    change TreeZ.LE z (omegaBase (omegaDescend TreeN.zero (OmegaNode.spine z) w)) at hb
    rw [hw] at hb
    exact hb
  · exact omega_from_lower_spine z v

def omegaSpineConeDecidable (z : TreeZ)
    (v : OmegaNode TreeN.zero) :
    Decidable (OmegaInCone TreeN.zero (OmegaNode.spine z) v) :=
  if h : TreeZ.LE z (omegaBase v) then
    isTrue ((omegaSpineCone_iff_base_le z v).mpr h)
  else
    isFalse (fun hc => h ((omegaSpineCone_iff_base_le z v).mp hc))


def omegaWordAncestors : Word TreeN → List (Word TreeN)
  | [] => [[]]
  | c :: w => (c :: w) :: omegaWordAncestors w

theorem omegaWordAncestors_mem_iff :
    (t x : Word TreeN) →
      InL x (omegaWordAncestors t) ↔ Word.IsDesc x t
  | [], x => by
      constructor
      · intro h
        cases h with
        | inl he =>
            rw [he]
            exact Word.isDesc_refl []
        | inr he => exact he.elim
      · intro h
        obtain ⟨l, hl⟩ := h
        cases l with
        | nil => exact Or.inl hl.symm
        | cons d l => cases hl
  | c :: t, x => by
      constructor
      · intro h
        cases h with
        | inl he =>
            rw [he]
            exact Word.isDesc_refl _
        | inr he =>
            exact Word.isDesc_cons c ((omegaWordAncestors_mem_iff t x).mp he)
      · intro h
        obtain ⟨l, hl⟩ := h
        cases l with
        | nil => exact Or.inl hl.symm
        | cons d l =>
            have hp : t = appL l x := (List.cons.inj hl).2
            exact Or.inr ((omegaWordAncestors_mem_iff t x).mpr ⟨l, hp⟩)

theorem omegaDescend_side (z : TreeZ) (d : TreeN)
    (hd : d ≠ TreeN.zero) (w t : Word TreeN) :
    omegaDescend TreeN.zero (OmegaNode.side z d hd w) t =
      OmegaNode.side z d hd (appL t w) := by
  induction t with
  | nil => rfl
  | cons c t ih =>
      change omegaStep TreeN.zero
          (omegaDescend TreeN.zero (OmegaNode.side z d hd w) t) c =
        OmegaNode.side z d hd (c :: appL t w)
      rw [ih]
      rfl

theorem omegaSideCone_iff (z : TreeZ) (d : TreeN)
    (hd : d ≠ TreeN.zero) (w : Word TreeN)
    (v : OmegaNode TreeN.zero) :
    OmegaInCone TreeN.zero (OmegaNode.side z d hd w) v ↔
      match v with
      | .spine _ => False
      | .side z' d' _ t => z = z' ∧ d = d' ∧ Word.IsDesc w t := by
  cases v with
  | spine z' =>
      constructor
      · intro h
        obtain ⟨t, ht⟩ := h
        rw [omegaDescend_side] at ht
        cases ht
      · intro h
        exact h.elim
  | side z' d' hd' t =>
      constructor
      · intro h
        obtain ⟨l, hl⟩ := h
        rw [omegaDescend_side] at hl
        have hcode := congrArg (omegaNodeCode TreeN.zero) hl
        have hz : z = z' := congrArg Prod.fst hcode
        have hsome : some (d, appL l w) = some (d', t) :=
          congrArg Prod.snd hcode
        have hp : (d, appL l w) = (d', t) := Option.some.inj hsome
        have hdir : d = d' := congrArg Prod.fst hp
        have hw : appL l w = t := congrArg Prod.snd hp
        exact ⟨hz, hdir, ⟨l, hw.symm⟩⟩
      · intro h
        obtain ⟨hz, hdir, ⟨l, hl⟩⟩ := h
        subst z'
        subst d'
        refine ⟨l, ?_⟩
        rw [omegaDescend_side, hl]

def omegaSideConeDecidable (z : TreeZ) (d : TreeN)
    (hd : d ≠ TreeN.zero) (w : Word TreeN)
    (v : OmegaNode TreeN.zero) :
    Decidable (OmegaInCone TreeN.zero (OmegaNode.side z d hd w) v) :=
  match v with
  | .spine z' =>
      isFalse (fun h =>
        (omegaSideCone_iff z d hd w (OmegaNode.spine z')).mp h)
  | .side z' d' hd' t =>
      if h : z = z' ∧ d = d' ∧ memB w (omegaWordAncestors t) = true then
        isTrue ((omegaSideCone_iff z d hd w (OmegaNode.side z' d' hd' t)).mpr
          ⟨h.1, h.2.1,
            (omegaWordAncestors_mem_iff t w).mp
              ((memB_iff w (omegaWordAncestors t)).mp h.2.2)⟩)
      else
        isFalse (fun hcone => h (by
          obtain ⟨hz, hdir, hw⟩ :=
            (omegaSideCone_iff z d hd w (OmegaNode.side z' d' hd' t)).mp hcone
          exact ⟨hz, hdir,
            (memB_iff w (omegaWordAncestors t)).mpr
              ((omegaWordAncestors_mem_iff t w).mpr hw)⟩))

def omegaConeDecidable (r v : OmegaNode TreeN.zero) :
    Decidable (OmegaInCone TreeN.zero r v) :=
  match r with
  | .spine z => omegaSpineConeDecidable z v
  | .side z d hd w => omegaSideConeDecidable z d hd w v

def omegaPrimitiveCutProject (v : OmegaNode TreeN.zero)
    (c : TreeN) (u : OmegaNode TreeN.zero) : OmegaNode TreeN.zero :=
  letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) :=
    omegaConeDecidable (omegaStep TreeN.zero v c) u
  if OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u then
    omegaStep TreeN.zero v c else v

theorem omegaPrimitiveCutProject_inside (v : OmegaNode TreeN.zero)
    (c : TreeN) (u : OmegaNode TreeN.zero)
    (h : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) :
    omegaPrimitiveCutProject v c u = omegaStep TreeN.zero v c := by
  unfold omegaPrimitiveCutProject
  rw [ite_eq_left h]

theorem omegaPrimitiveCutProject_outside (v : OmegaNode TreeN.zero)
    (c : TreeN) (u : OmegaNode TreeN.zero)
    (h : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) :
    omegaPrimitiveCutProject v c u = v := by
  unfold omegaPrimitiveCutProject
  rw [ite_eq_right h]

theorem omegaPrimitiveCutProject_parent (v : OmegaNode TreeN.zero)
    (c : TreeN) : omegaPrimitiveCutProject v c v = v :=
  omegaPrimitiveCutProject_outside v c v
    (omega_not_inCone_child_parent TreeN.zero v c)

theorem omegaPrimitiveCutProject_child (v : OmegaNode TreeN.zero)
    (c : TreeN) :
    omegaPrimitiveCutProject v c (omegaStep TreeN.zero v c) =
      omegaStep TreeN.zero v c :=
  omegaPrimitiveCutProject_inside v c _ ⟨[], rfl⟩

theorem omegaPrimitiveCutProject_lands (v : OmegaNode TreeN.zero)
    (c : TreeN) (u : OmegaNode TreeN.zero) :
    omegaPrimitiveCutProject v c u = v ∨
      omegaPrimitiveCutProject v c u = omegaStep TreeN.zero v c := by
  letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) :=
    omegaConeDecidable (omegaStep TreeN.zero v c) u
  by_cases h : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u
  · exact Or.inr (omegaPrimitiveCutProject_inside v c u h)
  · exact Or.inl (omegaPrimitiveCutProject_outside v c u h)

theorem omegaPrimitiveCutProject_idempotent (v : OmegaNode TreeN.zero)
    (c : TreeN) (u : OmegaNode TreeN.zero) :
    omegaPrimitiveCutProject v c (omegaPrimitiveCutProject v c u) =
      omegaPrimitiveCutProject v c u := by
  cases omegaPrimitiveCutProject_lands v c u with
  | inl h => rw [h, omegaPrimitiveCutProject_parent]
  | inr h => rw [h, omegaPrimitiveCutProject_child]

theorem omegaPrimitiveCutProject_edge_out (v : OmegaNode TreeN.zero)
    (c : TreeN) (u : OmegaNode TreeN.zero) (d : TreeN)
    (h : u ≠ v ∨ d ≠ c) :
    omegaPrimitiveCutProject v c (omegaStep TreeN.zero u d) =
      omegaPrimitiveCutProject v c u := by
  have hh : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u ↔
      OmegaInCone TreeN.zero (omegaStep TreeN.zero v c)
        (omegaStep TreeN.zero u d) :=
    omega_inCone_avoid_iff TreeN.zero v c
      (OmegaAvoidReach.forward u d h)
  letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) :=
    omegaConeDecidable (omegaStep TreeN.zero v c) u
  by_cases hu : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u
  · rw [omegaPrimitiveCutProject_inside v c _ (hh.mp hu),
      omegaPrimitiveCutProject_inside v c u hu]
  · have hs : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c)
        (omegaStep TreeN.zero u d) := fun hh' => hu (hh.mpr hh')
    rw [omegaPrimitiveCutProject_outside v c _ hs,
      omegaPrimitiveCutProject_outside v c u hu]

def omegaPrimitiveCutPotential (v : OmegaNode TreeN.zero)
    (c : TreeN) (a b : QStar) (u : OmegaNode TreeN.zero) : QStar :=
  letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) :=
    omegaConeDecidable (omegaStep TreeN.zero v c) u
  if OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u then b else a

theorem omegaPrimitiveCutPotential_inside (v : OmegaNode TreeN.zero)
    (c : TreeN) (a b : QStar) (u : OmegaNode TreeN.zero)
    (h : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) :
    omegaPrimitiveCutPotential v c a b u = b := by
  unfold omegaPrimitiveCutPotential
  rw [ite_eq_left h]

theorem omegaPrimitiveCutPotential_outside (v : OmegaNode TreeN.zero)
    (c : TreeN) (a b : QStar) (u : OmegaNode TreeN.zero)
    (h : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) :
    omegaPrimitiveCutPotential v c a b u = a := by
  unfold omegaPrimitiveCutPotential
  rw [ite_eq_right h]

theorem omegaPrimitiveCutPotential_trace_parent (v : OmegaNode TreeN.zero)
    (c : TreeN) (a b : QStar) :
    omegaPrimitiveCutPotential v c a b v = a :=
  omegaPrimitiveCutPotential_outside v c a b v
    (omega_not_inCone_child_parent TreeN.zero v c)

theorem omegaPrimitiveCutPotential_trace_child (v : OmegaNode TreeN.zero)
    (c : TreeN) (a b : QStar) :
    omegaPrimitiveCutPotential v c a b (omegaStep TreeN.zero v c) = b :=
  omegaPrimitiveCutPotential_inside v c a b _ ⟨[], rfl⟩

theorem omegaPrimitiveCutPotential_drop (v : OmegaNode TreeN.zero)
    (c : TreeN) (a b : QStar) :
    omegaEdgeDrop TreeN.zero (omegaPrimitiveCutPotential v c a b) (v, c) =
      a + -b := by
  unfold omegaEdgeDrop omegaOutFlux
  rw [omegaPrimitiveCutPotential_trace_parent,
    omegaPrimitiveCutPotential_trace_child]

theorem omegaPrimitiveCutPotential_noExterior (v : OmegaNode TreeN.zero)
    (c : TreeN) (a b : QStar) (e : OmegaOrientedEdge TreeN.zero)
    (he : e ≠ (v, c)) :
    omegaEdgeDrop TreeN.zero (omegaPrimitiveCutPotential v c a b) e = 𝟘 := by
  obtain ⟨u, d⟩ := e
  letI : DecidableEq (OmegaNode TreeN.zero) := omegaNodeDecEq TreeN.zero
  have h : u ≠ v ∨ d ≠ c := by
    by_cases hu : u = v
    · right
      intro hd
      exact he (Prod.ext hu hd)
    · exact Or.inl hu
  have hh : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u ↔
      OmegaInCone TreeN.zero (omegaStep TreeN.zero v c)
        (omegaStep TreeN.zero u d) :=
    omega_inCone_avoid_iff TreeN.zero v c
      (OmegaAvoidReach.forward u d h)
  letI : Decidable (OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u) :=
    omegaConeDecidable (omegaStep TreeN.zero v c) u
  unfold omegaEdgeDrop omegaOutFlux
  by_cases hu : OmegaInCone TreeN.zero (omegaStep TreeN.zero v c) u
  · rw [omegaPrimitiveCutPotential_inside v c a b u hu,
      omegaPrimitiveCutPotential_inside v c a b _ (hh.mp hu)]
    exact add_neg_cancel b
  · have hs : ¬ OmegaInCone TreeN.zero (omegaStep TreeN.zero v c)
        (omegaStep TreeN.zero u d) := fun hi => hu (hh.mpr hi)
    rw [omegaPrimitiveCutPotential_outside v c a b u hu,
      omegaPrimitiveCutPotential_outside v c a b _ hs]
    exact add_neg_cancel a

theorem omegaPrimitiveCutPotential_finiteGradient (v : OmegaNode TreeN.zero)
    (c : TreeN) (a b : QStar) :
    omegaFiniteGradient TreeN.zero (omegaPrimitiveCutPotential v c a b) := by
  refine ⟨[(v, c)], ?_⟩
  intro e he
  exact omegaPrimitiveCutPotential_noExterior v c a b e
    (fun heq => he (Or.inl heq))

theorem omegaPrimitiveCutPotential_energyBound (v : OmegaNode TreeN.zero)
    (c : TreeN) (a b : QStar) :
    omegaEnergyBound TreeN.zero (omegaPrimitiveCutPotential v c a b)
      ((a + -b) * (a + -b)) := by
  let U : OmegaNode TreeN.zero → QStar := omegaPrimitiveCutPotential v c a b
  have hz : ∀ e, ¬ InL e ([(v, c)] : List (OmegaOrientedEdge TreeN.zero)) →
      omegaEdgeDrop TreeN.zero U e = 𝟘 := by
    intro e he
    exact omegaPrimitiveCutPotential_noExterior v c a b e
      (fun heq => he (Or.inl heq))
  have hb := omegaFiniteGradient_energyBound TreeN.zero U [(v, c)] hz
  have hsingle :
      sumL (FTree.dedupL [(v, c)]) (omegaEdgeCost TreeN.zero U) =
        omegaEdgeCost TreeN.zero U (v, c) := by
    change omegaEdgeCost TreeN.zero U (v, c) + 𝟘 =
      omegaEdgeCost TreeN.zero U (v, c)
    exact CSR.add_zero _
  change omegaEnergyBound TreeN.zero U
    (sumL (FTree.dedupL [(v, c)]) (omegaEdgeCost TreeN.zero U)) at hb
  rw [hsingle] at hb
  have hcost : omegaEdgeCost TreeN.zero U (v, c) =
      (a + -b) * (a + -b) := by
    unfold omegaEdgeCost
    rw [omegaPrimitiveCutPotential_drop]
  rw [hcost] at hb
  exact hb

theorem omegaPrimitiveCutPotential_global_minimal (v : OmegaNode TreeN.zero)
    (c : TreeN) (a b : QStar)
    (V : OmegaNode TreeN.zero → QStar) (M : QStar)
    (hv : V v = a)
    (hc : V (omegaStep TreeN.zero v c) = b)
    (hBound : omegaEnergyBound TreeN.zero V M) :
    omegaEnergyBound TreeN.zero (omegaPrimitiveCutPotential v c a b)
        ((a + -b) * (a + -b)) ∧
      (a + -b) * (a + -b) ≤ M := by
  constructor
  · exact omegaPrimitiveCutPotential_energyBound v c a b
  · have h := omegaEnergyBound_edge TreeN.zero V M hBound (v, c)
    change (V v + -V (omegaStep TreeN.zero v c)) *
      (V v + -V (omegaStep TreeN.zero v c)) ≤ M at h
    rw [hv, hc] at h
    exact h


end Rootless
end LocalStar
