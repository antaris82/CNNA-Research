import Rootless_Global.G188ThreeRegionGluing

open CSR CRing TField TOField ListOps

namespace LocalStar
namespace Rootless

abbrev OmegaFiniteRegion (axis : TreeN) :=
  List (OmegaOrientedEdge axis) × (OmegaNode axis → QStar)

def omegaManyRegionEdges (axis : TreeN) : List (OmegaFiniteRegion axis) → List (OmegaOrientedEdge axis)
  | [] => []
  | p :: ps => appL p.1 (omegaManyRegionEdges axis ps)

def omegaManyRegionGlue (axis : TreeN) :
    List (OmegaFiniteRegion axis) → (OmegaNode axis → QStar) → OmegaNode axis → QStar
  | [], base => base
  | p :: ps, base => omegaRegionGlue axis p.1 p.2 (omegaManyRegionGlue axis ps base)

def OmegaManyRegionCompatible (axis : TreeN) (ps : List (OmegaFiniteRegion axis)) : Prop :=
  ∀ p, InL p ps → ∀ q, InL q ps → ∀ x,
    InL x (omegaRegionEndpoints axis p.1) →
    InL x (omegaRegionEndpoints axis q.1) → p.2 x = q.2 x

theorem omegaManyRegionGlue_endpoint (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (base : OmegaNode axis → QStar)
    (compat : OmegaManyRegionCompatible axis ps)
    (p : OmegaFiniteRegion axis) (hp : InL p ps)
    (x : OmegaNode axis) (hx : InL x (omegaRegionEndpoints axis p.1)) :
    omegaManyRegionGlue axis ps base x = p.2 x := by
  induction ps with
  | nil => exact False.elim hp
  | cons q qs ih =>
    change omegaRegionGlue axis q.1 q.2 (omegaManyRegionGlue axis qs base) x = p.2 x
    cases hp with
    | inl h =>
      subst p
      exact omegaRegionGlue_left axis q.1 q.2 _ x hx
    | inr hp =>
      have htail : OmegaManyRegionCompatible axis qs := by
        intro r hr s hs y hyr hys
        exact compat r (Or.inr hr) s (Or.inr hs) y hyr hys
      have htailvalue := ih htail hp
      cases hb : memB x (omegaRegionEndpoints axis q.1) with
      | true =>
        have hq : InL x (omegaRegionEndpoints axis q.1) := (memB_iff _ _).mp hb
        rw [omegaRegionGlue_left axis q.1 q.2 _ x hq]
        exact compat q (Or.inl rfl) p (Or.inr hp) x hq hx
      | false =>
        unfold omegaRegionGlue
        rw [hb]
        exact htailvalue

theorem omegaManyRegionGlue_trace (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (base : OmegaNode axis → QStar)
    (B : OmegaNode axis → Prop) (g : OmegaNode axis → QStar)
    (hbase : ∀ x, B x → base x = g x)
    (hps : ∀ p, InL p ps → ∀ x, B x → p.2 x = g x) :
    ∀ x, B x → omegaManyRegionGlue axis ps base x = g x := by
  induction ps with
  | nil => exact hbase
  | cons p ps ih =>
    intro x hx
    change omegaRegionGlue axis p.1 p.2 (omegaManyRegionGlue axis ps base) x = g x
    apply omegaRegionGlue_trace axis p.1 B g p.2 (omegaManyRegionGlue axis ps base)
    · exact hps p (Or.inl rfl)
    · exact ih (fun q hq => hps q (Or.inr hq))
    · exact hx

theorem omegaManyRegion_cross (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (U T : OmegaNode axis → QStar) :
    omegaFiniteCrossEnergy axis (omegaManyRegionEdges axis ps) U T =
      sumL ps (fun p => omegaFiniteCrossEnergy axis p.1 U T) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change omegaFiniteCrossEnergy axis (appL p.1 (omegaManyRegionEdges axis ps)) U T = _
    rw [omegaFiniteCrossEnergy_appL, ih]
    rfl

theorem omegaManyRegionGlue_cross (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (base T : OmegaNode axis → QStar)
    (compat : OmegaManyRegionCompatible axis ps) :
    omegaFiniteCrossEnergy axis (omegaManyRegionEdges axis ps)
      (omegaManyRegionGlue axis ps base) T =
      sumL ps (fun p => omegaFiniteCrossEnergy axis p.1 p.2 T) := by
  rw [omegaManyRegion_cross]
  apply sumL_congr
  intro p hp
  exact omegaFiniteCrossEnergy_endpoints_congr_left axis p.1 _ p.2 T
    (omegaManyRegionGlue_endpoint axis ps base compat p hp)

theorem omegaManyRegionGlue_least_iff_balance (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (base : OmegaNode axis → QStar)
    (B : OmegaNode axis → Prop) (g : OmegaNode axis → QStar)
    (hbase : ∀ x, B x → base x = g x)
    (hps : ∀ p, InL p ps → ∀ x, B x → p.2 x = g x)
    (compat : OmegaManyRegionCompatible axis ps) :
    omegaFiniteDirichletLeast axis (omegaManyRegionEdges axis ps) B g
      (omegaManyRegionGlue axis ps base) ↔
    ∀ T : OmegaNode axis → QStar, (∀ x, B x → T x = 𝟘) →
      sumL ps (fun p => omegaFiniteCrossEnergy axis p.1 p.2 T) = 𝟘 := by
  constructor
  · intro least T hT
    have hh := omegaFiniteDirichletLeast_orthogonal axis (omegaManyRegionEdges axis ps)
      B g (omegaManyRegionGlue axis ps base) T least hT
    rw [omegaManyRegionGlue_cross axis ps base T compat] at hh
    exact hh
  · intro balance
    apply omegaFiniteDirichletLeast_of_orthogonal axis (omegaManyRegionEdges axis ps)
      B g (omegaManyRegionGlue axis ps base)
      (omegaManyRegionGlue_trace axis ps base B g hbase hps)
    intro T hT
    rw [omegaManyRegionGlue_cross axis ps base T compat]
    exact balance T hT


theorem omegaManyRegion_energy (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (U : OmegaNode axis → QStar) :
    omegaEnergyOn axis U (omegaManyRegionEdges axis ps) =
      sumL ps (fun p => omegaEnergyOn axis U p.1) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change omegaEnergyOn axis U (appL p.1 (omegaManyRegionEdges axis ps)) = _
    rw [omegaEnergyOn_appL, ih]
    rfl

theorem omegaManyRegionGlue_energy (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (base : OmegaNode axis → QStar)
    (compat : OmegaManyRegionCompatible axis ps) :
    omegaEnergyOn axis (omegaManyRegionGlue axis ps base) (omegaManyRegionEdges axis ps) =
      sumL ps (fun p => omegaEnergyOn axis p.2 p.1) := by
  rw [omegaManyRegion_energy]
  apply sumL_congr
  intro p hp
  apply omegaEnergyOn_endpoints_congr
  intro e he
  exact ⟨omegaManyRegionGlue_endpoint axis ps base compat p hp
      e.1 (omegaRegionEndpoints_left axis p.1 e he),
    omegaManyRegionGlue_endpoint axis ps base compat p hp
      (omegaStep axis e.1 e.2) (omegaRegionEndpoints_right axis p.1 e he)⟩

def OmegaManyRegionEdgeDisjoint (axis : TreeN) : List (OmegaFiniteRegion axis) → Prop
  | [] => True
  | p :: ps => NodupL p.1 ∧
      (∀ e, InL e p.1 → InL e (omegaManyRegionEdges axis ps) → False) ∧
      OmegaManyRegionEdgeDisjoint axis ps

theorem omegaManyRegionEdges_nodup (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (h : OmegaManyRegionEdgeDisjoint axis ps) :
    NodupL (omegaManyRegionEdges axis ps) := by
  induction ps with
  | nil => exact True.intro
  | cons p ps ih =>
    exact nodup_appL_of_disj p.1 (omegaManyRegionEdges axis ps) h.1 (ih h.2.2) h.2.1

theorem omegaManyRegionGlue_energyBound (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (base : OmegaNode axis → QStar)
    (compat : OmegaManyRegionCompatible axis ps)
    (disjoint : OmegaManyRegionEdgeDisjoint axis ps) (E : QStar)
    (hbound : omegaEnergyBound axis (omegaManyRegionGlue axis ps base) E) :
    sumL ps (fun p => omegaEnergyOn axis p.2 p.1) ≤ E := by
  rw [← omegaManyRegionGlue_energy axis ps base compat]
  exact hbound (omegaManyRegionEdges axis ps) (omegaManyRegionEdges_nodup axis ps disjoint)

def omegaManyRegionEndpoints (axis : TreeN) : List (OmegaFiniteRegion axis) → List (OmegaNode axis)
  | [] => []
  | p :: ps => appL (omegaRegionEndpoints axis p.1) (omegaManyRegionEndpoints axis ps)

def omegaManyRegionInterfaceB (axis : TreeN) : List (OmegaFiniteRegion axis) → OmegaNode axis → Bool
  | [], _ => false
  | p :: ps, x =>
      if memB x (omegaRegionEndpoints axis p.1) then
        if memB x (omegaManyRegionEndpoints axis ps) then true
        else omegaManyRegionInterfaceB axis ps x
      else omegaManyRegionInterfaceB axis ps x

theorem omegaManyRegionEndpoints_member (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (p : OmegaFiniteRegion axis) (hp : InL p ps)
    (x : OmegaNode axis) (hx : InL x (omegaRegionEndpoints axis p.1)) :
    InL x (omegaManyRegionEndpoints axis ps) := by
  induction ps with
  | nil => exact False.elim hp
  | cons q qs ih =>
    cases hp with
    | inl h =>
      subst p
      exact inL_appL_left _ hx
    | inr h => exact inL_appL_right _ (ih h)

theorem omegaManyRegionInterface_cons_iff (axis : TreeN)
    (p : OmegaFiniteRegion axis) (ps : List (OmegaFiniteRegion axis)) (x : OmegaNode axis) :
    omegaManyRegionInterfaceB axis (p :: ps) x = true ↔
      (InL x (omegaRegionEndpoints axis p.1) ∧ InL x (omegaManyRegionEndpoints axis ps)) ∨
        omegaManyRegionInterfaceB axis ps x = true := by
  change (if memB x (omegaRegionEndpoints axis p.1) then
    if memB x (omegaManyRegionEndpoints axis ps) then true
    else omegaManyRegionInterfaceB axis ps x
    else omegaManyRegionInterfaceB axis ps x) = true ↔ _
  cases hp : memB x (omegaRegionEndpoints axis p.1) with
  | false =>
    have hn : ¬ InL x (omegaRegionEndpoints axis p.1) := by
      intro h
      have ht := memB_true h
      rw [hp] at ht
      cases ht
    change omegaManyRegionInterfaceB axis ps x = true ↔ _
    constructor
    · intro h
      exact Or.inr h
    · intro h
      cases h with
      | inl h => exact False.elim (hn h.1)
      | inr h => exact h
  | true =>
    have hpx : InL x (omegaRegionEndpoints axis p.1) := (memB_iff _ _).mp hp
    cases ht : memB x (omegaManyRegionEndpoints axis ps) with
    | false =>
      have hn : ¬ InL x (omegaManyRegionEndpoints axis ps) := by
        intro h
        have hh := memB_true h
        rw [ht] at hh
        cases hh
      change omegaManyRegionInterfaceB axis ps x = true ↔ _
      constructor
      · intro h
        exact Or.inr h
      · intro h
        cases h with
        | inl h => exact False.elim (hn h.2)
        | inr h => exact h
    | true =>
      have htx : InL x (omegaManyRegionEndpoints axis ps) := (memB_iff _ _).mp ht
      change (true = true) ↔ _
      constructor
      · intro _
        exact Or.inl ⟨hpx, htx⟩
      · intro _
        rfl

theorem omegaManyRegionInterface_head_tail (axis : TreeN)
    (p : OmegaFiniteRegion axis) (ps : List (OmegaFiniteRegion axis))
    (q : OmegaFiniteRegion axis) (hq : InL q ps) (x : OmegaNode axis)
    (hp : InL x (omegaRegionEndpoints axis p.1))
    (hqx : InL x (omegaRegionEndpoints axis q.1)) :
    omegaManyRegionInterfaceB axis (p :: ps) x = true := by
  have ht : InL x (omegaManyRegionEndpoints axis ps) :=
    omegaManyRegionEndpoints_member axis ps q hq x hqx
  change (if memB x (omegaRegionEndpoints axis p.1) then
    if memB x (omegaManyRegionEndpoints axis ps) then true
    else omegaManyRegionInterfaceB axis ps x
    else omegaManyRegionInterfaceB axis ps x) = true
  rw [memB_true hp, memB_true ht]
  rfl

theorem omegaManyRegionInterface_tail (axis : TreeN)
    (p : OmegaFiniteRegion axis) (ps : List (OmegaFiniteRegion axis)) (x : OmegaNode axis)
    (h : omegaManyRegionInterfaceB axis ps x = true) :
    omegaManyRegionInterfaceB axis (p :: ps) x = true := by
  change (if memB x (omegaRegionEndpoints axis p.1) then
    if memB x (omegaManyRegionEndpoints axis ps) then true
    else omegaManyRegionInterfaceB axis ps x
    else omegaManyRegionInterfaceB axis ps x) = true
  split
  · split
    · rfl
    · exact h
  · exact h

def omegaManyRegionInterfaceTest (axis : TreeN) (ps : List (OmegaFiniteRegion axis))
    (T : OmegaNode axis → QStar) (x : OmegaNode axis) : QStar :=
  if omegaManyRegionInterfaceB axis ps x then T x else 𝟘

theorem omegaManyRegionGlue_least_iff_interface_balance (axis : TreeN)
    (ps : List (OmegaFiniteRegion axis)) (base : OmegaNode axis → QStar)
    (B : OmegaNode axis → Prop) (g : OmegaNode axis → QStar)
    (hbase : ∀ x, B x → base x = g x)
    (hps : ∀ p, InL p ps → ∀ x, B x → p.2 x = g x)
    (compat : OmegaManyRegionCompatible axis ps)
    (hlocal : ∀ p, InL p ps → omegaFiniteDirichletLeast axis p.1
      (fun x => B x ∨ omegaManyRegionInterfaceB axis ps x = true) p.2 p.2) :
    omegaFiniteDirichletLeast axis (omegaManyRegionEdges axis ps) B g
      (omegaManyRegionGlue axis ps base) ↔
    ∀ T : OmegaNode axis → QStar, (∀ x, B x → T x = 𝟘) →
      (∀ x, omegaManyRegionInterfaceB axis ps x = false → T x = 𝟘) →
      sumL ps (fun p => omegaFiniteCrossEnergy axis p.1 p.2 T) = 𝟘 := by
  constructor
  · intro h T hT _
    exact (omegaManyRegionGlue_least_iff_balance axis ps base B g hbase hps compat).mp h T hT
  · intro hbalance
    apply (omegaManyRegionGlue_least_iff_balance axis ps base B g hbase hps compat).mpr
    intro T hT
    let I := omegaManyRegionInterfaceTest axis ps T
    let D : OmegaNode axis → QStar := fun x => T x + -I x
    have hIb : ∀ x, B x → I x = 𝟘 := by
      intro x hx
      change (if omegaManyRegionInterfaceB axis ps x then T x else 𝟘) = 𝟘
      cases hb : omegaManyRegionInterfaceB axis ps x with
      | false => rfl
      | true => exact hT x hx
    have hIs : ∀ x, omegaManyRegionInterfaceB axis ps x = false → I x = 𝟘 := by
      intro x hx
      change (if omegaManyRegionInterfaceB axis ps x then T x else 𝟘) = 𝟘
      rw [hx]
      rfl
    have hD : ∀ x, (B x ∨ omegaManyRegionInterfaceB axis ps x = true) → D x = 𝟘 := by
      intro x hx
      cases hx with
      | inl hb =>
        change T x + -I x = 𝟘
        rw [hT x hb, hIb x hb, neg_zero, add_zero]
      | inr hi =>
        have hI : I x = T x := by
          change (if omegaManyRegionInterfaceB axis ps x then T x else 𝟘) = T x
          rw [hi]
          rfl
        change T x + -I x = 𝟘
        rw [hI, add_neg_cancel]
    have hdec : (fun x => I x + (𝟙 : QStar) * D x) = T := by
      funext x
      change I x + (𝟙 : QStar) * (T x + -I x) = T x
      rw [one_mul, add_comm (T x) (-I x), ← add_assoc, add_neg_cancel, zero_add]
    have hcross : ∀ p, InL p ps → omegaFiniteCrossEnergy axis p.1 p.2 T =
        omegaFiniteCrossEnergy axis p.1 p.2 I := by
      intro p hp
      have hz := omegaFiniteDirichletLeast_orthogonal axis p.1
        (fun x => B x ∨ omegaManyRegionInterfaceB axis ps x = true) p.2 p.2 D
        (hlocal p hp) hD
      have hh := omegaFiniteCrossEnergy_add_scaled_right axis p.1 p.2 I D 𝟙
      rw [hdec, one_mul, hz, add_zero] at hh
      exact hh
    calc
      sumL ps (fun p => omegaFiniteCrossEnergy axis p.1 p.2 T) =
          sumL ps (fun p => omegaFiniteCrossEnergy axis p.1 p.2 I) :=
        sumL_congr hcross
      _ = 𝟘 := hbalance I hIb hIs

end Rootless
end LocalStar
