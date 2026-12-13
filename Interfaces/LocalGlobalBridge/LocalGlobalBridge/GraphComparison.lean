import Rootless_Global.G0kFiniteOmegaSlices
import LocalStar.ThreeBlockAssembly

namespace LocalGlobalBridge

universe u v

structure ForwardGraphMap (L : Type u) (G : Type v)
    (localEdge : L → L → Prop) (globalEdge : G → G → Prop) where
  toGlobal : L → G
  preserves : ∀ {x y : L}, localEdge x y → globalEdge (toGlobal x) (toGlobal y)

structure ReversibleGraphMap (L : Type u) (G : Type v)
    (localEdge : L → L → Prop) (globalEdge : G → G → Prop) where
  toGlobal : L → G
  toLocal : G → L
  preservesGlobal : ∀ {x y : L}, localEdge x y → globalEdge (toGlobal x) (toGlobal y)
  preservesLocal : ∀ {x y : G}, globalEdge x y → localEdge (toLocal x) (toLocal y)
  leftInverse : ∀ x : L, toLocal (toGlobal x) = x
  rightInverse : ∀ y : G, toGlobal (toLocal y) = y

variable {L : Type u} {G : Type v}
variable {localEdge : L → L → Prop} {globalEdge : G → G → Prop}

theorem reversible_injective
    (c : ReversibleGraphMap L G localEdge globalEdge) :
    Function.Injective c.toGlobal := by
  intro x y h
  have hh := congrArg c.toLocal h
  rw [c.leftInverse x, c.leftInverse y] at hh
  exact hh

theorem reversible_surjective
    (c : ReversibleGraphMap L G localEdge globalEdge) :
    Function.Surjective c.toGlobal := by
  intro y
  exact ⟨c.toLocal y, c.rightInverse y⟩

theorem reversible_edge_iff
    (c : ReversibleGraphMap L G localEdge globalEdge) (x y : L) :
    localEdge x y ↔ globalEdge (c.toGlobal x) (c.toGlobal y) := by
  constructor
  · exact fun h => c.preservesGlobal h
  · intro h
    have hh := c.preservesLocal h
    rw [c.leftInverse x, c.leftInverse y] at hh
    exact hh

def ResponseCompatible
    (c : ReversibleGraphMap L G localEdge globalEdge)
    {R S : Type} (localResponse : L → R)
    (globalResponse : G → S) (transfer : R → S) : Prop :=
  ∀ x : L, transfer (localResponse x) = globalResponse (c.toGlobal x)

theorem response_from_local
    (c : ReversibleGraphMap L G localEdge globalEdge)
    {R S : Type} (localResponse : L → R)
    (globalResponse : G → S) (transfer : R → S)
    (h : ResponseCompatible c localResponse globalResponse transfer)
    (y : G) :
    globalResponse y = transfer (localResponse (c.toLocal y)) := by
  have hh := h (c.toLocal y)
  rw [c.rightInverse y] at hh
  exact hh.symm

end LocalGlobalBridge
