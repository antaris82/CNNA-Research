import ConsolidatedR75.TraceSeparation
import Rootless_Global.G556HaarCompletionProjectionGeometry
import Rootless_Global.G707HaarDirectedResponseConvergence

open CSR CRing TField TOField ListOps TreeR

namespace LocalStar
namespace Rootless

open Energy

-- The actual partial order on OmegaHaarAnchorIndex, not an assumed total order.
-- These fibers are projected global classes, not arbitrary elements of local G425.
def r75D_projectionFiber (p : OmegaNode TreeN.zero) (a : OmegaHaarAnchorIndex) : Type :=
  {A : OmegaHaarNamedEnergyCompletion p // omegaHaarCompletion_reminimize p a A = A}

-- Restriction along comparable anchors uses the existing global projection.
def r75D_projectionRestrict (p : OmegaNode TreeN.zero)
    (a d : OmegaHaarAnchorIndex) (_h : OmegaHaarAnchorLE a d)
    (x : r75D_projectionFiber p d) : r75D_projectionFiber p a :=
  ⟨omegaHaarCompletion_reminimize p a x.val,
   omegaHaarCompletion_reminimize_idem p a x.val⟩

theorem r75D_projectionRestrict_self (p : OmegaNode TreeN.zero)
    (a : OmegaHaarAnchorIndex) (x : r75D_projectionFiber p a) :
    r75D_projectionRestrict p a a (omegaHaarAnchorLE_refl a) x = x := by
  apply Subtype.ext
  exact x.property

theorem r75D_projectionRestrict_comp (p : OmegaNode TreeN.zero)
    (a d s : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (g : OmegaHaarAnchorLE d s) (x : r75D_projectionFiber p s) :
    r75D_projectionRestrict p a d h (r75D_projectionRestrict p d s g x) =
      r75D_projectionRestrict p a s (omegaHaarAnchorLE_trans a d s h g) x := by
  apply Subtype.ext
  exact omegaHaarCompletion_reminimize_nested_down p a d h x.val

-- Global-to-level maps are defined without any representative selection.
def r75D_globalProjection (p : OmegaNode TreeN.zero) (A : OmegaHaarNamedEnergyCompletion p)
    (a : OmegaHaarAnchorIndex) : r75D_projectionFiber p a :=
  ⟨omegaHaarCompletion_reminimize p a A,
   omegaHaarCompletion_reminimize_idem p a A⟩

theorem r75D_globalProjection_compatible (p : OmegaNode TreeN.zero)
    (A : OmegaHaarNamedEnergyCompletion p) (a d : OmegaHaarAnchorIndex)
    (h : OmegaHaarAnchorLE a d) :
    r75D_projectionRestrict p a d h (r75D_globalProjection p A d) =
      r75D_globalProjection p A a := by
  apply Subtype.ext
  exact omegaHaarCompletion_reminimize_nested_down p a d h A

structure R75ProjectionLimit (p : OmegaNode TreeN.zero) where
  components : ∀ a : OmegaHaarAnchorIndex, r75D_projectionFiber p a
  compatible : ∀ (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d),
    r75D_projectionRestrict p a d h (components d) = components a

def r75D_globalToProjective (p : OmegaNode TreeN.zero)
    (A : OmegaHaarNamedEnergyCompletion p) : R75ProjectionLimit p where
  components := r75D_globalProjection p A
  compatible := r75D_globalProjection_compatible p A

theorem r75D_globalToProjective_injective (p : OmegaNode TreeN.zero) :
    Function.Injective (r75D_globalToProjective p) := by
  intro A B h
  apply r75C_eq_of_all_projections_eq p A B
  intro a
  exact congrArg (fun X : R75ProjectionLimit p => (X.components a).val) h

-- A trace at a larger comparable anchor determines a smaller projected value.
theorem r75D_trace_large_determines_small_projection (p : OmegaNode TreeN.zero)
    (a d : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE a d)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (ht : r73HaarLocalTrace p d A = r73HaarLocalTrace p d B) :
    omegaHaarCompletion_reminimize p a A = omegaHaarCompletion_reminimize p a B := by
  have hd := r74_trace_eq_implies_projection_eq p d A B ht
  have hs := congrArg (omegaHaarCompletion_reminimize p a) hd
  rw [omegaHaarCompletion_reminimize_nested_down p a d h A,
      omegaHaarCompletion_reminimize_nested_down p a d h B] at hs
  exact hs

-- Cofinality is explicitly assumed, not inferred from an arbitrary family.
theorem r75D_cofinal_traces_separate (p : OmegaNode TreeN.zero)
    (selected : OmegaHaarAnchorIndex → Prop)
    (cofinal : ∀ a : OmegaHaarAnchorIndex,
      ∃ d : OmegaHaarAnchorIndex, selected d ∧ OmegaHaarAnchorLE a d)
    (A B : OmegaHaarNamedEnergyCompletion p)
    (h : ∀ d : OmegaHaarAnchorIndex, selected d →
      r73HaarLocalTrace p d A = r73HaarLocalTrace p d B) : A = B := by
  apply r75C_eq_of_all_projections_eq p A B
  intro a
  obtain ⟨d, hd, had⟩ := cofinal a
  exact r75D_trace_large_determines_small_projection p a d had A B (h d hd)

/-! ## R76C – Bild der kanonischen Abbildung Ψ_p: notwendige Bedingungen und stationärer Fall -/

-- Energie-Cauchy-Modulus einer kompatiblen Familie (gerichtet über die partielle Stufenordnung).
def R76EnergyModulated (p : OmegaNode TreeN.zero) (x : R75ProjectionLimit p) : Prop :=
  ∀ k : TreeN, ∃ a : OmegaHaarAnchorIndex, ∀ d s : OmegaHaarAnchorIndex,
    OmegaHaarAnchorLE a d → OmegaHaarAnchorLE d s →
      omegaHaarCompletion_energy p
        (omegaHaarCompletion_difference p (x.components s).val (x.components d).val)
        ≤ TreeR.ofQ (eps (K := QStar) k)

-- Gleichmäßige Energieschranke einer kompatiblen Familie.
def R76EnergyBounded (p : OmegaNode TreeN.zero) (x : R75ProjectionLimit p) (M : TreeR QStar) : Prop :=
  ∀ a : OmegaHaarAnchorIndex, omegaHaarCompletion_energy p (x.components a).val ≤ M

-- Zwischen vergleichbaren Stufen ist der Abstand der Projektionen durch die Restenergie beschränkt.
theorem r76C_projection_gap_le_residual (p : OmegaNode TreeN.zero)
    (d s : OmegaHaarAnchorIndex) (h : OmegaHaarAnchorLE d s)
    (A : OmegaHaarNamedEnergyCompletion p) :
    omegaHaarCompletion_energy p
      (omegaHaarCompletion_difference p (omegaHaarCompletion_reminimize p s A)
        (omegaHaarCompletion_reminimize p d A))
      ≤ omegaHaarCompletion_energy p (omegaHaarCompletion_residual p d A) := by
  have hup := omegaHaarCompletion_reminimize_nested_up p d s h A
  rw [← hup]
  exact omegaHaarCompletion_reminimize_nonexpansive p s A (omegaHaarCompletion_reminimize p d A)

-- Notwendig 1: Jede Familie im Bild von Ψ_p besitzt einen Energie-Cauchy-Modulus.
theorem r76C_image_energyModulated (p : OmegaNode TreeN.zero)
    (A : OmegaHaarNamedEnergyCompletion p) :
    R76EnergyModulated p (r75D_globalToProjective p A) := by
  intro k
  obtain ⟨a, ha⟩ := r185Directed_response_energy p A k
  refine ⟨a, fun d s had hds => ?_⟩
  exact TreeR.le_trans (r76C_projection_gap_le_residual p d s hds A) (ha d had)

-- Notwendig 2: Jede Familie im Bild von Ψ_p ist gleichmäßig durch die Energie des Urbilds beschränkt.
theorem r76C_image_energyBounded (p : OmegaNode TreeN.zero)
    (A : OmegaHaarNamedEnergyCompletion p) :
    R76EnergyBounded p (r75D_globalToProjective p A) (omegaHaarCompletion_energy p A) := by
  intro a
  exact omegaHaarCompletion_reminimize_energy_le p a A

theorem r76C_projectionLimit_ext (p : OmegaNode TreeN.zero) (x y : R75ProjectionLimit p)
    (h : ∀ a, (x.components a).val = (y.components a).val) : x = y := by
  cases x with
  | mk cx hx =>
    cases y with
    | mk cy hy =>
      have hc : cx = cy := funext (fun a => Subtype.ext (h a))
      subst hc
      rfl

-- Hinreichend (Spezialfall): Eine ab einer Stufe stationäre kompatible Familie liegt im Bild von Ψ_p.
theorem r76C_stationary_in_image (p : OmegaNode TreeN.zero) (x : R75ProjectionLimit p)
    (d0 : OmegaHaarAnchorIndex)
    (hst : ∀ s, OmegaHaarAnchorLE d0 s → (x.components s).val = (x.components d0).val) :
    r75D_globalToProjective p (x.components d0).val = x := by
  apply r76C_projectionLimit_ext
  intro a
  obtain ⟨s, has, hds⟩ := omegaHaarAnchorLE_common a d0
  have hc := congrArg Subtype.val (x.compatible a s has)
  change omegaHaarCompletion_reminimize p a (x.components s).val = (x.components a).val at hc
  change omegaHaarCompletion_reminimize p a (x.components d0).val = (x.components a).val
  rw [← hst s hds]
  exact hc

-- Charakterisierung des stationären Teils des Bildes: genau die Klassen, die auf einer Stufe fixiert sind.
theorem r76C_stationary_iff_fixed (p : OmegaNode TreeN.zero)
    (A : OmegaHaarNamedEnergyCompletion p) (d0 : OmegaHaarAnchorIndex) :
    (∀ s, OmegaHaarAnchorLE d0 s →
      ((r75D_globalToProjective p A).components s).val =
        ((r75D_globalToProjective p A).components d0).val)
    ↔ omegaHaarCompletion_reminimize p d0 A = A := by
  constructor
  · intro hst
    apply r75C_eq_of_all_projections_eq p
    intro a
    obtain ⟨s, has, hds⟩ := omegaHaarAnchorLE_common a d0
    have h1 := hst s hds
    change omegaHaarCompletion_reminimize p s A = omegaHaarCompletion_reminimize p d0 A at h1
    rw [← omegaHaarCompletion_reminimize_nested_down p a s has A, h1]
  · intro hfix s hds
    change omegaHaarCompletion_reminimize p s A = omegaHaarCompletion_reminimize p d0 A
    have hu := omegaHaarCompletion_reminimize_nested_up p d0 s hds A
    rw [hfix] at hu
    rw [hu, hfix]

#print axioms LocalStar.Rootless.r75D_cofinal_traces_separate
#print axioms LocalStar.Rootless.r76C_projection_gap_le_residual
#print axioms LocalStar.Rootless.r76C_image_energyModulated
#print axioms LocalStar.Rootless.r76C_image_energyBounded
#print axioms LocalStar.Rootless.r76C_projectionLimit_ext
#print axioms LocalStar.Rootless.r76C_stationary_in_image
#print axioms LocalStar.Rootless.r76C_stationary_iff_fixed

end Rootless
end LocalStar
