import Phase3_0120.ParallelLayers
import Phase3_0002.Approximation
import Phase3_0053.FiniteDensity
import Rootless_Global.G548HaarCompletionDiagonal

open CSR CRing TField TOField ListOps TreeR
namespace LocalStar.Rootless
open Energy FTree Ground

section
variable (g : OmegaNode TreeN.zero)
local notation "H" => OmegaHaarNamedEnergyCompletion g
local notation "B" => omegaHaarCompletion_pair g
local notation "P" => omegaHaarCompletion_reminimize g
local notation "A" => omegaHaarCompletion_add g
local notation "Z" => omegaHaarCompletion_zero g
local notation "D" => omegaHaarCompletion_difference g

def p3dsLayerSum : List OmegaHaarAnchorIndex → H → H
  | [], _ => Z
  | a::w, x => A (P a x) (p3dsLayerSum w x)

def p3dsLayerDisjoint : List OmegaHaarAnchorIndex → Prop
  | [] => True
  | a::w => (∀ b, InL b w → R251EdgeDisjoint a b) ∧ p3dsLayerDisjoint w

theorem p3ds_layer_selfAdjoint (w : List OmegaHaarAnchorIndex) : R165SelfAdjoint g (p3dsLayerSum g w) := by
  intro x y
  induction w with
  | nil => exact (omegaHaarCompletion_pair_zero_left g y).trans (omegaHaarCompletion_pair_zero_right g x).symm
  | cons a w ih =>
    change B (A (P a x) (p3dsLayerSum g w x)) y = B x (A (P a y) (p3dsLayerSum g w y))
    rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_add_right,omegaHaarCompletion_reminimize_selfAdjoint,ih]

theorem p3ds_layer_zero_of (w : List OmegaHaarAnchorIndex) (x : H)
    (hz : ∀ a, InL a w → P a x = Z) : p3dsLayerSum g w x = Z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change A (P a x) (p3dsLayerSum g w x) = Z
    rw [hz a (Or.inl rfl),ih (fun b hb => hz b (Or.inr hb)),omegaHaarCompletion_zero_add]

theorem p3ds_layer_head_zero (a : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (hd : ∀ b, InL b w → R251EdgeDisjoint a b) (x : H) : p3dsLayerSum g w (P a x) = Z := by
  apply p3ds_layer_zero_of
  intro b hb
  exact omegaHaarCompletion_reminimize_disjoint_zero g b a x (fun e => (hd b hb e).symm)

theorem p3ds_head_layer_zero (a : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
    (hd : ∀ b, InL b w → R251EdgeDisjoint a b) (x : H) : P a (p3dsLayerSum g w x) = Z := by
  apply omegaHaarCompletion_pair_ext g
  intro y
  rw [← omegaHaarCompletion_reminimize_selfAdjoint g a y _,← p3ds_layer_selfAdjoint g w (P a y) x,
    p3ds_layer_head_zero g a w hd y,omegaHaarCompletion_pair_zero_left,omegaHaarCompletion_pair_zero_right]

theorem p3ds_layer_add (w : List OmegaHaarAnchorIndex) (x y : H) :
    p3dsLayerSum g w (A x y) = A (p3dsLayerSum g w x) (p3dsLayerSum g w y) := by
  apply omegaHaarCompletion_pair_ext g
  intro t
  rw [← p3ds_layer_selfAdjoint g w t _,omegaHaarCompletion_pair_add_right,
    omegaHaarCompletion_pair_add_right,p3ds_layer_selfAdjoint g w t x,p3ds_layer_selfAdjoint g w t y]

theorem p3ds_layer_idem (w : List OmegaHaarAnchorIndex) (hw : p3dsLayerDisjoint w) (x : H) :
    p3dsLayerSum g w (p3dsLayerSum g w x) = p3dsLayerSum g w x := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ht : (∀ b, InL b w → R251EdgeDisjoint a b) ∧ p3dsLayerDisjoint w := hw
    change A (P a (A (P a x) (p3dsLayerSum g w x))) (p3dsLayerSum g w (A (P a x) (p3dsLayerSum g w x))) = _
    rw [omegaHaarCompletion_reminimize_add,omegaHaarCompletion_reminimize_idem,
      p3ds_head_layer_zero g a w ht.1 x,p3ds_layer_add,p3ds_layer_head_zero g a w ht.1 x,
      ih ht.2,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add] <;> rfl

theorem p3ds_layer_dist_contract (w : List OmegaHaarAnchorIndex) (hw : p3dsLayerDisjoint w) (x y : H) :
    r73HaarSqDist g (p3dsLayerSum g w x) (p3dsLayerSum g w y) ≤ r73HaarSqDist g x y := by
  unfold r73HaarSqDist
  rw [← r165SelfAdjoint_difference g _ (p3ds_layer_selfAdjoint g w) x y]
  exact p3b_projection_contraction g _ (p3ds_layer_selfAdjoint g w) (p3ds_layer_idem g w hw) _

theorem p3ds_layer_edge_zero (w : List OmegaHaarAnchorIndex) (e : OmegaOrientedEdge TreeN.zero)
    (he : ∀ a, InL a w → ∀ n, ¬ InL e (omegaSectorEdgeCut TreeN.zero a.root (r248Arity a.b) n)) :
    p3dsLayerSum g w (r163EdgeUnit g e) = Z :=
  p3ds_layer_zero_of g w _ (fun a ha => p3dr_omitted_edge_unit g a e (he a ha))

def p3dsLayerName (input : OmegaHaarNamedEnergyCauchy g) : List OmegaHaarAnchorIndex → OmegaHaarNamedEnergyCauchy g
  | [] => omegaHaarNamedStage_constant g (omegaHaarFiniteNamedStage ⟨g,TreeN.zero⟩ FinPot.zero
      (omegaHaarFiniteBalanced_zero (TreeN.succ (TreeN.succ TreeN.zero))))
  | a::w => omegaHaarNamedSum g (omegaHaarNamedStage_constant g (omegaHaarNamedReminimize g a input)) (p3dsLayerName input w)

private theorem p3ds_sector_name (input : OmegaHaarNamedEnergyCauchy g) (a : OmegaHaarAnchorIndex) :
    omegaHaarNamedEnergy_class g (omegaHaarNamedStage_constant g (omegaHaarNamedReminimize g a input)) =
      P a (omegaHaarNamedEnergy_class g input) := by
  change omegaHaarCompletion_includeNamed g (omegaHaarNamedReminimize g a input) = _
  apply omegaHaarNamedEnergyCompletion_pinned_injective g
  rw [omegaHaarCompletion_includeNamed_pinned,omegaHaarCompletion_reminimize_pinned] <;> rfl

theorem p3ds_layer_name_class (input : OmegaHaarNamedEnergyCauchy g) (w : List OmegaHaarAnchorIndex) :
    omegaHaarNamedEnergy_class g (p3dsLayerName g input w) = p3dsLayerSum g w (omegaHaarNamedEnergy_class g input) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change A (omegaHaarNamedEnergy_class g (omegaHaarNamedStage_constant g (omegaHaarNamedReminimize g a input)))
      (omegaHaarNamedEnergy_class g (p3dsLayerName g input w)) = _
    rw [p3ds_sector_name g input a,ih] <;> rfl

theorem p3ds_layer_named_limit (input : OmegaHaarNamedEnergyCauchy g) (cuts : TreeN → List OmegaHaarAnchorIndex)
    (mu : TreeN → TreeN)
    (h : ∀ k n m, TreeN.PathLE (mu k) n → TreeN.PathLE (mu k) m →
      r73HaarSqDist g (p3dsLayerSum g (cuts n) (omegaHaarNamedEnergy_class g input))
        (p3dsLayerSum g (cuts m) (omegaHaarNamedEnergy_class g input)) ≤ TreeR.ofQ (eps (K := QStar) k)) :
    ∃ L : H, OmegaHaarCompletionConverges g (fun n => p3dsLayerSum g (cuts n) (omegaHaarNamedEnergy_class g input)) L := by
  exact omegaHaarCompletion_complete_of_named g _ mu ((r73_haarCauchy_iff_sqDist g _ mu).mpr h)
    (fun n => p3dsLayerName g input (cuts n)) (fun n => p3ds_layer_name_class g input (cuts n))

end
end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3dsLayerSum
#print axioms LocalStar.Rootless.p3dsLayerDisjoint
#print axioms LocalStar.Rootless.p3ds_layer_selfAdjoint
#print axioms LocalStar.Rootless.p3ds_layer_zero_of
#print axioms LocalStar.Rootless.p3ds_layer_head_zero
#print axioms LocalStar.Rootless.p3ds_head_layer_zero
#print axioms LocalStar.Rootless.p3ds_layer_add
#print axioms LocalStar.Rootless.p3ds_layer_idem
#print axioms LocalStar.Rootless.p3ds_layer_dist_contract
#print axioms LocalStar.Rootless.p3ds_layer_edge_zero
#print axioms LocalStar.Rootless.p3dsLayerName
#print axioms LocalStar.Rootless.p3ds_layer_name_class
#print axioms LocalStar.Rootless.p3ds_layer_named_limit
