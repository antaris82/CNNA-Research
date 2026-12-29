import Rootless_Ends.H1e7eDirectionalEndInjection
import Rootless_Global.G0kFiniteOmegaSlices
import Rootless_Global.G0dPrimitiveTranslation
import Rootless_Global.G0j20IntrinsicDtNMatrixAction

/-! Claude: small check lemmas for the review of the Omega introduction. Not a candidate. -/
open CSR CRing TField TOField ListOps
namespace LocalStar.Rootless.IntroReview

variable {a b : TreeN}

theorem keeps_label (f : OmegaNode a → OmegaNode b)
    (h : ∀ v c, f (omegaStep a v c) = omegaStep b (f v) c) (v : OmegaNode a) :
    omegaIncoming b (f v) = omegaIncoming a v ∧ omegaParent b (f v) = f (omegaParent a v) := by
  have e := h (omegaParent a v) (omegaIncoming a v)
  rw [omegaStep_parent] at e
  exact ⟨by rw [e, omegaIncoming_step], by rw [e, omegaParent_step]⟩

theorem spine_not_side (f : OmegaNode a → OmegaNode b)
    (h : ∀ v c, f (omegaStep a v c) = omegaStep b (f v) c) (hab : a = b)
    (t : TreeZ) (c : TreeN) (hc : c ≠ b) (w : Word TreeN) :
    ∀ z, f (.spine z) ≠ .side t c hc w := by
  induction w with
  | nil =>
    intro z e
    have k := (keeps_label f h (.spine z)).1
    rw [e] at k
    exact hc (k.trans hab)
  | cons d w ih =>
    intro z e
    have k := (keeps_label f h (.spine z)).2
    rw [e] at k
    exact ih _ k.symm

/-- Different axis labels give trees that are not isomorphic as child-labelled trees. -/
theorem axis_label_visible (hab : a ≠ b) (f : OmegaNode a → OmegaNode b) :
    ¬ ∀ v c, f (omegaStep a v c) = omegaStep b (f v) c := by
  intro h
  have key : ∀ v : OmegaNode b, ∀ z, f (.spine z) ≠ v := by
    intro v
    cases v with
    | spine t =>
      intro z e
      have k := (keeps_label f h (.spine z)).1
      rw [e] at k
      exact hab k.symm
    | side t c hc w =>
      induction w with
      | nil =>
        intro z e
        have k := (keeps_label f h (.spine z)).2
        rw [e] at k
        have m := (keeps_label f h (omegaParent a (.spine z))).1
        rw [← k] at m
        exact hab m.symm
      | cons d w ih =>
        intro z e
        have k := (keeps_label f h (.spine z)).2
        rw [e] at k
        exact ih _ k.symm
  exact key (f (.spine TreeZ.zeroZ)) _ rfl

/-- A label-preserving self-map sends the axis to the axis: labelled Omega is not vertex-homogeneous. -/
theorem labelled_axis_fixed (f : OmegaNode a → OmegaNode a)
    (h : ∀ v c, f (omegaStep a v c) = omegaStep a (f v) c) (z : TreeZ) :
    ∃ t, f (.spine z) = .spine t := by
  cases e : f (.spine z) with
  | spine t => exact ⟨t, rfl⟩
  | side t c hc w => exact absurd e (spine_not_side f h rfl t c hc w z)

/-- Every positive arity slice contains the whole axis. -/
theorem slice_has_axis (hb : TreeN.PathLT TreeN.zero b) (z : TreeZ) :
    ∃ u : Node b (zeroAxis hb), omegaNode (zeroAxis hb) u = .spine z := ⟨.spine z, rfl⟩

theorem height_onto (z : TreeZ) : ∃ v : OmegaNode a, omegaHeight a v = z := ⟨.spine z, rfl⟩

end LocalStar.Rootless.IntroReview
#print axioms LocalStar.Rootless.IntroReview.axis_label_visible
#print axioms LocalStar.Rootless.IntroReview.labelled_axis_fixed
