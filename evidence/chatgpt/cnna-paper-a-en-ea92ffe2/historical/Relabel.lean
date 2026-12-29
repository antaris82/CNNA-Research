import Rootless_F0_A0.PrimitiveOmegaCore

/-! Claude: changing the axis label is a mere relabelling of children. Check lemma for the review, not a candidate. -/
namespace LocalStar.Rootless.IntroReview

def swapLabel (a b c : TreeN) : TreeN := if c = a then b else if c = b then a else c

theorem swap_left (a b : TreeN) : swapLabel a b a = b := ite_eq_left rfl

theorem swap_back (a b c : TreeN) : swapLabel b a (swapLabel a b c) = c := by
  unfold swapLabel
  by_cases h : c = a
  · subst h; rw [ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h]
    by_cases k : c = b
    · subst k
      rw [ite_eq_left rfl]
      by_cases e : a = c
      · exact absurd e.symm h
      · rw [ite_eq_right e, ite_eq_left rfl]
    · rw [ite_eq_right k, ite_eq_right k, ite_eq_right h]

theorem swap_off (a b c : TreeN) (h : c ≠ a) : swapLabel a b c ≠ b := by
  intro e
  have k := congrArg (swapLabel b a) e
  rw [swap_back, swap_left] at k
  exact h k

def relabel (a b : TreeN) : OmegaNode a → OmegaNode b
  | .spine z => .spine z
  | .side z c h w => .side z (swapLabel a b c) (swap_off a b c h) (w.map (swapLabel a b))

theorem relabel_step (a b : TreeN) (v : OmegaNode a) (c : TreeN) :
    relabel a b (omegaStep a v c) = omegaStep b (relabel a b v) (swapLabel a b c) := by
  cases v with
  | spine z =>
    by_cases h : c = a
    · subst h
      simp only [omegaStep, relabel, swap_left, dite_eq_left]
    · simp only [omegaStep, relabel, dite_eq_right h, dite_eq_right (swap_off a b c h), List.map]
  | side z d hd w => rfl

theorem side_congr {a : TreeN} (z : TreeZ) {c d : TreeN} (e : c = d) (hc : c ≠ a) (hd : d ≠ a)
    {w u : Word TreeN} (k : w = u) : OmegaNode.side (axis := a) z c hc w = .side z d hd u := by
  subst e; subst k; rfl

theorem map_back (a b : TreeN) (w : List TreeN) : (w.map (swapLabel a b)).map (swapLabel b a) = w := by
  induction w with
  | nil => rfl
  | cons c w ih => rw [List.map, List.map, swap_back, ih]

theorem relabel_back (a b : TreeN) (v : OmegaNode a) : relabel b a (relabel a b v) = v := by
  cases v with
  | spine z => rfl
  | side z c h w => exact side_congr z (swap_back a b c) _ _ (map_back a b w)

end LocalStar.Rootless.IntroReview
#print axioms LocalStar.Rootless.IntroReview.relabel_step
#print axioms LocalStar.Rootless.IntroReview.relabel_back
