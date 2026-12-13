import RESEARCH_R237_GENESIS_DYNAMICS.R237_Translation

/-!
Host test (Claude) for the EdgeBranching review: the existing spine translation and the
child-edge map commute on edges, and BOTH raise the source height by exactly one step.
Edge-level kernel core of two analytic statements:
  [U, S_c] = 0, and U and S_c are both of degree +1 for the height grading.
The pair (omegaStep zero e.1 e.2, c) is definitionally p3emChildEdge c e of EdgeBranching.lean.
Reuses omegaTranslate_step and omegaHeight_step only.
-/

namespace LocalStar.Rootless

theorem p3emHost_translate_child (t : TreeZ) (c : TreeN) (e : OmegaOrientedEdge TreeN.zero) :
    r237TranslateEdge t (omegaStep TreeN.zero e.1 e.2, c) =
      (omegaStep TreeN.zero (r237TranslateEdge t e).1 (r237TranslateEdge t e).2, c) :=
  Prod.ext (omegaTranslate_step TreeN.zero t e.1 e.2) rfl

theorem p3emHost_height_translate (t : TreeZ) (v : OmegaNode TreeN.zero) :
    omegaHeight TreeN.zero (omegaTranslate TreeN.zero t v) = omegaHeight TreeN.zero v + t := by
  cases v with
  | spine z => rfl
  | side z c hc w =>
    change (z + t) + TreeZ.ofN (TreeN.succ (Word.depth w)) =
      (z + TreeZ.ofN (TreeN.succ (Word.depth w))) + t
    rw [TreeZ.add_assoc', TreeZ.add_comm' t, ← TreeZ.add_assoc']

theorem p3emHost_child_degree (e : OmegaOrientedEdge TreeN.zero) :
    omegaHeight TreeN.zero (omegaStep TreeN.zero e.1 e.2) =
      omegaHeight TreeN.zero e.1 + TreeZ.oneZ :=
  omegaHeight_step TreeN.zero e.1 e.2

theorem p3emHost_translate_degree (e : OmegaOrientedEdge TreeN.zero) :
    omegaHeight TreeN.zero (r237TranslateEdge TreeZ.oneZ e).1 =
      omegaHeight TreeN.zero e.1 + TreeZ.oneZ :=
  p3emHost_height_translate TreeZ.oneZ e.1

end LocalStar.Rootless

#print axioms LocalStar.Rootless.p3emHost_translate_child
#print axioms LocalStar.Rootless.p3emHost_height_translate
#print axioms LocalStar.Rootless.p3emHost_child_degree
#print axioms LocalStar.Rootless.p3emHost_translate_degree
