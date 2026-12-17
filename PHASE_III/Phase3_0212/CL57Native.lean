import Phase3_0201.FoilR249SiblingRotations
-- CL-57 (claim 4ed688b3197043bf9351a9c862617eab): accepted candidate file candidates/CL-57/7b53f9b9ff594f3290d4c84960377933/CL57Native.lean, body verbatim; integrated as native module Phase3_0212.CL57Native.

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless

namespace CL57

abbrev N := OmegaNode TreeN.zero
abbrev H := OmegaHaarNamedEnergyCompletion
abbrev F := TreeR QStar

abbrev three : TreeN := TreeN.one
abbrev four : TreeN := TreeN.succ TreeN.one
abbrev c0 : Child (r248Arity three) := Child.first (TreeN.zero_lt_succ _)
abbrev c1 : Child (r248Arity three) :=
  Child.second (TreeN.lt_succ_of_le (TreeN.succ_le_of_lt (TreeN.zero_lt_succ _)))

abbrev a (p : N) := r249Deep p three four [c0]
abbrev b (p : N) := r249Deep p three four [c1]
abbrev q (p : N) := r249Base p three
abbrev e (p : N) := r249Eval p three [] c0
abbrev f (p : N) := r249Eval p three [] c1
abbrev E := r248CEnergy three four
abbrev C : QStar := (-inv (r249M three))*E
abbrev l (s : Bool) : F := if s then ofQ (E + -C) else ofQ (E + C)

def v (p : N) (s : Bool) : H p :=
  if s then omegaHaarCompletion_difference p (e p) (f p)
  else omegaHaarCompletion_add p (e p) (f p)

def d (p : N) (s : Bool) : H p :=
  omegaHaarCompletion_residual p (q p) (ffSiblingSum p (a p) (b p) (v p s))

def word (p : N) (x : H p) : H p := p3psWord p [a p,b p,q p] x

abbrev B := omegaHaarCompletion_pair
abbrev S := omegaHaarCompletion_scale
abbrev T := omegaRealTwo
abbrev g := omegaHaarCompletion_add

theorem existing_action (p : N) (s : Bool) :
    B p (v p s) (d p s) = 𝟘 ∧ B p (d p s) (d p s) = (l s + -(l s*l s))*B p (v p s) (v p s) ∧
    word p (v p s) = g p (S p (𝟙 + -(T*l s)) (v p s)) (S p T (d p s)) ∧
    word p (d p s) = g p (S p (-(T*(l s + -(l s*l s)))) (v p s))
      (S p (𝟙 + -(T*l s)) (d p s)) :=
  ff_r249_ternary_quaternary_shared_rotation p s

theorem word_preserves_pair (p : N) (x y : H p) :
    B p (word p x) (word p y) = B p x y := by
  simp only [word,p3psWord,List.foldl_cons,List.foldl_nil,omegaHaarCompletion_reflection_pair]

theorem word_add (p : N) (x y : H p) :
    word p (g p x y) = g p (word p x) (word p y) := by
  simp only [word,p3ps_word_existing,r181ResponseEval_add]

theorem word_scale (p : N) (r : F) (x : H p) :
    word p (S p r x) = S p r (word p x) := by
  simp only [word,p3ps_word_existing,r181ResponseEval_scale]

theorem root_cross (p : N) : B p (e p) (f p) = ofQ (-inv (r249M three)) := by
  change B p (r249Block p three [] (r249Amplitude three c0)) (r249Eval p three [] c1) = _
  exact (r249_eval_pair p three [] c1 _ (r249_amp_balanced three c0)).trans
    (congrArg ofQ (r249_amp_other three c0 c1 (Ne.symm (Child.first_ne_second _ _))))

end CL57
