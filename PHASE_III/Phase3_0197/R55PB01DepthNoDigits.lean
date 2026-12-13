import TreeNumbers.DepthQuotient
import PrimitiveTree.FiniteChild

open TreeN Word DepthQuotient

namespace LocalStar.ArithBoundary

/-- A representation retaining a choice of first child letter. The root case
is specified explicitly and is not silently interpreted as a digit. -/
def chosenHead {q : TreeN} (h0 : TreeN.PathLT TreeN.zero q) :
    Word (Child q) → Child q
  | [] => Child.first h0
  | c :: _ => c

/-- A digit-sensitive head cannot be obtained from the depth quotient.
The primitive edge count forgets which child was chosen. -/
theorem no_digit_sensitive_head_factorization (q : TreeN)
    (h0 : TreeN.PathLT TreeN.zero q) (h1 : TreeN.PathLT TreeN.one q) :
    ¬ ∃ f : DepthClass (Child q) → Child q,
      ∀ w : Word (Child q), f (cls w) = chosenHead h0 w := by
  intro h
  obtain ⟨f, hf⟩ := h
  let c0 := Child.first h0
  let c1 := Child.second h1
  have hsame : cls ([c0] : Word (Child q)) = cls ([c1] : Word (Child q)) :=
    cls_sound rfl
  have hfirst : f (cls ([c0] : Word (Child q))) = c0 := hf [c0]
  have hsecond : f (cls ([c1] : Word (Child q))) = c1 := hf [c1]
  have he : c0 = c1 := by
    calc
      c0 = f (cls ([c0] : Word (Child q))) := hfirst.symm
      _ = f (cls ([c1] : Word (Child q))) := congrArg f hsame
      _ = c1 := hsecond
  exact Child.first_ne_second h0 h1 he

end LocalStar.ArithBoundary

#print axioms LocalStar.ArithBoundary.no_digit_sensitive_head_factorization
