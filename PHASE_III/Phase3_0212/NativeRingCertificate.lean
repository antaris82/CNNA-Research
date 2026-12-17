import LocalStar.FiveNonSquare
-- CL-27 (claim 5552422826914b14a2b3864e80670f31): accepted candidate NativeRingCertificate.lean, body verbatim; integrated as native module Phase3_0212.NativeRingCertificate.

namespace LocalStar.CNNA27
open CSR CRing
open PolyId

private theorem eval_perm {K : Type} [CRing K] (ρ : TreeN → K) {l r : List Mono}
    (h : List.Perm l r) : evalP ρ l = evalP ρ r := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    change evalM ρ a + _ = evalM ρ a + _
    rw [ih]
  | swap a b l =>
    change evalM ρ b + (evalM ρ a + evalP ρ l) = evalM ρ a + (evalM ρ b + evalP ρ l)
    rw [add_left_comm]
  | trans _ _ h1 h2 => exact h1.trans h2

private def asEven : TreeN → Bool
  | [] => true
  | [_] => false
  | _::_::r => asEven r

private def halfPath : TreeN → TreeN
  | [] => []
  | [_] => []
  | _::_::r => TreeN.succ (halfPath r)

def pathBit : TreeN → TreeN → Bool
  | [], n => !asEven n
  | _::j, n => pathBit j (halfPath n)

private abbrev fourPath : TreeN := TreeN.two * TreeN.two
private abbrev eightPath : TreeN := TreeN.two * fourPath
set_option backward.match.sparseCases false in
private def keyBit (j : TreeN) (m : Mono) : Bool :=
  let first := match m.2 with | a::_ => a | [] => []
  let second := match m.2 with | _::b::_ => b | _ => []
  match j with
  | _::_::_::_::r => pathBit r first
  | k => pathBit k second

private def groupBits : TreeN → List Mono → List Mono
  | [], l => l
  | _::k, l =>
    let t := fun a => keyBit k a
    groupBits k (l.filter t) ++ groupBits k (l.filter fun a => !t a)

private theorem bits_perm : ∀ (k : TreeN) (l : List Mono), (groupBits k l).Perm l
  | [], l => .refl l
  | _::k, l => by
    let t := fun a => keyBit k a
    exact ((bits_perm k (l.filter t)).append (bits_perm k (l.filter fun a => !t a))).trans
      (List.filter_append_perm t l)

private def groupMono (p : List Mono) : List Mono :=
  groupBits eightPath (sortPoly p)

def fastCheck (a b : PE) : Bool :=
  let p := toPoly a ++ negPoly (toPoly b)
  isNil (cancelF p (groupMono p))

theorem fast_sound {K : Type} [CRing K] (ρ : TreeN → K) {a b : PE}
    (h : fastCheck a b = true) : a.eval ρ = b.eval ρ := by
  let p := toPoly a ++ negPoly (toPoly b)
  have he : cancelF p (groupMono p) = [] := by
    change isNil (cancelF p (groupMono p)) = true at h
    revert h
    cases cancelF p (groupMono p)
    · intro _; rfl
    · intro h; exact Bool.noConfusion h
  have hh : evalP ρ (cancelF p (groupMono p)) = evalP ρ p :=
    (cancelF_sound ρ p (groupMono p)).trans
      ((eval_perm ρ (bits_perm eightPath (sortPoly p))).trans (evalP_sortPoly ρ p))
  rw [he] at hh
  change 𝟘 = evalP ρ (toPoly a ++ negPoly (toPoly b)) at hh
  rw [evalP_append,evalP_negPoly,evalP_toPoly,evalP_toPoly] at hh
  exact eq_of_add_neg_eq_zero hh.symm

end LocalStar.CNNA27
