import Lean
import LocalStar.FiveNonSquare

namespace LocalStar.CNNA27
open CSR CRing
open Lean Meta Elab Tactic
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

private def fastCheck (a b : PE) : Bool :=
  let p := toPoly a ++ negPoly (toPoly b)
  isNil (cancelF p (groupMono p))

private theorem fast_sound {K : Type} [CRing K] (ρ : TreeN → K) {a b : PE}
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

private partial def reify (e : Expr) : StateT (Array Expr) MetaM Expr := do
  let e := e.headBeta.consumeMData
  let f := e.getAppFn
  let a := e.getAppArgs
  if f.isConstOf ``HAdd.hAdd then
    return mkApp2 (mkConst ``PE.add) (← reify a[a.size-2]!) (← reify a.back!)
  else if f.isConstOf ``HMul.hMul then
    return mkApp2 (mkConst ``PE.mul) (← reify a[a.size-2]!) (← reify a.back!)
  else if f.isConstOf ``Neg.neg then
    return mkApp (mkConst ``PE.neg) (← reify a.back!)
  else if f.isConstOf ``CSR.zero then
    return mkConst ``PE.zero
  else if f.isConstOf ``CSR.one then
    return mkConst ``PE.one
  else
    let s ← get
    let i := s.findIdx (· == e)
    if i = s.size then set (s.push e)
    let n := (List.range i).foldl (fun x _ => mkApp (mkConst ``TreeN.succ) x) (mkConst ``TreeN.zero)
    return mkApp (mkConst ``PE.var) n

private def finishRing (fast : Bool) (g : MVarId) : MetaM Unit := g.withContext do
  let t ← g.getType
  let some (k,l,r) := t.eq? | throwError "expected equality"
  let ((le,re),s) ← (do
    let le ← reify l
    let re ← reify r
    pure (le,re)).run #[]
  let ctx ← mkAppM ``lookup #[← mkListLit k s.toList]
  let cert := mkApp2 (mkConst (if fast then ``fastCheck else ``polyCheck)) le re
  let pf ← mkEqRefl (mkConst ``Bool.true)
  unless ← withTransparency .all (isDefEq (← inferType pf) (← mkEq cert (mkConst ``Bool.true))) do
    throwError "different polynomial normal forms"
  let v ← mkAppOptM (if fast then ``fast_sound else ``polyCheck_sound) #[some k, none, some ctx, some le, some re, some pf]
  unless ← withTransparency .all (isDefEq (← inferType v) t) do throwError "invalid denotation"
  g.assign v

elab "cnna27_ring" : tactic => liftMetaFinishingTactic (finishRing false)
elab "cnna27_ring_fast" : tactic => liftMetaFinishingTactic (finishRing true)

end LocalStar.CNNA27
