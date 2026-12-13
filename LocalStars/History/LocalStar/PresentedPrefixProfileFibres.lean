module

public import LocalStar.PresentedPrefixHistory

@[expose] public section

open TreeN ListOps

namespace LocalStar
namespace PresentedPrefix

open RawPrefixTerm

variable {b : TreeN}

private theorem r199FwdWord_profile (u : Word (Child b)) :
    fwdCount (fwdWord u) = Word.depth u ∧ bwdCount (fwdWord u) = TreeN.zero := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons c u ih =>
    change TreeN.one + fwdCount (fwdWord u) = TreeN.succ (Word.depth u) ∧
      TreeN.zero + bwdCount (fwdWord u) = TreeN.zero
    rw [ih.1, ih.2]
    exact ⟨rfl,rfl⟩

private theorem r199BwdWord_profile (u : Word (Child b)) :
    fwdCount (bwdWord u) = TreeN.zero ∧ bwdCount (bwdWord u) = Word.depth u := by
  induction u with
  | nil => exact ⟨rfl,rfl⟩
  | cons c u ih =>
    change fwdCount (bwdWord u) + TreeN.zero = TreeN.zero ∧
      bwdCount (bwdWord u) + TreeN.succ TreeN.zero = TreeN.succ (Word.depth u)
    constructor
    · rw [ih.1, TreeN.add_zero]
    · rw [ih.2, TreeN.add_succ, TreeN.add_zero]

theorem r199NormalForm_profile (u v : Word (Child b)) :
    fwdCount (nfTerm u v) = Word.depth u ∧ bwdCount (nfTerm u v) = Word.depth v := by
  change fwdCount (fwdWord u) + fwdCount (bwdWord v) = Word.depth u ∧
    bwdCount (fwdWord u) + bwdCount (bwdWord v) = Word.depth v
  rw [(r199FwdWord_profile u).1, (r199FwdWord_profile u).2,
    (r199BwdWord_profile v).1, (r199BwdWord_profile v).2,
    TreeN.add_zero, TreeN.zero_add]
  exact ⟨rfl,rfl⟩

def r199Pad (c : Child b) (t : RawPrefixTerm b) : TreeN → RawPrefixTerm b
  | [] => t
  | _ :: k => mul (r199Pad c t k) (mul (bwd c) (fwd c))

theorem r199Pad_eval (c : Child b) (t : RawPrefixTerm b) (k : TreeN) :
    evalRaw (r199Pad c t k) = evalRaw t := by
  induction k with
  | nil => rfl
  | cons d k ih =>
    change PrefixPartial.mulP (evalRaw (r199Pad c t k)) (evalRaw (mul (bwd c) (fwd c))) = evalRaw t
    rw [ih, evalRaw_sound (PresentedRel.match_gen' c)]
    exact PrefixPartial.mulP_one _

theorem r199Pad_profile (c : Child b) (t : RawPrefixTerm b) (k : TreeN) :
    fwdCount (r199Pad c t k) = fwdCount t + k ∧
      bwdCount (r199Pad c t k) = bwdCount t + k := by
  induction k with
  | nil => exact ⟨(TreeN.add_zero _).symm,(TreeN.add_zero _).symm⟩
  | cons d k ih =>
    change fwdCount (r199Pad c t k) + TreeN.succ TreeN.zero = fwdCount t + d :: k ∧
      bwdCount (r199Pad c t k) + TreeN.succ TreeN.zero = bwdCount t + d :: k
    rw [ih.1, ih.2, UnaryPath.cons_eq_extend d k]
    constructor
    · rw [TreeN.add_succ (fwdCount t + k) TreeN.zero, TreeN.add_zero, TreeN.add_succ]
    · rw [TreeN.add_succ (bwdCount t + k) TreeN.zero, TreeN.add_zero, TreeN.add_succ]

theorem r199Nonzero_profile_iff (c : Child b) (u v : Word (Child b)) (p q : TreeN) :
    (∃ t : RawPrefixTerm b, evalRaw t = PrefixPartial.pair u v ∧ fwdCount t = p ∧ bwdCount t = q) ↔
      ∃ k, p = Word.depth u + k ∧ q = Word.depth v + k := by
  constructor
  · intro h
    obtain ⟨t,ht,hp,hq⟩ := h
    obtain ⟨k,hf,hb⟩ := cancellation_balance t u v ht
    exact ⟨k,hp.symm.trans hf,hq.symm.trans hb⟩
  · intro h
    obtain ⟨k,hp,hq⟩ := h
    let t := r199Pad c (nfTerm u v) k
    refine ⟨t,(r199Pad_eval c _ k).trans (evalRaw_nfTerm u v),?_,?_⟩
    · rw [show fwdCount t = fwdCount (nfTerm u v) + k from (r199Pad_profile c _ k).1,
        (r199NormalForm_profile u v).1]
      exact hp.symm
    · rw [show bwdCount t = bwdCount (nfTerm u v) + k from (r199Pad_profile c _ k).2,
        (r199NormalForm_profile u v).2]
      exact hq.symm

private def r199RepeatLetter (c : Child b) : TreeN → Word (Child b)
  | [] => []
  | _ :: n => c :: r199RepeatLetter c n

private theorem r199RepeatLetter_depth (c : Child b) (n : TreeN) :
    Word.depth (r199RepeatLetter c n) = n := by
  induction n with
  | nil => rfl
  | cons d n ih =>
    change TreeN.succ (Word.depth (r199RepeatLetter c n)) = d :: n
    rw [ih, UnaryPath.cons_eq_extend d n]

theorem r199Zero_profile_all (c : Child b) (p q : TreeN) :
    ∃ t : RawPrefixTerm b, evalRaw t = PrefixPartial.zero ∧ fwdCount t = p ∧ bwdCount t = q := by
  let u := r199RepeatLetter c p
  let v := r199RepeatLetter c q
  let t := nfTerm u v
  refine ⟨mul RawPrefixTerm.zero t,PrefixPartial.zero_mulP _,?_,?_⟩
  · change TreeN.zero + fwdCount t = p
    rw [TreeN.zero_add, show fwdCount t = Word.depth u from (r199NormalForm_profile u v).1]
    exact r199RepeatLetter_depth c p
  · change TreeN.zero + bwdCount t = q
    rw [TreeN.zero_add, show bwdCount t = Word.depth v from (r199NormalForm_profile u v).2]
    exact r199RepeatLetter_depth c q

end PresentedPrefix
end LocalStar
end
