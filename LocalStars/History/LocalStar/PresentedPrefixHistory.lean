module

public import LocalStar.PresentedPrefixEquivalence

@[expose] public section

/-!
# Task 28 — one bounded additional candidate: the generator profile of raw histories

Source dependencies: `LocalStar.PresentedPrefixEquivalence` (scalar-free).  The only arithmetic is
the primitive `TreeN` addition already used for `Word.depth`; no second number system.

**Carrier**: the raw syntax `RawPrefixTerm b` (retained, unreduced history).
**Operation**: the formal product, together with the additive generator profile
`(fwdCount t, bwdCount t) : TreeN × TreeN` (number of forward / backward generator occurrences).
**Primitive inputs**: the generator alphabet and `TreeN` addition.

**Nontrivial law** (`cancellation_balance`): if a raw history evaluates to the nonzero element
`pair u v`, there is a *cancellation count* `k` with
`fwdCount t = depth u + k` and `bwdCount t = depth v + k`;
the count is unique (`cancellation_unique`).  Consequently the *balance* of the profile is an
invariant of nonzero presented classes (`balance_invariant`), whereas the profile itself is not
(`profile_not_invariant`), and on the zero class even the balance fails (`zero_class_unbalanced`).

The profile therefore records exactly how many matched cancellations `R_c S_c ~ 1` a history
performed — information that the quotient forgets.  The balance relation
`f + b' = f' + b` is the familiar Grothendieck pair relation; it is *not* turned into a new
signed number carrier here.
-/

open TreeN ListOps

namespace LocalStar

namespace PresentedPrefix

open RawPrefixTerm

variable {b : TreeN}

/-- Number of forward generator occurrences in a raw history. -/
def fwdCount : RawPrefixTerm b → TreeN
  | RawPrefixTerm.zero => TreeN.zero
  | RawPrefixTerm.one => TreeN.zero
  | RawPrefixTerm.fwd _ => TreeN.one
  | RawPrefixTerm.bwd _ => TreeN.zero
  | RawPrefixTerm.mul t u => fwdCount t + fwdCount u

/-- Number of backward generator occurrences in a raw history. -/
def bwdCount : RawPrefixTerm b → TreeN
  | RawPrefixTerm.zero => TreeN.zero
  | RawPrefixTerm.one => TreeN.zero
  | RawPrefixTerm.fwd _ => TreeN.zero
  | RawPrefixTerm.bwd _ => TreeN.one
  | RawPrefixTerm.mul t u => bwdCount t + bwdCount u

theorem ac_ext (a k1 v z k2 : TreeN) : (a + k1) + ((v + z) + k2) = (a + z) + (v + (k1 + k2)) := by
  rw [TreeN.add_assoc a k1, TreeN.add_assoc v z k2, TreeN.add_left_comm k1 v, TreeN.add_left_comm k1 z k2,
    TreeN.add_left_comm v z, TreeN.add_assoc a z]

theorem ac_mid (v k1 y k2 : TreeN) : (v + k1) + (y + k2) = y + (v + (k1 + k2)) := by
  rw [TreeN.add_assoc v k1, TreeN.add_left_comm k1 y k2, TreeN.add_left_comm v y]

theorem ac_ret (x z k1 y k2 : TreeN) : ((x + z) + k1) + (y + k2) = (y + z) + (x + (k1 + k2)) := by
  rw [TreeN.add_assoc (x + z) k1, TreeN.add_left_comm k1 y k2, TreeN.add_assoc x z, TreeN.add_assoc y z,
    TreeN.add_left_comm z y, TreeN.add_left_comm x y, TreeN.add_left_comm x z]

/-- **The cancellation balance law.** -/
theorem cancellation_balance : (t : RawPrefixTerm b) → (u v : Word (Child b)) →
    evalRaw t = PrefixPartial.pair u v →
    ∃ k, fwdCount t = Word.depth u + k ∧ bwdCount t = Word.depth v + k
  | RawPrefixTerm.zero, _, _, h => nomatch h
  | RawPrefixTerm.one, u, v, h => by
    obtain ⟨hu, hv⟩ := PrefixPartial.pair_inj h
    rw [← hu, ← hv]
    exact ⟨TreeN.zero, rfl, rfl⟩
  | RawPrefixTerm.fwd c, u, v, h => by
    obtain ⟨hu, hv⟩ := PrefixPartial.pair_inj h
    rw [← hu, ← hv]
    exact ⟨TreeN.zero, rfl, rfl⟩
  | RawPrefixTerm.bwd c, u, v, h => by
    obtain ⟨hu, hv⟩ := PrefixPartial.pair_inj h
    rw [← hu, ← hv]
    exact ⟨TreeN.zero, rfl, rfl⟩
  | RawPrefixTerm.mul t s, u, v, h => by
    have h' : PrefixPartial.mulP (evalRaw t) (evalRaw s) = PrefixPartial.pair u v := h
    cases ht : evalRaw t with
    | zero => rw [ht] at h'; exact nomatch h'
    | pair u1 v1 =>
      cases hs : evalRaw s with
      | zero => rw [ht, hs] at h'; exact nomatch h'
      | pair x y =>
        obtain ⟨k1, f1, b1⟩ := cancellation_balance t u1 v1 ht
        obtain ⟨k2, f2, b2⟩ := cancellation_balance s x y hs
        rw [ht, hs, PrefixPartial.mulP_pair] at h'
        show ∃ k, fwdCount t + fwdCount s = Word.depth u + k ∧ bwdCount t + bwdCount s = Word.depth v + k
        rw [f1, f2, b1, b2]
        cases hc : PrefixPartial.pcmp v1 x with
        | ext z =>
          rw [hc] at h'
          obtain ⟨hu, hv⟩ := PrefixPartial.pair_inj h'
          rw [← hu, ← hv, PrefixPartial.pcmp_ext_spec v1 x z hc, WordAlg.depth_appL, WordAlg.depth_appL]
          exact ⟨Word.depth v1 + (k1 + k2), ac_ext _ _ _ _ _, ac_mid _ _ _ _⟩
        | ret z =>
          rw [hc] at h'
          obtain ⟨hu, hv⟩ := PrefixPartial.pair_inj h'
          rw [← hu, ← hv, PrefixPartial.pcmp_ret_spec v1 x z hc, WordAlg.depth_appL, WordAlg.depth_appL]
          refine ⟨Word.depth x + (k1 + k2), ?_, ac_ret _ _ _ _ _⟩
          rw [TreeN.add_assoc _ k1, TreeN.add_left_comm k1 (Word.depth x) k2]
        | incomp =>
          rw [hc] at h'
          exact nomatch h'

/-- The cancellation count is unique. -/
theorem cancellation_unique {t : RawPrefixTerm b} {u : Word (Child b)} {k k' : TreeN}
    (h : fwdCount t = Word.depth u + k) (h' : fwdCount t = Word.depth u + k') : k = k' :=
  TreeN.add_left_cancel (h.symm.trans h')

/-- **The balance of the profile is an invariant of nonzero presented classes.** -/
theorem balance_invariant {t s : RawPrefixTerm b} (hr : PresentedRel t s) {u v : Word (Child b)}
    (hv : evalRaw t = PrefixPartial.pair u v) : fwdCount t + bwdCount s = fwdCount s + bwdCount t := by
  obtain ⟨k, f1, b1⟩ := cancellation_balance t u v hv
  obtain ⟨k', f2, b2⟩ := cancellation_balance s u v ((evalRaw_sound hr).symm.trans hv)
  rw [f1, b1, f2, b2, TreeN.add_assoc, TreeN.add_assoc, TreeN.add_left_comm k, TreeN.add_left_comm k',
    TreeN.add_comm k k']

/-- **The profile itself is not an invariant**: `R_c S_c ~ one` with profiles `(1,1)` and `(0,0)`. -/
theorem profile_not_invariant (c : Child b) :
    PresentedRel (mul (bwd c) (fwd c)) RawPrefixTerm.one ∧
    fwdCount (mul (bwd c) (fwd c)) ≠ fwdCount (RawPrefixTerm.one : RawPrefixTerm b) ∧
    bwdCount (mul (bwd c) (fwd c)) ≠ bwdCount (RawPrefixTerm.one : RawPrefixTerm b) :=
  ⟨PresentedRel.match_gen' c, (fun h => nomatch (show TreeN.one = TreeN.zero from h)),
    fun h => nomatch (show TreeN.one = TreeN.zero from h)⟩

/-- The cancellation count of `R_c S_c` is one, that of `one` is zero. -/
theorem cancellation_count_example (c : Child b) :
    fwdCount (mul (bwd c) (fwd c)) = Word.depth ([] : Word (Child b)) + TreeN.one ∧
    fwdCount (RawPrefixTerm.one : RawPrefixTerm b) = Word.depth ([] : Word (Child b)) + TreeN.zero :=
  ⟨rfl, rfl⟩

/-- **On the zero class the balance fails**: `S_c · 0 ~ 0` with balances `(1,0)` and `(0,0)`. -/
theorem zero_class_unbalanced (c : Child b) :
    PresentedRel (mul (fwd c) RawPrefixTerm.zero) RawPrefixTerm.zero ∧
    fwdCount (mul (fwd c) RawPrefixTerm.zero) + bwdCount (RawPrefixTerm.zero : RawPrefixTerm b) ≠
      fwdCount (RawPrefixTerm.zero : RawPrefixTerm b) + bwdCount (mul (fwd c) RawPrefixTerm.zero) :=
  ⟨PresentedRel.zero_right' _, fun h => nomatch (show TreeN.one = TreeN.zero from h)⟩

/-- **`b = 0`**: there are no generators and every profile is `(0, 0)`. -/
theorem arity_zero_profile : (t : RawPrefixTerm TreeN.zero) → fwdCount t = TreeN.zero ∧ bwdCount t = TreeN.zero
  | RawPrefixTerm.zero => ⟨rfl, rfl⟩
  | RawPrefixTerm.one => ⟨rfl, rfl⟩
  | RawPrefixTerm.fwd c => (Child.zero_empty c).elim
  | RawPrefixTerm.bwd c => (Child.zero_empty c).elim
  | RawPrefixTerm.mul t u => by
    obtain ⟨a1, a2⟩ := arity_zero_profile t
    obtain ⟨b1, b2⟩ := arity_zero_profile u
    exact ⟨by show fwdCount t + fwdCount u = _; rw [a1, b1]; rfl,
      by show bwdCount t + bwdCount u = _; rw [a2, b2]; rfl⟩

end PresentedPrefix

end LocalStar

end
