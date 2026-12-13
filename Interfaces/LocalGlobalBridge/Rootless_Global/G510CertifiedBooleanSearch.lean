import TreeAnalysis.RationalOrder

namespace LocalStar
namespace Rootless

def omegaBooleanSearchStep (p : TreeN → Bool) (j i : TreeN) : Prop :=
  j = TreeN.succ i ∧ p i = false

theorem omegaBooleanSearch_accessible (p : TreeN → Bool) (i d : TreeN)
    (h : p (d+i) = true) : Acc (omegaBooleanSearchStep p) i := by
  induction d generalizing i with
  | nil =>
    constructor
    intro j hj
    have hf := hj.2
    change p i = true at h
    rw [h] at hf
    cases hf
  | cons c d ih =>
    constructor
    intro j hj
    apply ih j
    have he : j = TreeN.succ i := hj.1
    rw [he,TreeN.add_succ d i,← TreeN.succ_add d i]
    cases c
    exact h

theorem omegaBooleanSearch_accessible_zero (p : TreeN → Bool) (h : ∃ n, p n = true) :
    Acc (omegaBooleanSearchStep p) TreeN.zero := by
  obtain ⟨n,hn⟩ := h
  apply omegaBooleanSearch_accessible p TreeN.zero n
  rw [TreeN.add_zero]
  exact hn

def omegaBooleanSearch_fromAcc (p : TreeN → Bool) (i : TreeN)
    (h : Acc (omegaBooleanSearchStep p) i) :
    {j : TreeN // p j = true ∧ TreeN.PathLE i j ∧
      ∀ m, TreeN.PathLE i m → TreeN.PathLT m j → p m = false} := by
  induction h with
  | intro i _ ih =>
    cases hi : p i with
    | true =>
      refine ⟨i,hi,TreeN.le_refl i,?_⟩
      intro m hm hmi
      exact False.elim (TreeN.lt_irrefl i (TreeN.lt_of_le_of_lt hm hmi))
    | false =>
      let r := ih (TreeN.succ i) ⟨rfl,hi⟩
      refine ⟨r.val,r.property.1,TreeN.le_trans (TreeN.le_of_lt (TreeN.lt_succ_self i)) r.property.2.1,?_⟩
      intro m hm hmr
      cases TreeN.eq_or_lt_of_le hm with
      | inl he =>
        rw [← he]
        exact hi
      | inr hl => exact r.property.2.2 m (TreeN.succ_le_of_lt hl) hmr

def omegaBooleanSearch_found (p : TreeN → Bool) (h : ∃ n, p n = true) :
    {j : TreeN // p j = true ∧ TreeN.PathLE TreeN.zero j ∧
      ∀ m, TreeN.PathLE TreeN.zero m → TreeN.PathLT m j → p m = false} :=
  omegaBooleanSearch_fromAcc p TreeN.zero (omegaBooleanSearch_accessible_zero p h)

def omegaBooleanSearch_first (p : TreeN → Bool) (h : ∃ n, p n = true) : TreeN :=
  (omegaBooleanSearch_found p h).val

theorem omegaBooleanSearch_first_true (p : TreeN → Bool) (h : ∃ n, p n = true) :
    p (omegaBooleanSearch_first p h) = true :=
  (omegaBooleanSearch_found p h).property.1

theorem omegaBooleanSearch_first_minimal (p : TreeN → Bool) (h : ∃ n, p n = true) (j : TreeN)
    (hj : TreeN.PathLT j (omegaBooleanSearch_first p h)) : p j = false :=
  (omegaBooleanSearch_found p h).property.2.2 j (TreeN.zero_le j) hj

end Rootless
end LocalStar
