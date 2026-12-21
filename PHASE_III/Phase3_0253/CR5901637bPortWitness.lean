import Phase3_0250.CL160NativeO6Concurrent

open TreeN ListOps LocalStar LocalStar.Rootless
open CNNA.PaperFO6Concurrent

namespace CNNA.PortWitness

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "e" => UnitChild.only
local notation "n₁" => s o
local notation "n₂" => s n₁
local notation "n₃" => s n₂
local notation "n₄" => s n₃
local notation "n₅" => s n₄

def first (b : TreeN) : FFLateralSite where
    z := ⟨o,o,Or.inl rfl⟩
    height := n₁
    side := TreeN.succ_ne_zero _
    address := []
    arity := s (s (s b))
    out := Child.zeroC e (s (s (s (s b))))
    inlet := Child.shift e (Child.zeroC e (s (s (s b))))
    separate := fun h => nomatch h

def pair (b : TreeN) : FFPairedLateralSite where
    first := first b
    secondOut := Child.shift e (Child.shift e (Child.zeroC e (s (s b))))
    secondIn := Child.shift e (Child.shift e (Child.shift e (Child.zeroC e (s b))))
    secondSeparate := fun h => nomatch h
    outOut := fun h => nomatch h
    outIn := fun h => nomatch h
    inOut := fun h => nomatch h
    inIn := fun h => nomatch h

def ports (b : TreeN) : Ports where
    g := pair b
    k := Child.shift e (Child.shift e (Child.shift e (Child.shift e (Child.zeroC e b))))
    ko := fun h => nomatch h
    ki := fun h => nomatch h
    lo := fun h => nomatch h
    li := fun h => nomatch h

theorem five : r248Arity (ports o).g.first.arity = n₅ := rfl

theorem exists_at (b : TreeN) (hb : PathLE n₃ b) : ∃ c : Ports, c.g.first.arity = b := by
    obtain ⟨j,hj⟩ := TreeN.exists_of_le hb
    exact ⟨ports j,hj.symm⟩

theorem remove_one (x : TreeN) (l : List TreeN) (hx : InL x l) :
    ∃ r : List TreeN, countL l = s (countL r) ∧ ∀ y, InL y l → y ≠ x → InL y r := by
    induction l with
    | nil => exact False.elim hx
    | cons h t ih =>
        rcases hx with hx | hx
        · refine ⟨t,rfl,fun y hy hn => ?_⟩
          rcases hy with he | ht
          · exact False.elim (hn (he.trans hx.symm))
          · exact ht
        · obtain ⟨r,hr,hkeep⟩ := ih hx
          refine ⟨h::r,congrArg s hr,fun y hy hn => ?_⟩
          rcases hy with he | ht
          · exact Or.inl he
          · exact Or.inr (hkeep y ht hn)

theorem count_bound (l r : List TreeN) (hl : NodupL l) (hs : ∀ x, InL x l → InL x r) :
    PathLE (countL l) (countL r) := by
    induction l generalizing r with
    | nil => exact TreeN.zero_le _
    | cons h l ih =>
        obtain ⟨r',he,hkeep⟩ := remove_one h r (hs h (Or.inl rfl))
        rw [he]
        apply PathLE.succ_le
        apply ih r' hl.2
        intro x hx
        exact hkeep x (hs x (Or.inr hx)) (fun he => hl.1 (he ▸ hx))

def indices (c : Ports) : List TreeN :=
    [c.k.idx,c.g.first.out.idx,c.g.first.inlet.idx,c.g.secondOut.idx,c.g.secondIn.idx]

theorem distinct (c : Ports) : NodupL (indices c) := by
    refine ⟨?_,?_,?_,?_,?_,trivial⟩
    · rintro (h|h|h|h|h)
      exact c.ko h
      exact c.ki h
      exact c.lo h
      exact c.li h
      exact h
    · rintro (h|h|h|h)
      exact c.g.first.separate h
      exact c.g.outOut h
      exact c.g.outIn h
      exact h
    · rintro (h|h|h)
      exact c.g.inOut h
      exact c.g.inIn h
      exact h
    · rintro (h|h)
      exact c.g.secondSeparate h
      exact h
    · exact fun h => h

theorem lower_bound (c : Ports) : PathLE n₅ (r248Arity c.g.first.arity) := by
    let m := r248Arity c.g.first.arity
    have hg : ∀ x, InL x (indices c) → InL x (omegaChildPrefix m) := by
        intro x hx
        apply omegaChildPrefix_mem
        rcases hx with h|h|h|h|h|h
        · exact h.symm ▸ c.k.lt
        · exact h.symm ▸ c.g.first.out.lt
        · exact h.symm ▸ c.g.first.inlet.lt
        · exact h.symm ▸ c.g.secondOut.lt
        · exact h.symm ▸ c.g.secondIn.lt
        · exact False.elim h
    have he := count_bound _ _ (distinct c) hg
    rw [omegaChildPrefix_count] at he
    exact he

theorem exists_iff (b : TreeN) : (∃ c : Ports, c.g.first.arity = b) ↔ PathLE n₃ b := by
    refine ⟨?_,exists_at b⟩
    rintro ⟨c,rfl⟩
    have h := lower_bound c
    cases h with
    | succ_le _ _ h =>
        cases h with
        | succ_le _ _ h => exact h

end CNNA.PortWitness
