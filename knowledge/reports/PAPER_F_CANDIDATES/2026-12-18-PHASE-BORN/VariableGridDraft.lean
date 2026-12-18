import Phase3_0212.ComplementaryCounter

open CSR CRing TField TOField
namespace LocalStar.Rootless.PaperFPhaseBorn

local notation "o" => TreeN.zero
local notation "one" => TreeN.one
local notation "Q" => QStar
local notation "cn" => (natCast : TreeN → Q)

def ticks : List TreeN → TreeN
  | [] => o
  | _ :: xs => TreeN.succ (ticks xs)

def trace (e : Q) : List TreeN → Q × Q → (List (TreeN × TreeN)) × (Q × Q)
  | [], r => ([], r)
  | m :: xs, r =>
      let step := ffDRPParallelCountStep r (cn m * e, 𝟙 + -(cn m * e))
      let rest := trace e xs step.2
      (step.1 :: rest.1, rest.2)

def counts : List (TreeN × TreeN) → TreeN × TreeN
  | [] => (o,o)
  | x :: xs => let c := counts xs; (x.1+c.1,x.2+c.2)

theorem variable_grid_trace (q : TreeN) (h e : Q)
    (he : cn q * e = 𝟙) (he0 : 𝟘 < e) (hh0 : 𝟘 < h) (hh1 : h < 𝟙)
    (xs : List TreeN) (hxs : ∀ m ∈ xs, TreeN.PathLE m q)
    (r : Q × Q) (hr : r.1+r.2 = 𝟙) (hg : ffEWGrid h e r.1)
    (hr0 : 𝟘 < r.1) (hr1 : r.1 < 𝟙) :
    let t := trace e xs r
    (∀ y ∈ t.1, y = (o,one) ∨ y = (one,o)) ∧
    (counts t.1).1 + (counts t.1).2 = ticks xs ∧
    t.2.1+t.2.2 = 𝟙 ∧ 𝟘 < t.2.1 ∧ t.2.1 < 𝟙 ∧ ffEWGrid h e t.2.1 := by
  induction xs generalizing r with
  | nil =>
      exact ⟨(fun _ hmem => nomatch hmem), rfl, hr, hr0, hr1, hg⟩
  | cons m xs ih =>
      have hm := hxs m (List.Mem.head _)
      let step := ffDRPParallelCountStep r (cn m * e, 𝟙 + -(cn m * e))
      obtain ⟨hs, hc, hp, hl, hgrid⟩ :=
        ff_ew_grid_step q m h e he he0 hh0 hh1 hm r hr hg hr0 hr1
      have ht (a : TreeN) (ha : a ∈ xs) : TreeN.PathLE a q :=
        hxs a (List.Mem.tail m ha)
      obtain ⟨hv, hn, hrest⟩ := ih ht step.2 hc hgrid hp hl
      let tail := trace e xs step.2
      show (∀ y ∈ step.1 :: tail.1, y = (o,one) ∨ y = (one,o)) ∧
        (counts (step.1 :: tail.1)).1 + (counts (step.1 :: tail.1)).2 = TreeN.succ (ticks xs) ∧
        tail.2.1+tail.2.2 = 𝟙 ∧ 𝟘 < tail.2.1 ∧ tail.2.1 < 𝟙 ∧ ffEWGrid h e tail.2.1
      refine ⟨?_, ?_, hrest⟩
      · intro y hmem
        cases hmem with
        | head => exact hs
        | tail _ hy => exact hv y hy
      · change (step.1.1 + (counts tail.1).1) + (step.1.2 + (counts tail.1).2) = _
        rcases hs with hs | hs
        · rw [hs]
          change (counts tail.1).1 + TreeN.succ (counts tail.1).2 = _
          rw [TreeN.add_succ, hn]
        · rw [hs]
          change TreeN.succ ((counts tail.1).1 + (counts tail.1).2) = _
          rw [hn]

#print axioms variable_grid_trace

end LocalStar.Rootless.PaperFPhaseBorn
