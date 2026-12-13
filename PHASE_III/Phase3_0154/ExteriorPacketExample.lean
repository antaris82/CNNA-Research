import Phase3_0154.ExteriorPackets

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "W" => R248Word TreeN.zero
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

private theorem ff_app_list {α : Type} (s w : List α) : appL s w = s++w := by
    induction s with
    | nil => rfl
    | cons h t ih => exact congrArg (List.cons h) ih

theorem ff_no_suffix_by_reverse {α : Type} [BEq α] [LawfulBEq α] (w v : List α)
    (h : w.reverse.isPrefixOf v.reverse=false) : ¬∃ s, v = appL s w := by
    intro hs
    obtain ⟨s,hs⟩ := hs
    have hp : w.reverse <+: v.reverse := by
        refine ⟨s.reverse,?_⟩
        rw [hs,ff_app_list,List.reverse_append]
    have ht := List.isPrefixOf_iff_prefix.mpr hp
    rw [h] at ht
    cases ht

theorem ff_incomparable_by_reverse {α : Type} [BEq α] [LawfulBEq α] (w v : List α)
    (h₁ : v.reverse.isPrefixOf w.reverse=false)
    (h₂ : w.reverse.isPrefixOf v.reverse=false) : ffIncomparable w v :=
    ⟨ff_no_suffix_by_reverse v w h₁,ff_no_suffix_by_reverse w v h₂⟩

def ffExampleInput : Bool → W
    | false => [c₀,c₁]
    | true => [c₁,c₁]

def ffExampleTarget : Bool → W
    | false => [c₀,c₁,c₀]
    | true => [c₁,c₁,c₀]

def ffExampleMoves : List (Bool × FFHop) :=
    [(false,⟨[c₀,c₁],false,false⟩),
     (true,⟨[c₁,c₁],false,false⟩),
     (false,⟨[c₀,c₁],false,true⟩),
     (false,⟨[c₁],false,true⟩),
     (false,⟨[],true,true⟩),
     (false,⟨[],false,false⟩),
     (false,⟨[c₀],true,false⟩),
     (false,⟨[c₁,c₀],false,false⟩),
     (false,⟨[c₀,c₁,c₀],false,false⟩),
     (true,⟨[c₁,c₁],false,true⟩),
     (true,⟨[c₁],true,true⟩),
     (true,⟨[],true,true⟩),
     (true,⟨[],false,false⟩),
     (true,⟨[c₀],true,false⟩),
     (true,⟨[c₁,c₀],true,false⟩),
     (true,⟨[c₁,c₁,c₀],false,false⟩),
     (false,⟨[c₀,c₁,c₀],false,true⟩),
     (true,⟨[c₁,c₁,c₀],false,true⟩)]

set_option maxHeartbeats 1500000 in
theorem ff_example_safe : FFRouteSafe ffExampleInput ffExampleMoves := by
    unfold ffExampleMoves
    refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
    · intro j hj
      cases j
      · exact (hj rfl).elim
      · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
    ·
      refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
      · intro j hj
        cases j
        · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
        · exact (hj rfl).elim
      ·
        refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
        · intro j hj
          cases j
          · exact (hj rfl).elim
          · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
        ·
          refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
          · intro j hj
            cases j
            · exact (hj rfl).elim
            · exact Or.inr (by decide +kernel)
          ·
            refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
            · intro j hj
              cases j
              · exact (hj rfl).elim
              · exact Or.inr (by decide +kernel)
            ·
              refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
              · intro j hj
                cases j
                · exact (hj rfl).elim
                · exact Or.inr (by decide +kernel)
              ·
                refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                · intro j hj
                  cases j
                  · exact (hj rfl).elim
                  · exact Or.inr (by decide +kernel)
                ·
                  refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                  · intro j hj
                    cases j
                    · exact (hj rfl).elim
                    · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
                  ·
                    refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                    · intro j hj
                      cases j
                      · exact (hj rfl).elim
                      · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
                    ·
                      refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                      · intro j hj
                        cases j
                        · exact Or.inr (by decide +kernel)
                        · exact (hj rfl).elim
                      ·
                        refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                        · intro j hj
                          cases j
                          · exact Or.inr (by decide +kernel)
                          · exact (hj rfl).elim
                        ·
                          refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                          · intro j hj
                            cases j
                            · exact Or.inr (by decide +kernel)
                            · exact (hj rfl).elim
                          ·
                            refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                            · intro j hj
                              cases j
                              · exact Or.inr (by decide +kernel)
                              · exact (hj rfl).elim
                            ·
                              refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                              · intro j hj
                                cases j
                                · exact Or.inr (by decide +kernel)
                                · exact (hj rfl).elim
                              ·
                                refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                                · intro j hj
                                  cases j
                                  · exact Or.inr (by decide +kernel)
                                  · exact (hj rfl).elim
                                ·
                                  refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                                  · intro j hj
                                    cases j
                                    · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
                                    · exact (hj rfl).elim
                                  ·
                                    refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                                    · intro j hj
                                      cases j
                                      · exact (hj rfl).elim
                                      · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
                                    ·
                                      refine FFRouteSafe.cons _ _ _ rfl ?_ ?_
                                      · intro j hj
                                        cases j
                                        · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
                                        · exact (hj rfl).elim
                                      ·
                                        exact FFRouteSafe.nil _

theorem ff_example_final (i : Bool) : ffRouteFinal ffExampleInput ffExampleMoves i=ffExampleTarget i := by
    cases i <;> rfl
set_option maxRecDepth 1024 in
theorem ff_example_count (o : N) : LocalStar.countL (ffRouteCuts o ffExampleMoves) = ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))))))) :=
    ff_route_count o ffExampleMoves

theorem ff_example_packet (p o : N) (rows : List (Bool × TreeR QStar)) :
    ∃ signs : Bool → Bool,
      p3exRunCuts p (ffRouteCuts o ffExampleMoves)
          (ffCombination p rows (fun i => ffModeAt p o (ffExampleInput i))) =
      ffCombination p rows (fun i => ffSigned p (signs i) (ffModeAt p o (ffExampleTarget i))) := by
    obtain ⟨s,hs⟩ := ff_packet_route_signed p o ffExampleInput ffExampleMoves rows ff_example_safe
    exact ⟨s,by simpa only [ff_example_final] using hs⟩

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_example_count
#print axioms LocalStar.Rootless.ff_example_final
#print axioms LocalStar.Rootless.ff_example_packet
#print axioms LocalStar.Rootless.ff_example_safe
#print axioms LocalStar.Rootless.ff_incomparable_by_reverse
#print axioms LocalStar.Rootless.ff_no_suffix_by_reverse
