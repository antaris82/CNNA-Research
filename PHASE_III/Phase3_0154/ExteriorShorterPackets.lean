import Phase3_0154.ExteriorComputablePhases

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "W" => R248Word TreeN.zero
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def ffShortInput : Bool → W
    | false => [c₀,c₁]
    | true => [c₁,c₁]

def ffShortTarget : Bool → W
    | false => [c₀,c₁,c₀]
    | true => [c₁,c₁,c₀]

def ffShortMoves : List (Bool × FFHop) :=
    [(false,⟨[c₀,c₁],false,false⟩),
     (true,⟨[c₁],true,true⟩),
     (true,⟨[],true,true⟩),
     (true,⟨[],false,false⟩),
     (false,⟨[c₀,c₁],false,true⟩),
     (false,⟨[c₁],false,true⟩),
     (true,⟨[c₀],true,false⟩),
     (true,⟨[c₁,c₀],true,false⟩),
     (true,⟨[c₁,c₁,c₀],false,false⟩),
     (false,⟨[],true,true⟩),
     (false,⟨[],false,false⟩),
     (false,⟨[c₀],true,false⟩),
     (false,⟨[c₁,c₀],false,false⟩),
     (true,⟨[c₁,c₁,c₀],false,true⟩)]

set_option maxHeartbeats 1500000 in
theorem ffShort_safe : FFRouteSafe ffShortInput ffShortMoves := by
    unfold ffShortMoves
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
                  · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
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
                      · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
                      · exact (hj rfl).elim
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
                                · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
                                · exact (hj rfl).elim
                              ·
                                exact FFRouteSafe.nil _

theorem ffShort_final (i : Bool) :
    ffRouteFinal ffShortInput ffShortMoves i = ffShortTarget i := by
    cases i <;> rfl

theorem ffShort_separated :
    [false,true].Pairwise (fun i j => ffIncomparable
      (ffRouteFinal ffShortInput ffShortMoves i) (ffRouteFinal ffShortInput ffShortMoves j)) := by
    rw [List.pairwise_cons]
    refine ⟨?_,List.pairwise_singleton _ _⟩
    intro j hj
    have hh := List.mem_singleton.mp hj
    subst j
    rw [ffShort_final,ffShort_final]
    exact ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel)

def ffShortCuts (o : N) : List OmegaHaarAnchorIndex :=
    ffCompileExact o ffShortInput ffShortMoves [false,true]

theorem ffShort_packet (p o : N) (rows : List (Bool × TreeR QStar)) :
    p3exRunCuts p (ffShortCuts o)
      (ffCombination p rows (fun i => ffModeAt p o (ffShortInput i))) =
        ffCombination p rows (fun i => ffModeAt p o (ffShortTarget i)) := by
    unfold ffShortCuts
    have h := ff_compile_calculated p o ffShortInput ffShortMoves ffShort_safe
        [false,true] ffShort_separated rows (fun t _ => by cases t.1 <;> decide)
    simp only [ffShort_final] at h
    exact h
set_option maxRecDepth 1024 in
theorem ffShort_length (o : N) : LocalStar.countL (ffShortCuts o) = ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) := by
    rw [ffShortCuts,ffCompileExact,p3ps_count_append,ff_route_count]
    rfl

def ffOverlapInput : Bool → W
    | false => [c₀]
    | true => [c₁]

def ffOverlapTarget : Bool → W
    | false => [c₀,c₀]
    | true => [c₁,c₀]

def ffOverlapMoves : List (Bool × FFHop) :=
    [(false,⟨[c₀],false,false⟩),
     (false,⟨[c₀,c₀],false,false⟩),
     (true,⟨[],true,true⟩),
     (true,⟨[],false,false⟩),
     (true,⟨[c₀],true,false⟩),
     (false,⟨[c₀,c₀],false,true⟩)]

set_option maxHeartbeats 1500000 in
theorem ffOverlap_safe : FFRouteSafe ffOverlapInput ffOverlapMoves := by
    unfold ffOverlapMoves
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
                · exact (hj rfl).elim
                · exact Or.inl (ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel))
              ·
                exact FFRouteSafe.nil _

theorem ffOverlap_final (i : Bool) :
    ffRouteFinal ffOverlapInput ffOverlapMoves i = ffOverlapTarget i := by
    cases i <;> rfl

theorem ffOverlap_separated :
    [false,true].Pairwise (fun i j => ffIncomparable
      (ffRouteFinal ffOverlapInput ffOverlapMoves i) (ffRouteFinal ffOverlapInput ffOverlapMoves j)) := by
    rw [List.pairwise_cons]
    refine ⟨?_,List.pairwise_singleton _ _⟩
    intro j hj
    have hh := List.mem_singleton.mp hj
    subst j
    rw [ffOverlap_final,ffOverlap_final]
    exact ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel)

def ffOverlapCuts (o : N) : List OmegaHaarAnchorIndex :=
    ffCompileExact o ffOverlapInput ffOverlapMoves [false,true]

theorem ffOverlap_packet (p o : N) (rows : List (Bool × TreeR QStar)) :
    p3exRunCuts p (ffOverlapCuts o)
      (ffCombination p rows (fun i => ffModeAt p o (ffOverlapInput i))) =
        ffCombination p rows (fun i => ffModeAt p o (ffOverlapTarget i)) := by
    unfold ffOverlapCuts
    have h := ff_compile_calculated p o ffOverlapInput ffOverlapMoves ffOverlap_safe
        [false,true] ffOverlap_separated rows (fun t _ => by cases t.1 <;> decide)
    simp only [ffOverlap_final] at h
    exact h

theorem ffOverlap_length (o : N) : LocalStar.countL (ffOverlapCuts o) = ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))) + TreeN.two) := by
    rw [ffOverlapCuts,ffCompileExact,p3ps_count_append,ff_route_count]
    rfl

end LocalStar.Rootless
#print axioms LocalStar.Rootless.ffShort_safe
#print axioms LocalStar.Rootless.ffShort_final
#print axioms LocalStar.Rootless.ffShort_separated
#print axioms LocalStar.Rootless.ffShort_packet
#print axioms LocalStar.Rootless.ffShort_length
#print axioms LocalStar.Rootless.ffOverlap_safe
#print axioms LocalStar.Rootless.ffOverlap_final
#print axioms LocalStar.Rootless.ffOverlap_separated
#print axioms LocalStar.Rootless.ffOverlap_packet
#print axioms LocalStar.Rootless.ffOverlap_length
