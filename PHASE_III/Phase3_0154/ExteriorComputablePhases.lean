import Phase3_0154.ExteriorPacketCompiler

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero
local notation "B" => omegaHaarCompletion_rebase
local notation "R" => omegaHaarCompletion_reflection
local notation "G" => omegaHaarCompletion_neg
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild

private theorem ff_app_list2 {α : Type} (s w : List α) : appL s w = s++w := by
    induction s with
    | nil => rfl
    | cons h t ih => exact congrArg (List.cons h) ih

def ffBelowBool (w π : W) : Bool := π.reverse.isPrefixOf w.reverse

theorem ff_below_bool_iff (w π : W) : ffBelowBool w π = true ↔ ∃ s, w = appL s π := by
    unfold ffBelowBool
    rw [List.isPrefixOf_iff_prefix]
    constructor
    · intro h
      obtain ⟨u,hu⟩ := h
      have hh := congrArg List.reverse hu
      rw [List.reverse_append,List.reverse_reverse,List.reverse_reverse] at hh
      exact ⟨u.reverse,hh.symm.trans (ff_app_list2 u.reverse π).symm⟩
    · intro h
      obtain ⟨u,hu⟩ := h
      refine ⟨u.reverse,?_⟩
      rw [hu,ff_app_list2,List.reverse_append]

theorem ff_cut_sign_calc (p o : N) (d : TreeN) (w π : W) (hn : ¬ffStrictAbove w π) :
    R p (r249Deep o TreeN.zero d π) (ffModeAt p o w) =
        ffSigned p (!ffBelowBool w π) (ffModeAt p o w) := by
    have hr := (omegaHaarCompletion_reflection_rebase o p (r249Deep o TreeN.zero d π) (e o w)).symm
    rcases r249_trichotomy o TreeN.zero π w with h | h | h
    · have hbit := (ff_below_bool_iff w π).mpr h
      obtain ⟨u,hu⟩ := h
      have hv : R o (r249Deep o TreeN.zero d π) (e o w)=e o w := by
          apply r234_reflection_fixed
          rw [hu]
          exact r249_block_below_fixed o TreeN.zero d (TreeN.zero_le _) π u
              (r249Amplitude TreeN.zero c₀) (r249_amp_balanced _ _)
      rw [hbit]
      exact hr.trans (congrArg (B o p) hv)
    · exact (hn h).elim
    · have hbit : ffBelowBool w π = false := by
          cases he : ffBelowBool w π
          · rfl
          · obtain ⟨u,hu⟩ := (ff_below_bool_iff w π).mp he
            have hh := (omegaSelectedCone_iff_suffix TreeN.zero o π w).mpr ⟨u,hu⟩
            have hm := (omegaSelectedCone_iff_suffix TreeN.zero o w w).mpr ⟨[],rfl⟩
            exact (h _ hh hm).elim
      have hv : R o (r249Deep o TreeN.zero d π) (e o w)=G o (e o w) :=
        r234_reflection_zero_mode o _ _ (r249_block_disjoint_zero o TreeN.zero d π w
          (r249Amplitude TreeN.zero c₀) (r249_amp_balanced _ _) h)
      rw [hbit]
      exact hr.trans ((congrArg (B o p) hv).trans (omegaHaarCompletion_rebase_neg o p _))

theorem ff_chart_sign_calc (p o : N) (v w : W) (g : CNNAExterior.Letter)
    (hs : ffIncomparable w v ∨ TreeN.PathLE (LocalStar.countL v + TreeN.two) (LocalStar.countL w)) :
    R p (p3exCut (omegaSelectedWordNode TreeN.zero o v) g) (ffModeAt p o w) =
        ffSigned p (!ffBelowBool w (appL (ffLocalPath g) v)) (ffModeAt p o w) := by
    rw [ff_cut_reanchor]
    apply ff_cut_sign_calc
    rcases hs with h | h
    · exact ff_incomparable_no_ancestor o w v (ffLocalPath g) h
    · exact ff_depth_no_ancestor _ _ (ff_local_depth v w g h)

def ffSignsOn {α : Type} (b : α → Bool) : List α → Bool
    | [] => false
    | a::as => Bool.xor (b a) (ffSignsOn b as)

theorem ff_eval_marked_signs {α : Type} (p : N) (f : α → OmegaHaarAnchorIndex)
    (b : α → Bool) (xs : List α) (x : H p)
    (h : ∀ a, a ∈ xs → R p (f a) x = ffSigned p (b a) x) :
    p3exRunCuts p (xs.map f) x = ffSigned p (ffSignsOn b xs) x := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
        have ha := h a (List.mem_cons_self ..)
        have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
        calc
          _ = p3exRunCuts p (xs.map f) (R p (f a) x) := rfl
          _ = p3exRunCuts p (xs.map f) (ffSigned p (b a) x) :=
              congrArg (p3exRunCuts p (xs.map f)) ha
          _ = ffSigned p (b a) (p3exRunCuts p (xs.map f) x) := ffRunSign p _ _ _
          _ = ffSigned p (b a) (ffSigned p (ffSignsOn b xs) x) := congrArg (ffSigned p (b a)) ht
          _ = _ := ffSignCompose p _ _ _

def ffSpectatorSign (v w : W) (gs : List CNNAExterior.Letter) : Bool :=
    ffSignsOn (fun g => !ffBelowBool w (appL (ffLocalPath g) v)) gs

theorem ff_spectator_sign_eval (p o : N) (v w : W) (gs : List CNNAExterior.Letter)
    (hs : ffIncomparable w v ∨ TreeN.PathLE (LocalStar.countL v + TreeN.two) (LocalStar.countL w)) :
    p3exRunCuts p (gs.map (p3exCut (omegaSelectedWordNode TreeN.zero o v))) (ffModeAt p o w) =
        ffSigned p (ffSpectatorSign v w gs) (ffModeAt p o w) :=
    ff_eval_marked_signs p _ _ gs _ (fun g _ => ff_chart_sign_calc p o v w g hs)

section
variable {ι : Type} [DecidableEq ι]

def ffRouteSigns (pos : ι → W) : List (ι × FFHop) → ι → Bool
    | [],_ => false
    | m::ms,i =>
        Bool.xor (if i=m.1 then m.2.right else ffSpectatorSign m.2.station (pos i) m.2.letters)
          (ffRouteSigns (ffRouteNext pos m) ms i)

theorem ff_route_endpoint_calculated (p o : N) (pos : ι → W) (ms : List (ι × FFHop))
    (safe : FFRouteSafe pos ms) :
    ∀ i, p3exRunCuts p (ffRouteCuts o ms) (ffModeAt p o (pos i)) =
        ffSigned p (ffRouteSigns pos ms i) (ffModeAt p o (ffRouteFinal pos ms i)) := by
    induction safe with
    | nil pos => exact fun _ => rfl
    | cons pos m ms active quiet rest ih =>
      intro i
      let s := if i=m.1 then m.2.right else ffSpectatorSign m.2.station (pos i) m.2.letters
      have hm : p3exRunCuts p (m.2.cuts o) (ffModeAt p o (pos i)) =
          ffSigned p s (ffModeAt p o (ffRouteNext pos m i)) := by
        by_cases h : i=m.1
        · subst i
          simp only [s,ffRouteNext,ite_eq_left rfl,active]
          exact ff_stage_move p o m.2
        · simp only [s,ffRouteNext,ite_eq_right h]
          exact ff_spectator_sign_eval p o m.2.station (pos i) m.2.letters (quiet i h)
      rw [ffRouteCuts,p3ex_run_append,hm,ffRunSign,ih i,ffSignCompose]
      rfl

def ffCompileExact (o : N) (pos : ι → W) (ms : List (ι × FFHop)) (lanes : List ι) :
    List OmegaHaarAnchorIndex :=
    ffRouteCuts o ms ++ ffCorrectionCuts o (ffRouteFinal pos ms) (ffRouteSigns pos ms) lanes

theorem ff_compile_exact_count (o : N) (pos : ι → W) (ms : List (ι × FFHop)) (lanes : List ι) :
    TreeN.PathLE (LocalStar.countL (ffCompileExact o pos ms lanes)) (LocalStar.countL ms * LocalStar.countL CNNAExterior.descent + LocalStar.countL lanes * TreeN.two) := by
    rw [ffCompileExact,p3ps_count_append,ff_route_count]
    exact TreeN.add_le_add_left _ (ff_corrections_count o _ _ lanes)

theorem ff_compile_exact_row (p o : N) (pos : ι → W) (ms : List (ι × FFHop))
    (safe : FFRouteSafe pos ms) (lanes : List ι)
    (sep : lanes.Pairwise (fun i j => ffIncomparable (ffRouteFinal pos ms i) (ffRouteFinal pos ms j)))
    (i : ι) (hi : i ∈ lanes) :
    p3exRunCuts p (ffCompileExact o pos ms lanes) (ffModeAt p o (pos i)) =
        ffModeAt p o (ffRouteFinal pos ms i) := by
    rw [ffCompileExact,p3ex_run_append,ff_route_endpoint_calculated p o pos ms safe i]
    exact ff_corrections_at p o _ _ lanes i hi sep

theorem ff_compile_calculated (p o : N) (pos : ι → W) (ms : List (ι × FFHop))
    (safe : FFRouteSafe pos ms) (lanes : List ι)
    (sep : lanes.Pairwise (fun i j => ffIncomparable (ffRouteFinal pos ms i) (ffRouteFinal pos ms j)))
    (rows : List (ι × TreeR QStar)) (ok : ∀ t, t ∈ rows → t.1 ∈ lanes) :
    p3exRunCuts p (ffCompileExact o pos ms lanes) (ffCombination p rows (fun i => ffModeAt p o (pos i))) =
        ffCombination p rows (fun i => ffModeAt p o (ffRouteFinal pos ms i)) := by
    apply ff_combination_in
    intro t ht
    exact ff_compile_exact_row p o pos ms safe lanes sep t.1 (ok t ht)

end

theorem ff_example_signs :
    ffRouteSigns ffExampleInput ffExampleMoves false=true ∧
    ffRouteSigns ffExampleInput ffExampleMoves true=false := by
    decide +kernel

def ffExampleExactCuts (o : N) : List OmegaHaarAnchorIndex :=
    ffRouteCuts o ffExampleMoves ++ ffPhaseCuts o (ffExampleTarget false)

theorem ff_example_literal_length (o : N) : LocalStar.countL (ffExampleExactCuts o) = ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) * (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two)))))))))))))))) + TreeN.two) := by
    rw [ffExampleExactCuts,p3ps_count_append,ff_example_count]
    rfl

theorem ff_example_literal_packet (p o : N) (rows : List (Bool × TreeR QStar)) :
    p3exRunCuts p (ffExampleExactCuts o) (ffCombination p rows (fun i => ffModeAt p o (ffExampleInput i))) =
        ffCombination p rows (fun i => ffModeAt p o (ffExampleTarget i)) := by
    apply ff_run_combination
    intro i
    rw [ffExampleExactCuts,p3ex_run_append,
        ff_route_endpoint_calculated p o ffExampleInput ffExampleMoves ff_example_safe i,ff_example_final]
    cases i
    · rw [ff_example_signs.1]
      exact ff_optional_at p o _ true
    · rw [ff_example_signs.2]
      apply ff_phase_away
      exact ff_incomparable_by_reverse _ _ (by decide +kernel) (by decide +kernel)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_below_bool_iff
#print axioms LocalStar.Rootless.ff_chart_sign_calc
#print axioms LocalStar.Rootless.ff_compile_calculated
#print axioms LocalStar.Rootless.ff_compile_exact_count
#print axioms LocalStar.Rootless.ff_compile_exact_row
#print axioms LocalStar.Rootless.ff_cut_sign_calc
#print axioms LocalStar.Rootless.ff_eval_marked_signs
#print axioms LocalStar.Rootless.ff_example_literal_length
#print axioms LocalStar.Rootless.ff_example_literal_packet
#print axioms LocalStar.Rootless.ff_example_signs
#print axioms LocalStar.Rootless.ff_route_endpoint_calculated
#print axioms LocalStar.Rootless.ff_spectator_sign_eval
