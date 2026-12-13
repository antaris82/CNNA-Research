import Phase3_0154.ExteriorPhaseCorrection

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "W" => R248Word TreeN.zero

theorem ff_incomparable_symm {α : Type} {v w : List α} (h : ffIncomparable v w) : ffIncomparable w v :=
    ⟨h.2,h.1⟩

def ffCorrectionCuts {ι : Type} (o : N) (v : ι → W) (sg : ι → Bool) : List ι → List OmegaHaarAnchorIndex
    | [] => []
    | i::is => ffOptionalPhase o (v i) (sg i) ++ ffCorrectionCuts o v sg is

theorem ff_corrections_away {ι : Type} (p o : N) (v : ι → W) (sg : ι → Bool)
    (lanes : List ι) (w : W) (b : Bool) (h : ∀ i, i ∈ lanes → ffIncomparable w (v i)) :
    p3exRunCuts p (ffCorrectionCuts o v sg lanes) (ffSigned p b (ffModeAt p o w)) =
        ffSigned p b (ffModeAt p o w) := by
    induction lanes with
    | nil => rfl
    | cons i lanes ih =>
        rw [ffCorrectionCuts,p3ex_run_append,
            ff_optional_away p o w (v i) (sg i) b (h i (List.mem_cons_self ..))]
        exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj))

theorem ff_corrections_at {ι : Type} (p o : N) (v : ι → W) (sg : ι → Bool)
    (lanes : List ι) (i : ι) (hi : i ∈ lanes)
    (h : lanes.Pairwise (fun i j => ffIncomparable (v i) (v j))) :
    p3exRunCuts p (ffCorrectionCuts o v sg lanes) (ffSigned p (sg i) (ffModeAt p o (v i))) =
        ffModeAt p o (v i) := by
    induction lanes with
    | nil => exact (List.not_mem_nil hi).elim
    | cons j lanes ih =>
        obtain ⟨hd,ht⟩ := List.pairwise_cons.mp h
        rw [ffCorrectionCuts,p3ex_run_append]
        rcases List.mem_cons.mp hi with he | hm
        · subst j
          rw [ff_optional_at]
          exact ff_corrections_away p o v sg lanes (v i) false hd
        · rw [ff_optional_away p o (v i) (v j) (sg j) (sg i) (ff_incomparable_symm (hd i hm))]
          exact ih hm ht

theorem ff_corrections_count {ι : Type} (o : N) (v : ι → W) (sg : ι → Bool)
    (lanes : List ι) :
    TreeN.PathLE (LocalStar.countL (ffCorrectionCuts o v sg lanes)) (LocalStar.countL lanes * TreeN.two) := by
    induction lanes with
    | nil => exact TreeN.zero_le _
    | cons i lanes ih =>
        have ht : TreeN.PathLE (LocalStar.countL (ffOptionalPhase o (v i) (sg i))) TreeN.two := by
            cases sg i <;> first | exact TreeN.zero_le _ | exact TreeN.le_refl _
        rw [ffCorrectionCuts,p3ps_count_append]
        change TreeN.PathLE _ (TreeN.two + LocalStar.countL lanes * TreeN.two)
        exact TreeN.le_trans (TreeN.add_le_add_right _ ht) (TreeN.add_le_add_left _ ih)

section

variable {ι : Type} [DecidableEq ι]

theorem ff_route_finite_signs (p o : N) (pos : ι → W) (ms : List (ι × FFHop))
    (safe : FFRouteSafe pos ms) (lanes : List ι) :
    ∃ sg : ι → Bool, ∀ i, i ∈ lanes →
        p3exRunCuts p (ffRouteCuts o ms) (ffModeAt p o (pos i)) =
          ffSigned p (sg i) (ffModeAt p o (ffRouteFinal pos ms i)) := by
    induction lanes with
    | nil => exact ⟨fun _ => false, fun _ h => (List.not_mem_nil h).elim⟩
    | cons i lanes ih =>
        obtain ⟨sg,hs⟩ := ih
        obtain ⟨b,hb⟩ := ff_route_endpoint p o pos ms safe i
        refine ⟨fun j => if j=i then b else sg j,?_⟩
        intro j hj
        by_cases he : j=i
        · simp only [he]
          exact hb
        · simp only [ite_eq_right he]
          exact hs j ((List.mem_cons.mp hj).resolve_left he)

theorem ff_route_corrected (p o : N) (pos : ι → W) (ms : List (ι × FFHop))
    (safe : FFRouteSafe pos ms) (lanes : List ι)
    (sep : lanes.Pairwise (fun i j => ffIncomparable (ffRouteFinal pos ms i) (ffRouteFinal pos ms j))) :
    ∃ cuts : List OmegaHaarAnchorIndex, TreeN.PathLE (LocalStar.countL cuts) (LocalStar.countL ms * LocalStar.countL CNNAExterior.descent + LocalStar.countL lanes * TreeN.two) ∧
        ∀ i, i ∈ lanes →
          p3exRunCuts p cuts (ffModeAt p o (pos i)) = ffModeAt p o (ffRouteFinal pos ms i) := by
    obtain ⟨sg,hs⟩ := ff_route_finite_signs p o pos ms safe lanes
    let l := ffCorrectionCuts o (ffRouteFinal pos ms) sg lanes
    refine ⟨ffRouteCuts o ms ++ l,?_,?_⟩
    · rw [p3ps_count_append,ff_route_count]
      exact TreeN.add_le_add_left _ (ff_corrections_count o (ffRouteFinal pos ms) sg lanes)
    · intro i hi
      rw [p3ex_run_append,hs i hi]
      exact ff_corrections_at p o (ffRouteFinal pos ms) sg lanes i hi sep

omit [DecidableEq ι] in
theorem ff_combination_in (p : N) (cuts : List OmegaHaarAnchorIndex)
    (rows : List (ι × TreeR QStar)) (v f : ι → H p)
    (h : ∀ t, t ∈ rows → p3exRunCuts p cuts (v t.1)=f t.1) :
    p3exRunCuts p cuts (ffCombination p rows v)=ffCombination p rows f := by
    induction rows with
    | nil => exact ff_run_zero p cuts
    | cons t ts ih =>
        simp only [ffCombination,ff_run_add,ff_run_scale]
        rw [h t (List.mem_cons_self ..),ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]

theorem ff_compile_packet (p o : N) (pos : ι → W) (ms : List (ι × FFHop))
    (safe : FFRouteSafe pos ms) (lanes : List ι)
    (sep : lanes.Pairwise (fun i j => ffIncomparable (ffRouteFinal pos ms i) (ffRouteFinal pos ms j))) :
    ∃ cuts : List OmegaHaarAnchorIndex, TreeN.PathLE (LocalStar.countL cuts) (LocalStar.countL ms * LocalStar.countL CNNAExterior.descent + LocalStar.countL lanes * TreeN.two) ∧
        ∀ rows : List (ι × TreeR QStar), (∀ t, t ∈ rows → t.1 ∈ lanes) →
          p3exRunCuts p cuts (ffCombination p rows (fun i => ffModeAt p o (pos i))) =
              ffCombination p rows (fun i => ffModeAt p o (ffRouteFinal pos ms i)) := by
    obtain ⟨cuts,hn,h⟩ := ff_route_corrected p o pos ms safe lanes sep
    refine ⟨cuts,hn,?_⟩
    intro rows ok
    apply ff_combination_in
    intro t ht
    exact h t.1 (ok t ht)

end

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_combination_in
#print axioms LocalStar.Rootless.ff_compile_packet
#print axioms LocalStar.Rootless.ff_corrections_at
#print axioms LocalStar.Rootless.ff_corrections_away
#print axioms LocalStar.Rootless.ff_corrections_count
#print axioms LocalStar.Rootless.ff_incomparable_symm
#print axioms LocalStar.Rootless.ff_route_corrected
#print axioms LocalStar.Rootless.ff_route_finite_signs
