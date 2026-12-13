import Phase3_0154.ExteriorLocalPrefixRead
import Phase3_0154.ExteriorParallelStations

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_rebase
local notation "G" => omegaHaarCompletion_neg
local notation "C" => r164EdgeCoord
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def ffLaneInput (p o : N) (b : Bool) : H p :=
    B (ffStation o (ffBranch b)) p (e (ffStation o (ffBranch b)) [c₀])

private theorem ff_branch_ne (b m : Bool) (h : b ≠ m) : ffBranch b ≠ ffBranch m := by
    cases b <;> cases m
    · exact (h rfl).elim
    · intro he
      cases congrArg Child.idx he
    · intro he
      cases congrArg Child.idx he
    · exact (h rfl).elim

theorem ff_tag_preserves (p o : N) (b : Bool) (gs : List (Bool × CNNAExterior.Letter))
    (x : H p) (h : P p (ffStationSector o (ffBranch b)) x=x) :
    P p (ffStationSector o (ffBranch b)) (p3exRunCuts p (ffTagCuts o gs) x) =
        p3exRunCuts p (ffTagCuts o gs) x := by
    induction gs generalizing x with
    | nil => exact h
    | cons t ts ih =>
        obtain ⟨m,g⟩ := t
        change P p (ffStationSector o (ffBranch b))
          (p3exRunCuts p (ffTagCuts o ts) (R p (p3exCut (ffStation o (ffBranch m)) g) x)) = _
        apply ih
        by_cases he : m=b
        · subst m
          exact ff_station_preserves p o (ffBranch b) g x h
        · rw [ff_foreign_letter p o _ _ (ff_branch_ne m b he) x h g,
            omegaHaarCompletion_reminimize_neg,h]

def ffProbeEdge (o : N) (b side : Bool) : OmegaOrientedEdge TreeN.zero :=
    ffExtraEdge (ffStation o (ffBranch b)) TreeN.zero (ffPrefixAnchor side) ffExtraLabel.idx

private theorem ff_probe_inside (o : N) (b side : Bool) :
    OmegaInCone TreeN.zero (ffStation o (ffBranch b)) (ffProbeEdge o b side).1 :=
    (omegaSelectedCone_iff_suffix TreeN.zero (ffStation o (ffBranch b)) [] (ffPrefixAnchor side)).mpr
      ⟨ffPrefixAnchor side,(appL_nil _).symm⟩

theorem ff_lane_foreign_probe_zero (p o : N) (b m side : Bool) (h : b ≠ m)
    (gs : List (Bool × CNNAExterior.Letter)) :
    C p (p3exRunCuts p (ffTagCuts o gs) (ffLaneInput p o m)) (ffProbeEdge o b side) = 𝟘 := by
    apply ff_fixed_omitted_coord p (ffStationSector o (ffBranch m)) _
      (ff_tag_preserves p o m gs _ (ff_station_mode_fixed p o (ffBranch m) [c₀]))
    intro n hn
    have hh := r227_cut_parent_in_cone _ _ n _ hn
    exact r249C_sibling_disjoint o TreeN.zero (ffBranch b) (ffBranch m) []
      (ff_branch_ne b m h) _ (ff_probe_inside o b side) hh

private theorem ff_signed_coord_nonzero (p : N) (x : H p) (ed : OmegaOrientedEdge TreeN.zero)
    (b : Bool) (h : C p x ed ≠ 𝟘) : C p (ffSigned p b x) ed ≠ 𝟘 := by
    cases b
    · exact h
    · intro hz
      change C p (G p x) ed = 𝟘 at hz
      rw [r164EdgeCoord,omegaHaarCompletion_pair_neg_left] at hz
      have hh := congrArg (fun z : TreeR QStar => -z) hz
      rw [neg_neg,neg_zero] at hh
      exact h hh

theorem ff_lane_own_probe_nonzero (p o : N) (b side : Bool)
    (gs : List (Bool × CNNAExterior.Letter))
    (n : TreeN) (hw : ffLaneLetters b gs = WordPre.takeT n CNNAExterior.word)
    (h : ffSiblingOutside n side ≠ 𝟘) :
    C p (p3exRunCuts p (ffTagCuts o gs) (ffLaneInput p o b)) (ffProbeEdge o b side) ≠ 𝟘 := by
    let t := ffStation o (ffBranch b)
    unfold ffLaneInput
    rw [ff_tag_action p o b gs _ (ff_station_mode_fixed p o (ffBranch b) [c₀])]
    apply ff_signed_coord_nonzero
    change C p (p3exRunCuts p ((ffLaneLetters b gs).map (p3exCut t)) (B t p (e t [c₀]))) _ ≠ 𝟘
    rw [← p3ex_run_rebase,ff_edge_coord_rebase]
    intro hz
    have hv := ff_local_read_nonzero t n side h
    apply hv
    change TreeR.ofQ (inv (ffExtraScale TreeN.zero TreeN.two)) *
      C t (ffLocalRun t (WordPre.takeT n CNNAExterior.word)) (ffProbeEdge o b side) = 𝟘
    change C t (ffLocalRun t (ffLaneLetters b gs)) (ffProbeEdge o b side) = 𝟘 at hz
    rw [hw] at hz
    rw [hz,mul_zero]

local notation "n46" => (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.two)))))))))))))))))))))))))))))))))))))))))))))

def ffPrefixBoth (n : TreeN) : Bool :=
    [false,true].all (fun b =>
      let lane := ffLaneLetters b (WordPre.takeT n ffParallelWord)
      let k := LocalStar.countL lane
      decide (lane = WordPre.takeT k CNNAExterior.word ∧
          (ffSiblingOutside k false ≠ 𝟘 ∨ ffSiblingOutside k true ≠ 𝟘)))

private theorem ff_mem_of_inL {α : Type} {x : α} {xs : List α} (h : InL x xs) : x ∈ xs := by
    induction xs with
    | nil => exact False.elim h
    | cons y ys ih =>
        rcases h with he | ht
        · exact List.mem_cons.mpr (Or.inl he)
        · exact List.mem_cons.mpr (Or.inr (ih ht))

theorem ff_prefix_both_certificate :
    (Child.enum (TreeN.succ n46)).all (fun j =>
        if TreeN.PathLE TreeN.two j.idx then ffPrefixBoth j.idx else true) = true := by
    decide +kernel

theorem ff_prefix_both_witness (n : TreeN) (hn : TreeN.PathLE TreeN.two n)
    (hm : TreeN.PathLE n n46) (b : Bool) :
    let lane := ffLaneLetters b (WordPre.takeT n ffParallelWord)
    let k := LocalStar.countL lane
    ∃ side : Bool, lane = WordPre.takeT k CNNAExterior.word ∧ ffSiblingOutside k side ≠ 𝟘 := by
    let j : Child (TreeN.succ n46) := ⟨n,TreeN.lt_succ_of_le hm⟩
    have ha := (List.all_eq_true.mp ff_prefix_both_certificate) j (ff_mem_of_inL (Child.mem_enum _ j))
    change (if TreeN.PathLE TreeN.two n then ffPrefixBoth n else true) = true at ha
    rw [ite_eq_left hn] at ha
    have hb : b ∈ [false,true] := by cases b <;> decide +kernel
    unfold ffPrefixBoth at ha
    have hv := (List.all_eq_true.mp ha) b hb
    obtain ⟨hw,h₀ | h₁⟩ := of_decide_eq_true hv
    · exact ⟨false,hw,h₀⟩
    · exact ⟨true,hw,h₁⟩

theorem ff_parallel_prefix_exterior (p o : N) (a b : TreeR QStar)
    (h : a ≠ 𝟘 ∨ b ≠ 𝟘) (n : TreeN) (hn : TreeN.PathLE TreeN.two n) (hm : TreeN.PathLE n n46) :
    let y := p3exRunCuts p (ffTagCuts o (WordPre.takeT n ffParallelWord))
      (ffParallelPacket p o [c₀] a b)
    P p (r249Base o TreeN.zero) y ≠ y := by
    dsimp only
    intro hy
    let gs := WordPre.takeT n ffParallelWord
    have hz (x side : Bool) :
        C p (p3exRunCuts p (ffTagCuts o gs) (ffParallelPacket p o [c₀] a b))
          (ffProbeEdge o x side) = 𝟘 :=
      ff_fixed_omitted_coord p (r249Base o TreeN.zero) _ hy _
        (ff_every_cut_omits_large_label (r249Base o TreeN.zero) _ ff_extra_label_large)
    rcases h with ha | hb
    · obtain ⟨s,hw,hs⟩ := ff_prefix_both_witness n hn hm false
      have he := hz false s
      have h₀ := ff_lane_own_probe_nonzero p o false s gs _ hw hs
      have h₁ := ff_lane_foreign_probe_zero p o false true s (by decide) gs
      rw [ffParallelPacket,ff_run_add,ff_run_scale,ff_run_scale] at he
      change C p (A p (S p a (p3exRunCuts p (ffTagCuts o gs) (ffLaneInput p o false)))
        (S p b (p3exRunCuts p (ffTagCuts o gs) (ffLaneInput p o true)))) _ = 𝟘 at he
      unfold r164EdgeCoord at he h₁
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,h₁,mul_zero,add_zero] at he
      exact TreeR.mul_ne_zero' ha h₀ he
    · obtain ⟨s,hw,hs⟩ := ff_prefix_both_witness n hn hm true
      have he := hz true s
      have h₀ := ff_lane_own_probe_nonzero p o true s gs _ hw hs
      have h₁ := ff_lane_foreign_probe_zero p o true false s (by decide) gs
      rw [ffParallelPacket,ff_run_add,ff_run_scale,ff_run_scale] at he
      change C p (A p (S p a (p3exRunCuts p (ffTagCuts o gs) (ffLaneInput p o false)))
        (S p b (p3exRunCuts p (ffTagCuts o gs) (ffLaneInput p o true)))) _ = 𝟘 at he
      unfold r164EdgeCoord at he h₁
      rw [omegaHaarCompletion_pair_add_left,omegaHaarCompletion_pair_scale_left,
        omegaHaarCompletion_pair_scale_left,h₁,mul_zero,zero_add] at he
      exact TreeR.mul_ne_zero' hb h₀ he

theorem ff_station_mode_global_word (p o : N) (j : Child (r248Arity TreeN.zero))
    (w : R248Word TreeN.zero) :
    B (ffStation o j) p (e (ffStation o j) w) = ffModeAt p o (appL w [j]) := by
    unfold ffModeAt
    rw [p3ex_mode_reanchor (ffStation o j) p w,p3ex_mode_reanchor o p (appL w [j])]
    have hn := omegaSelectedWordNode_appL TreeN.zero o w [j]
    unfold ffStation
    rw [hn]

theorem ff_parallel_global_endpoint (p o : N) (a b : TreeR QStar) :
    p3exRunCuts p (ffTagCuts o ffParallelWord)
      (A p (S p a (ffModeAt p o [c₀,c₀])) (S p b (ffModeAt p o [c₀,c₁]))) =
      A p (S p a (G p (ffModeAt p o [c₁,c₀])))
          (S p b (G p (ffModeAt p o [c₁,c₁]))) := by
    have hh := ff_parallel_packet_endpoint p o a b
    rw [ffParallelPacket] at hh
    simp only [ff_station_mode_global_word] at hh
    exact hh

theorem ff_parallel_cut_length (o : N) : LocalStar.countL (ffTagCuts o ffParallelWord) = (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.two))))))))))))))))))))))))))))))))))))))))))))))) := by
    rw [ffTagCuts,p3ps_count_map,ff_parallel_word_length]; rfl

theorem ffParallelPacket_global (p o : N) (w : R248Word TreeN.zero) (a b : TreeR QStar) :
    ffParallelPacket p o w a b =
      A p (S p a (ffModeAt p o (appL w [c₀])))
        (S p b (ffModeAt p o (appL w [c₁]))) := by
    rw [ffParallelPacket,ff_station_mode_global_word,ff_station_mode_global_word]

theorem ff_parallel_final_binary (p o : N) (a b : TreeR QStar) :
    let y := p3exRunCuts p (ffTagCuts o ffParallelWord) (ffParallelPacket p o [c₀] a b)
    P p (r249Base o TreeN.zero) y=y := by
    dsimp only
    rw [ffParallelPacket_global]
    change P p (r249Base o TreeN.zero) (p3exRunCuts p (ffTagCuts o ffParallelWord)
      (A p (S p a (ffModeAt p o [c₀,c₀])) (S p b (ffModeAt p o [c₀,c₁])))) = _
    rw [ff_parallel_global_endpoint,omegaHaarCompletion_reminimize_add,
      omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale,
      omegaHaarCompletion_reminimize_neg,omegaHaarCompletion_reminimize_neg]
    have hh (w : R248Word TreeN.zero) :
      P p (r249Base o TreeN.zero) (ffModeAt p o w) = ffModeAt p o w :=
        ff_binary_chart_fixed p o w
    rw [hh,hh]
    exact (ff_parallel_global_endpoint p o a b).symm

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffParallelPacket_global
#print axioms LocalStar.Rootless.ff_lane_foreign_probe_zero
#print axioms LocalStar.Rootless.ff_lane_own_probe_nonzero
#print axioms LocalStar.Rootless.ff_parallel_cut_length
#print axioms LocalStar.Rootless.ff_parallel_final_binary
#print axioms LocalStar.Rootless.ff_parallel_global_endpoint
#print axioms LocalStar.Rootless.ff_parallel_prefix_exterior
#print axioms LocalStar.Rootless.ff_prefix_both_certificate
#print axioms LocalStar.Rootless.ff_prefix_both_witness
#print axioms LocalStar.Rootless.ff_station_mode_global_word
#print axioms LocalStar.Rootless.ff_tag_preserves
