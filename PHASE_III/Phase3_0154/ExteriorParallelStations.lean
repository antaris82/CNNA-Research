import Phase3_0154.ExteriorPacketEntry
import Phase3_0154.ExteriorPackets

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "W" => R248Word TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "R" => omegaHaarCompletion_reflection
local notation "B" => omegaHaarCompletion_rebase
local notation "G" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def ffStation (o : N) (j : Child (r248Arity TreeN.zero)) :=
    omegaSelectedWordNode TreeN.zero o [j]

def ffStationSector (o : N) (j : Child (r248Arity TreeN.zero)) : OmegaHaarAnchorIndex :=
    ⟨ffStation o j,TreeN.two⟩

def ffStationCuts (o : N) (j : Child (r248Arity TreeN.zero)) (gs : List CNNAExterior.Letter) :=
    gs.map (p3exCut (ffStation o j))

theorem ff_two_branches_disjoint (o : N) (j m : Child (r248Arity TreeN.zero))
    (hjm : j ≠ m) (a b : OmegaHaarAnchorIndex)
    (ha : OmegaInCone TreeN.zero (ffStation o j) a.root)
    (hb : OmegaInCone TreeN.zero (ffStation o m) b.root) :
    R251EdgeDisjoint a b := by
    intro edge
    letI := omegaConeDecidable (ffStation o j) edge.1
    by_cases h : OmegaInCone TreeN.zero (ffStation o j) edge.1
    · exact Or.inr (fun n hn => r249C_sibling_disjoint o TreeN.zero j m [] hjm edge.1 h
        (omegaConfluentCone_trans _ _ _ hb (r227_cut_parent_in_cone _ _ _ edge hn)))
    · exact Or.inl (fun n hn => h
        (omegaConfluentCone_trans _ _ _ ha (r227_cut_parent_in_cone _ _ _ edge hn)))

private theorem ff_two_station_anchor (o : N) (j : Child (r248Arity TreeN.zero))
    (g : CNNAExterior.Letter) :
    OmegaInCone TreeN.zero (ffStation o j) (p3exCut (ffStation o j) g).root := by
    rw [ffStation,ff_cut_reanchor]
    exact (omegaSelectedCone_iff_suffix TreeN.zero o [j] (appL (ffLocalPath g) [j])).mpr
      ⟨ffLocalPath g,rfl⟩

theorem ff_foreign_letter (p o : N) (j m : Child (r248Arity TreeN.zero)) (h : j ≠ m)
    (x : H p) (hx : P p (ffStationSector o m) x=x) (g : CNNAExterior.Letter) :
    R p (p3exCut (ffStation o j) g) x = G p x := by
    apply r234_reflection_zero_mode
    have hh := ff_two_branches_disjoint o j m h _ (ffStationSector o m) (ff_two_station_anchor o j g)
      ((omegaSelectedCone_iff_suffix TreeN.zero o [m] [m]).mpr ⟨[],rfl⟩)
    have hz := omegaHaarCompletion_reminimize_disjoint_zero p _ _ x hh
    rw [hx] at hz
    exact hz

theorem ff_station_mode_fixed (p o : N) (j : Child (r248Arity TreeN.zero)) (w : W) :
    P p (ffStationSector o j) (B (ffStation o j) p (e (ffStation o j) w)) =
       B (ffStation o j) p (e (ffStation o j) w) := by
    rw [← omegaHaarCompletion_reminimize_rebase]
    apply congrArg (B (ffStation o j) p)
    have hh := r249_block_below_fixed (ffStation o j) TreeN.zero TreeN.two (TreeN.zero_le _) []
        w (r249Amplitude TreeN.zero c₀) (r249_amp_balanced _ _)
    rw [appL_nil] at hh
    exact hh

theorem ff_station_letter_le (o : N) (j : Child (r248Arity TreeN.zero)) (g : CNNAExterior.Letter) :
    OmegaHaarAnchorLE (p3exCut (ffStation o j) g) (ffStationSector o j) := by
    have hcut : p3exCut (ffStation o j) g =
        r249Deep (ffStation o j) TreeN.zero (ffLocalArity g) (ffLocalPath g) := by
      have hh := ff_cut_reanchor (ffStation o j) [] g
      rw [appL_nil] at hh
      exact hh
    rw [hcut]
    refine ⟨?_,?_⟩
    · cases g <;> first | exact TreeN.zero_le _ | exact TreeN.le_refl _
    · apply (omegaSelectedWordReach_iff_image _ _ _ _).mpr
      refine ⟨r248WordIncl TreeN.zero TreeN.two (TreeN.zero_le _) (ffLocalPath g),?_⟩
      change omegaDescend TreeN.zero (ffStation o j)
        (ArityEmbedding.wordOmega (r248WordIncl TreeN.zero TreeN.two (TreeN.zero_le _) (ffLocalPath g))) = _
      rw [r248C_wordOmega_incl]
      rfl

theorem ff_station_preserves (p o : N) (j : Child (r248Arity TreeN.zero)) (g : CNNAExterior.Letter)
    (x : H p) (hx : P p (ffStationSector o j) x=x) :
    P p (ffStationSector o j) (R p (p3exCut (ffStation o j) g) x) =
        R p (p3exCut (ffStation o j) g) x := by
    change P p (ffStationSector o j)
      (omegaHaarCompletion_difference p (S p omegaRealTwo (P p _ x)) x) = _
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,hx,
      omegaHaarCompletion_reminimize_nested_up p _ _ (ff_station_letter_le o j g)]
    rfl

def ffBranch (b : Bool) : Child (r248Arity TreeN.zero) := if b then c₁ else c₀

def ffTagCuts (o : N) (gs : List (Bool × CNNAExterior.Letter)) : List OmegaHaarAnchorIndex :=
    gs.map (fun x => p3exCut (ffStation o (ffBranch x.1)) x.2)

def ffLaneLetters (lane : Bool) : List (Bool × CNNAExterior.Letter) → List CNNAExterior.Letter
    | [] => []
    | (b,g)::gs => if b=lane then g::ffLaneLetters lane gs else ffLaneLetters lane gs

def ffForeignParity (lane : Bool) : List (Bool × CNNAExterior.Letter) → Bool
    | [] => false
    | (b,_)::gs => if b=lane then ffForeignParity lane gs else !(ffForeignParity lane gs)

theorem ff_tag_action (p o : N) (lane : Bool) (gs : List (Bool × CNNAExterior.Letter))
    (x : H p) (hx : P p (ffStationSector o (ffBranch lane)) x=x) :
    p3exRunCuts p (ffTagCuts o gs) x =
      ffSigned p (ffForeignParity lane gs)
        (p3exRunCuts p (ffStationCuts o (ffBranch lane) (ffLaneLetters lane gs)) x) := by
    induction gs generalizing x with
    | nil => rfl
    | cons h gs ih =>
        obtain ⟨b,g⟩ := h
        change p3exRunCuts p (ffTagCuts o gs) (R p (p3exCut (ffStation o (ffBranch b)) g) x) = _
        by_cases hb : b=lane
        · subst b
          simp only [ffLaneLetters,ffForeignParity,ite_true]
          exact ih _ (ff_station_preserves p o (ffBranch lane) g x hx)
        · simp only [ffLaneLetters,ffForeignParity,ite_eq_right hb]
          have hn : ffBranch b ≠ ffBranch lane := by
              cases b <;> cases lane
              · exact (hb rfl).elim
              · intro he
                cases congrArg Child.idx he
              · intro he
                cases congrArg Child.idx he
              · exact (hb rfl).elim
          rw [ff_foreign_letter p o _ _ hn x hx g]
          change p3exRunCuts p (ffTagCuts o gs) (ffSigned p true x) = _
          rw [ffRunSign,ih x hx,ffSignCompose]
          cases ffForeignParity lane gs <;> rfl

def ffMarkStation (b : Bool) (gs : List CNNAExterior.Letter) :=
    gs.map (fun g => (b,g))

def ffParallelWord : List (Bool × CNNAExterior.Letter) :=
    match CNNAExterior.word with
    | [] => []
    | g::gs =>
        match gs.reverse with
        | [] => [(false,g),(true,g)]
        | h::hs =>
            [(false,g),(true,g)] ++ ffMarkStation false hs.reverse ++
            ffMarkStation true hs.reverse ++ [(false,h),(true,h)]

theorem ff_parallel_word_length : LocalStar.countL ffParallelWord = ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))))) * (TreeN.succ TreeN.two) + (TreeN.succ TreeN.two)) := rfl

theorem ff_parallel_word_lanes (b : Bool) :
    ffLaneLetters b ffParallelWord = CNNAExterior.word ∧ ffForeignParity b ffParallelWord=false := by
    cases b <;> exact ⟨rfl,rfl⟩

theorem ff_parallel_lane_endpoint (p o : N) (b : Bool) :
    p3exRunCuts p (ffTagCuts o ffParallelWord)
      (B (ffStation o (ffBranch b)) p (e (ffStation o (ffBranch b)) [c₀])) =
    G p (B (ffStation o (ffBranch b)) p (e (ffStation o (ffBranch b)) [c₁])) := by
    let t := ffStation o (ffBranch b)
    have h := ff_parallel_word_lanes b
    rw [ff_tag_action p o b _ _ (ff_station_mode_fixed p o (ffBranch b) [c₀]),h.1,h.2]
    change p3exRunCuts p (CNNAExterior.word.map (p3exCut t)) (B t p (e t [c₀])) = _
    rw [← p3ex_run_rebase]
    have hrun : p3exRunCuts t (CNNAExterior.word.map (p3exCut t)) (e t [c₀]) =
        p3exActualWord t CNNAExterior.word (e t [c₀]) := by
      unfold p3exRunCuts
      exact (p3ex_actual_word_existing t CNNAExterior.word (e t [c₀])).symm
    rw [hrun,ff_actual_sibling,omegaHaarCompletion_rebase_neg]

def ffParallelPacket (p o : N) (w : W) (a b : TreeR QStar) : H p :=
    A p (S p a (B (ffStation o c₀) p (e (ffStation o c₀) w)))
        (S p b (B (ffStation o c₁) p (e (ffStation o c₁) w)))

theorem ff_parallel_packet_endpoint (p o : N) (a b : TreeR QStar) :
    p3exRunCuts p (ffTagCuts o ffParallelWord) (ffParallelPacket p o [c₀] a b) =
      A p (S p a (G p (B (ffStation o c₀) p (e (ffStation o c₀) [c₁]))))
          (S p b (G p (B (ffStation o c₁) p (e (ffStation o c₁) [c₁])))) := by
    rw [ffParallelPacket,ff_run_add,ff_run_scale,ff_run_scale]
    have h₀ := ff_parallel_lane_endpoint p o false
    have h₁ := ff_parallel_lane_endpoint p o true
    change p3exRunCuts p (ffTagCuts o ffParallelWord) (B (ffStation o c₀) p (e (ffStation o c₀) [c₀])) = _ at h₀
    change p3exRunCuts p (ffTagCuts o ffParallelWord) (B (ffStation o c₁) p (e (ffStation o c₁) [c₀])) = _ at h₁
    rw [h₀,h₁]
    rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_two_branches_disjoint
#print axioms LocalStar.Rootless.ff_foreign_letter
#print axioms LocalStar.Rootless.ff_station_mode_fixed
#print axioms LocalStar.Rootless.ff_station_letter_le
#print axioms LocalStar.Rootless.ff_station_preserves

#print axioms LocalStar.Rootless.ff_tag_action
#print axioms LocalStar.Rootless.ff_parallel_word_length
#print axioms LocalStar.Rootless.ff_parallel_word_lanes
#print axioms LocalStar.Rootless.ff_parallel_lane_endpoint
#print axioms LocalStar.Rootless.ff_parallel_packet_endpoint
