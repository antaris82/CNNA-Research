import Phase3_0154.FirstRecordLocal
import Phase3_0154.ExteriorParallelPrefix

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "B" => omegaHaarCompletion_rebase
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "G" => omegaHaarCompletion_neg
local notation "Z" => omegaHaarCompletion_zero
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def ffFirstTarget (p o : N) (b : Bool) : H p :=
    B (ffStation o (ffBranch b)) p (e (ffStation o (ffBranch b)) [c₁])

def ffFirstStationCut (o : N) (b : Bool) : OmegaHaarAnchorIndex :=
    ffFirstCut (ffStation o (ffBranch b))

def ffFirstPacket (p o : N) (a b : TreeR QStar) : H p :=
    A p (S p a (ffLaneInput p o false)) (S p b (ffLaneInput p o true))

def ffFirstProbe (p o : N) (b : Bool) (ts : List (Bool × CNNAExterior.Letter))
    (a c : TreeR QStar) : H p :=
    P p (ffFirstStationCut o b) (p3exRunCuts p (ffTagCuts o ts) (ffFirstPacket p o a c))

theorem ff_first_station_foreign (p o : N) (b m : Bool)
    (h : ffBranch b ≠ ffBranch m) (x : H p)
    (hx : P p (ffStationSector o (ffBranch m)) x = x) :
    P p (ffFirstStationCut o b) x = Z p := by
    have hc : OmegaInCone TreeN.zero (ffStation o (ffBranch b)) (ffFirstStationCut o b).root := by
        change OmegaInCone TreeN.zero (ffStation o (ffBranch b))
          (omegaSelectedWordNode TreeN.zero (ffStation o (ffBranch b)) [c₁])
        exact (omegaSelectedCone_iff_suffix TreeN.zero _ [] [c₁]).mpr ⟨[c₁],rfl⟩
    have hm : OmegaInCone TreeN.zero (ffStation o (ffBranch m))
        (ffStationSector o (ffBranch m)).root :=
        (omegaSelectedCone_iff_suffix TreeN.zero o [ffBranch m] [ffBranch m]).mpr ⟨[],rfl⟩
    have hr := omegaHaarCompletion_reminimize_disjoint_zero p _ _ x
        (ff_two_branches_disjoint o _ _ h _ _ hc hm)
    rw [hx] at hr
    exact hr

theorem ff_first_station_own (p o : N) (b : Bool) (ts : List (Bool × CNNAExterior.Letter)) :
    P p (ffFirstStationCut o b) (p3exRunCuts p (ffTagCuts o ts) (ffLaneInput p o b)) =
      ffSigned p (ffForeignParity b ts)
        (S p (TreeR.ofQ (ffFirstReadQ (ffFirstState (ffLaneLetters b ts))))
          (ffFirstTarget p o b)) := by
    let t := ffStation o (ffBranch b)
    rw [ffLaneInput,ff_tag_action p o b ts _ (ff_station_mode_fixed p o (ffBranch b) [c₀])]
    have hj : ∀ sg (z : H p), P p (ffFirstStationCut o b) (ffSigned p sg z) =
        ffSigned p sg (P p (ffFirstStationCut o b) z) := by
      intro sg z
      cases sg
      · rfl
      · exact omegaHaarCompletion_reminimize_neg p _ z
    rw [hj]
    change ffSigned p _ (P p (ffFirstCut t)
      (p3exRunCuts p ((ffLaneLetters b ts).map (p3exCut t)) (B t p (e t [c₀])))) = _
    rw [← p3ex_run_rebase,← omegaHaarCompletion_reminimize_rebase,
        ff_first_local_projection,omegaHaarCompletion_rebase_scale]
    rfl

theorem ff_first_probe_formula (p o : N) (b : Bool)
    (ts : List (Bool × CNNAExterior.Letter)) (a c : TreeR QStar) :
    ffFirstProbe p o b ts a c =
      S p (if b then c else a) (ffSigned p (ffForeignParity b ts)
        (S p (TreeR.ofQ (ffFirstReadQ (ffFirstState (ffLaneLetters b ts))))
          (ffFirstTarget p o b))) := by
    unfold ffFirstProbe ffFirstPacket
    rw [ff_run_add,ff_run_scale,ff_run_scale,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,omegaHaarCompletion_reminimize_scale]
    have h₀ : ffBranch false ≠ ffBranch true := by intro h; cases congrArg Child.idx h
    cases b
    · rw [ff_first_station_own,ff_first_station_foreign p o false true h₀ (p3exRunCuts p (ffTagCuts o ts) (ffLaneInput p o true))
          (ff_tag_preserves p o true ts _ (ff_station_mode_fixed p o (ffBranch true) [c₀])),
          omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_add_zero]
      rfl
    · rw [ff_first_station_own,ff_first_station_foreign p o true false (Ne.symm h₀) (p3exRunCuts p (ffTagCuts o ts) (ffLaneInput p o false))
          (ff_tag_preserves p o false ts _ (ff_station_mode_fixed p o (ffBranch false) [c₀])),
          omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add]
      rfl

def ffFirstPaired (start : Bool) : List CNNAExterior.Letter → List (Bool × CNNAExterior.Letter)
    | [] => []
    | g::gs => (start,g)::(!start,g)::ffFirstPaired start gs

theorem ff_first_paired_letters (start b : Bool) (gs : List CNNAExterior.Letter) :
    ffLaneLetters b (ffFirstPaired start gs) = gs := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        cases start <;> cases b <;>
            simp only [ffFirstPaired,ffLaneLetters,Bool.not_false,Bool.not_true,
                Bool.true_eq_false,Bool.false_eq_true,ite_true,ite_false,ih]

theorem ff_first_paired_equal_parity (start : Bool) (gs : List CNNAExterior.Letter) :
    ffForeignParity false (ffFirstPaired start gs) = ffForeignParity true (ffFirstPaired start gs) := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        cases start <;>
            change (!ffForeignParity false (ffFirstPaired _ gs)) = (!ffForeignParity true (ffFirstPaired _ gs)) <;>
            rw [ih]

theorem ff_first_paired_cut_count (start : Bool) (gs : List CNNAExterior.Letter) :
    LocalStar.countL (ffFirstPaired start gs) = TreeN.two * LocalStar.countL gs := by
    induction gs with
    | nil => rfl
    | cons g gs ih =>
        change TreeN.succ (TreeN.succ (LocalStar.countL (ffFirstPaired start gs))) =
          TreeN.two * TreeN.succ (LocalStar.countL gs)
        rw [ih,TreeN.mul_succ]
        rfl

theorem ff_first_station_cut_in_cone (o : N) (b : Bool) (g : CNNAExterior.Letter) :
    OmegaInCone TreeN.zero (ffStation o (ffBranch b)) (p3exCut (ffStation o (ffBranch b)) g).root := by
    rw [ffStation,ff_cut_reanchor]
    exact (omegaSelectedCone_iff_suffix TreeN.zero o [ffBranch b]
        (appL (ffLocalPath g) [ffBranch b])).mpr ⟨ffLocalPath g,rfl⟩

theorem ff_first_pair_commutes (p o : N) (g k : CNNAExterior.Letter) (x : H p) :
    omegaHaarCompletion_responseStep p (p3exCut (ffStation o (ffBranch false)) g)
        (p3exCut (ffStation o (ffBranch true)) k) x =
    omegaHaarCompletion_responseStep p (p3exCut (ffStation o (ffBranch true)) k)
        (p3exCut (ffStation o (ffBranch false)) g) x := by
    have hn : ffBranch false ≠ ffBranch true := by intro h; cases congrArg Child.idx h
    apply (omegaHaarCompletion_responseStep_reverse_eq_iff p _ _ x).mpr
    apply omegaHaarCompletion_commutator_disjoint_zero p _ _ x
    exact ff_two_branches_disjoint o _ _ hn _ _
        (ff_first_station_cut_in_cone o false g) (ff_first_station_cut_in_cone o true k)

theorem ff_first_order_invariant_completed (p o : N) (gs : List CNNAExterior.Letter) (x : H p) :
    p3exRunCuts p (ffTagCuts o (ffFirstPaired false gs)) x =
      p3exRunCuts p (ffTagCuts o (ffFirstPaired true gs)) x := by
    induction gs generalizing x with
    | nil => rfl
    | cons g gs ih =>
        let l := p3exCut (ffStation o (ffBranch false)) g
        let r := p3exCut (ffStation o (ffBranch true)) g
        change p3exRunCuts p (ffTagCuts o (ffFirstPaired false gs))
            (omegaHaarCompletion_responseStep p r l x) =
          p3exRunCuts p (ffTagCuts o (ffFirstPaired true gs))
            (omegaHaarCompletion_responseStep p l r x)
        rw [ih,ff_first_pair_commutes p o g g x]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_first_station_foreign
#print axioms LocalStar.Rootless.ff_first_station_own
#print axioms LocalStar.Rootless.ff_first_probe_formula
#print axioms LocalStar.Rootless.ff_first_paired_letters
#print axioms LocalStar.Rootless.ff_first_paired_equal_parity
#print axioms LocalStar.Rootless.ff_first_paired_cut_count

#print axioms LocalStar.Rootless.ff_first_pair_commutes
#print axioms LocalStar.Rootless.ff_first_order_invariant_completed
