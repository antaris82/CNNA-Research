import Phase3_0154.ExteriorBinaryRelay

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_rebase
local notation "R" => omegaHaarCompletion_reflection
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def ffStationEdge (o : N) (b : Bool) : OmegaHaarAnchorIndex :=
    if b then p3exCut o .outerR else p3exCut o .outerL

def ffStationMiddle (o : N) (b : Bool) : List OmegaHaarAnchorIndex :=
    (ffHopCuts o b).tail.reverse.tail.reverse

theorem ff_station_split (o : N) (b : Bool) :
    ffHopCuts o b = [ffStationEdge o b] ++ (ffStationMiddle o b ++ [ffStationEdge o b]) := by
    cases b <;> rfl

theorem ff_station_old (o : N) (b : Bool) :
    ffStationEdge o b = r249Deep (ffHopAnchor o b) TreeN.zero TreeN.two [c₀] := by
    cases b <;> rfl

theorem ff_turn_disjoint (t : N) :
    R251EdgeDisjoint (r249Deep t TreeN.zero TreeN.two [c₀])
      (r249Deep t TreeN.zero TreeN.two [c₀,c₁]) := by
    have hc : c₀ ≠ c₁ := by
        intro h
        cases congrArg Child.idx h
    intro edge
    let x := omegaSelectedWordNode TreeN.zero t [c₀]
    letI := omegaConeDecidable x edge.1
    by_cases h : OmegaInCone TreeN.zero x edge.1
    · right
      intro n hn
      have hy : OmegaInCone TreeN.zero (omegaSelectedWordNode TreeN.zero t [c₁])
          (r249Deep t TreeN.zero TreeN.two [c₀,c₁]).root :=
        (omegaSelectedCone_iff_suffix TreeN.zero t [c₁] [c₀,c₁]).mpr ⟨[c₀],rfl⟩
      exact r249C_sibling_disjoint t TreeN.zero c₀ c₁ [] hc edge.1 h
        (omegaConfluentCone_trans _ _ _ hy (r227_cut_parent_in_cone _ _ _ edge hn))
    · exact Or.inl (fun n hn => h (r227_cut_parent_in_cone _ _ _ edge hn))

theorem ff_station_commute (p o : N) (b d : Bool) (x : H p) :
    R p (ffStationEdge o b) (R p (ffStationEdge (ffHopAnchor o b) d) x) =
        R p (ffStationEdge (ffHopAnchor o b) d) (R p (ffStationEdge o b) x) := by
    let t := ffHopAnchor o b
    rw [ff_station_old o b]
    cases d
    · have h : OmegaHaarAnchorLE (r249Deep t TreeN.zero TreeN.two [c₀,c₀])
          (r249Deep t TreeN.zero TreeN.two [c₀]) :=
        ⟨TreeN.le_refl _, (omegaSelectedWordReach_iff_image _ _ _ _).mpr
          ⟨[Child.first (TreeN.zero_lt_succ _)],rfl⟩⟩
      exact (p3ex_swap_nested p _ _ h x).symm
    · have hc := omegaHaarCompletion_commutator_disjoint_zero p _ _ x (ff_turn_disjoint t)
      exact (omegaHaarCompletion_responseStep_reverse_eq_iff p _ _ x).mpr hc

def ffSeamedTail (o : N) (b : Bool) : List Bool → List OmegaHaarAnchorIndex
    | [] => [ffStationEdge o b]
    | c::cs =>
        let t := ffHopAnchor o b
        [ffStationEdge t c,ffStationEdge o b] ++
          (ffStationMiddle t c ++ ffSeamedTail t c cs)

def ffSeamedCuts (o : N) : List Bool → List OmegaHaarAnchorIndex
    | [] => []
    | b::bs => [ffStationEdge o b] ++ (ffStationMiddle o b ++ ffSeamedTail o b bs)

theorem ff_seamed_tail_eval (p o : N) (b : Bool) (bs : List Bool) (x : H p) :
    p3exRunCuts p (ffSeamedTail o b bs) x =
      p3exRunCuts p ([ffStationEdge o b] ++ ffPathCuts (ffHopAnchor o b) bs) x := by
    induction bs generalizing o b x with
    | nil => rfl
    | cons c cs ih =>
        rw [ffSeamedTail,p3ex_run_append,p3ex_run_append,ih,
            ffPathCuts,ff_station_split (ffHopAnchor o b) c]
        simp only [← List.append_assoc,p3ex_run_append]
        change p3exRunCuts p (ffPathCuts (ffHopAnchor (ffHopAnchor o b) c) cs)
            (R p (ffStationEdge (ffHopAnchor o b) c)
              (p3exRunCuts p (ffStationMiddle (ffHopAnchor o b) c)
                (R p (ffStationEdge o b) (R p (ffStationEdge (ffHopAnchor o b) c) x)))) =
          p3exRunCuts p (ffPathCuts (ffHopAnchor (ffHopAnchor o b) c) cs)
            (R p (ffStationEdge (ffHopAnchor o b) c)
              (p3exRunCuts p (ffStationMiddle (ffHopAnchor o b) c)
                (R p (ffStationEdge (ffHopAnchor o b) c) (R p (ffStationEdge o b) x))))
        rw [ff_station_commute]

theorem ff_seamed_eval (p o : N) (bs : List Bool) (x : H p) :
    p3exRunCuts p (ffSeamedCuts o bs) x = p3exRunCuts p (ffPathCuts o bs) x := by
    cases bs with
    | nil => rfl
    | cons b bs =>
        rw [ffSeamedCuts,p3ex_run_append,p3ex_run_append,ff_seamed_tail_eval,
            ffPathCuts,ff_station_split]
        simp only [← List.append_assoc,p3ex_run_append]

theorem ff_seamed_tail_count (o : N) (b : Bool) (bs : List Bool) :
    LocalStar.countL (ffSeamedTail o b bs) = TreeN.succ (LocalStar.countL bs * LocalStar.countL CNNAExterior.descent) := by
    induction bs generalizing o b with
    | nil => rfl
    | cons c cs ih =>
        have hm : LocalStar.countL (ffStationMiddle (ffHopAnchor o b) c) = (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) := by cases c <;> rfl
        rw [ffSeamedTail,p3ps_count_append,p3ps_count_append,hm,ih]
        change TreeN.succ (TreeN.succ ((TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) + TreeN.succ (LocalStar.countL cs * LocalStar.countL CNNAExterior.descent))) = _
        rw [TreeN.add_succ]
        rfl

theorem ff_seamed_count (o : N) (bs : List Bool) :
    LocalStar.countL (ffSeamedCuts o bs) = LocalStar.countL bs * LocalStar.countL CNNAExterior.descent := by
    cases bs with
    | nil => rfl
    | cons b bs =>
        have hm : LocalStar.countL (ffStationMiddle o b) = (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ (TreeN.succ TreeN.two))))))))))) := by cases b <;> rfl
        rw [ffSeamedCuts,p3ps_count_append,p3ps_count_append,hm,ff_seamed_tail_count,TreeN.add_succ]
        rfl

theorem ff_seamed_endpoint (p o : N) (bs : List Bool) :
    p3exRunCuts p (ffSeamedCuts o bs) (B o p (e o [])) =
        ffSigned p (ffPathSign bs) (B (ffPathAnchor o bs) p (e (ffPathAnchor o bs) [])) :=
    (ff_seamed_eval p o bs _).trans (ff_path_endpoint p o bs)

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_seamed_count
#print axioms LocalStar.Rootless.ff_seamed_endpoint
#print axioms LocalStar.Rootless.ff_seamed_eval
#print axioms LocalStar.Rootless.ff_seamed_tail_count
#print axioms LocalStar.Rootless.ff_seamed_tail_eval
#print axioms LocalStar.Rootless.ff_station_commute
#print axioms LocalStar.Rootless.ff_station_old
#print axioms LocalStar.Rootless.ff_station_split
#print axioms LocalStar.Rootless.ff_turn_disjoint
