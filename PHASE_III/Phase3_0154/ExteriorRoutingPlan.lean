import Phase3_0154.ExteriorSpectators

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_rebase
local notation "R" => omegaHaarCompletion_reflection
local notation "W" => R248Word TreeN.zero
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def ffBelow (v : W) (b : Bool) : W := (if b then c₁ else c₀)::v

theorem ff_chart_hop (p o : N) (v : W) (b : Bool) :
    p3exRunCuts p (ffHopCuts (omegaSelectedWordNode TreeN.zero o v) b) (ffModeAt p o v) =
      ffSigned p b (ffModeAt p o (ffBelow v b)) := by
    let t := omegaSelectedWordNode TreeN.zero o v
    have hh : ffHopAnchor t b = omegaSelectedWordNode TreeN.zero o (ffBelow v b) := by
        cases b <;> rfl
    unfold ffModeAt
    rw [p3ex_mode_reanchor o p v,p3ex_mode_reanchor o p (ffBelow v b),← hh]
    exact ff_hop_endpoint t p b

theorem ff_run_inverse (p : N) (cuts : List OmegaHaarAnchorIndex) (x : H p) :
    p3exRunCuts p cuts.reverse (p3exRunCuts p cuts x)=x := by
    induction cuts generalizing x with
    | nil => rfl
    | cons h cuts ih =>
        rw [List.reverse_cons,p3ex_run_append]
        change R p h (p3exRunCuts p cuts.reverse (p3exRunCuts p cuts (R p h x)))=x
        rw [ih,omegaHaarCompletion_reflection_involution]

theorem ff_chart_up (p o : N) (v : W) (b : Bool) :
    p3exRunCuts p (ffHopCuts (omegaSelectedWordNode TreeN.zero o v) b).reverse
        (ffModeAt p o (ffBelow v b)) = ffSigned p b (ffModeAt p o v) := by
    have h := ff_run_inverse p (ffHopCuts (omegaSelectedWordNode TreeN.zero o v) b) (ffModeAt p o v)
    rw [ff_chart_hop p o v b,ffRunSign] at h
    have hh := congrArg (ffSigned p b) h
    rw [ffSignCompose] at hh
    cases b <;> exact hh

structure FFHop where
    station : W
    right : Bool
    up : Bool

def FFHop.from (h : FFHop) : W :=
    if h.up then ffBelow h.station h.right else h.station

def FFHop.to (h : FFHop) : W :=
    if h.up then h.station else ffBelow h.station h.right

def FFHop.letters (h : FFHop) : List CNNAExterior.Letter :=
    let gs := if h.right then CNNAExterior.descentRight else CNNAExterior.descent
    if h.up then gs.reverse else gs

def FFHop.cuts (o : N) (h : FFHop) : List OmegaHaarAnchorIndex :=
    h.letters.map (p3exCut (omegaSelectedWordNode TreeN.zero o h.station))

theorem ff_stage_move (p o : N) (h : FFHop) :
    p3exRunCuts p (h.cuts o) (ffModeAt p o h.from) = ffSigned p h.right (ffModeAt p o h.to) := by
    obtain ⟨v,b,u⟩ := h
    cases u
    · exact ff_chart_hop p o v b
    · unfold FFHop.cuts FFHop.letters FFHop.from FFHop.to
      simp only [ite_true,List.map_reverse]
      exact ff_chart_up p o v b

theorem ff_stage_spectator (p o : N) (h : FFHop) (w : W)
    (hs : ffIncomparable w h.station ∨ TreeN.PathLE (LocalStar.countL h.station + TreeN.two) (LocalStar.countL w)) :
    ∃ b, p3exRunCuts p (h.cuts o) (ffModeAt p o w) = ffSigned p b (ffModeAt p o w) :=
    ff_word_spectator p o h.station w h.letters hs

theorem ff_stage_count (o : N) (h : FFHop) : LocalStar.countL (h.cuts o) = LocalStar.countL CNNAExterior.descent := by
    obtain ⟨v,b,u⟩ := h
    cases b <;> cases u <;> rfl

section

variable {ι : Type} [DecidableEq ι]

def ffRouteNext (pos : ι → W) (m : ι × FFHop) : ι → W :=
    fun i => if i=m.1 then m.2.to else pos i

def ffRouteFinal (pos : ι → W) (ms : List (ι × FFHop)) : ι → W :=
    ms.foldl ffRouteNext pos

inductive FFRouteSafe : (ι → W) → List (ι × FFHop) → Prop
    | nil (pos : ι → W) : FFRouteSafe pos []
    | cons (pos : ι → W) (m : ι × FFHop) (ms : List (ι × FFHop))
        (active : pos m.1=m.2.from)
        (quiet : ∀ i, i≠m.1 → ffIncomparable (pos i) m.2.station ∨
            TreeN.PathLE (LocalStar.countL m.2.station + TreeN.two) (LocalStar.countL (pos i)))
        (rest : FFRouteSafe (ffRouteNext pos m) ms) : FFRouteSafe pos (m::ms)

def ffRouteCuts (o : N) (ms : List (ι × FFHop)) : List OmegaHaarAnchorIndex :=
    match ms with
    | [] => []
    | m::ms => m.2.cuts o ++ ffRouteCuts o ms

theorem ff_route_stage (p o : N) (pos : ι → W) (m : ι × FFHop)
    (active : pos m.1=m.2.from)
    (quiet : ∀ i, i≠m.1 → ffIncomparable (pos i) m.2.station ∨
        TreeN.PathLE (LocalStar.countL m.2.station + TreeN.two) (LocalStar.countL (pos i)))
    (i : ι) :
    ∃ b, p3exRunCuts p (m.2.cuts o) (ffModeAt p o (pos i)) =
        ffSigned p b (ffModeAt p o (ffRouteNext pos m i)) := by
    by_cases h : i=m.1
    · subst i
      unfold ffRouteNext
      rw [ite_eq_left rfl,active]
      exact ⟨m.2.right,ff_stage_move p o m.2⟩
    · unfold ffRouteNext
      rw [ite_eq_right h]
      exact ff_stage_spectator p o m.2 (pos i) (quiet i h)

theorem ff_route_endpoint (p o : N) (pos : ι → W) (ms : List (ι × FFHop))
    (safe : FFRouteSafe pos ms) :
    ∀ i, ∃ b, p3exRunCuts p (ffRouteCuts o ms) (ffModeAt p o (pos i)) =
        ffSigned p b (ffModeAt p o (ffRouteFinal pos ms i)) := by
    induction safe with
    | nil pos => exact fun _ => ⟨false,rfl⟩
    | cons pos m ms active quiet rest ih =>
        intro i
        obtain ⟨a,ha⟩ := ff_route_stage p o pos m active quiet i
        obtain ⟨b,hb⟩ := ih i
        refine ⟨Bool.xor a b,?_⟩
        rw [ffRouteCuts,p3ex_run_append,ha,ffRunSign,hb,ffSignCompose]
        rfl

omit [DecidableEq ι] in
theorem ff_route_count (o : N) (ms : List (ι × FFHop)) :
    LocalStar.countL (ffRouteCuts o ms) = LocalStar.countL ms * LocalStar.countL CNNAExterior.descent := by
    induction ms with
    | nil => rfl
    | cons h ms ih =>
        rw [ffRouteCuts,p3ps_count_append,ff_stage_count,ih]
        rfl

end

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_chart_hop
#print axioms LocalStar.Rootless.ff_chart_up
#print axioms LocalStar.Rootless.ff_route_count
#print axioms LocalStar.Rootless.ff_route_endpoint
#print axioms LocalStar.Rootless.ff_route_stage
#print axioms LocalStar.Rootless.ff_run_inverse
#print axioms LocalStar.Rootless.ff_stage_count
#print axioms LocalStar.Rootless.ff_stage_move
#print axioms LocalStar.Rootless.ff_stage_spectator
