import Phase3_0154.ExteriorRoutingPlan
import Rootless_Global.G716HaarResponseHistories

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_rebase
local notation "R" => omegaHaarCompletion_reflection
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "G" => omegaHaarCompletion_neg
local notation "W" => R248Word TreeN.zero
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild

theorem ff_reflection_add (p : N) (a : OmegaHaarAnchorIndex) (x y : H p) :
    R p a (A p x y) = A p (R p a x) (R p a y) := by
    exact (r186ReflectionExpr_eval p a _).symm.trans
      ((r181ResponseEval_add p (r186ReflectionExpr a) x y).trans
        (by rw [r186ReflectionExpr_eval,r186ReflectionExpr_eval]))

theorem ff_reflection_scale (p : N) (a : OmegaHaarAnchorIndex) (r : TreeR QStar) (x : H p) :
    R p a (S p r x) = S p r (R p a x) := by
    exact (r186ReflectionExpr_eval p a _).symm.trans
      ((r181ResponseEval_scale p (r186ReflectionExpr a) r x).trans
        (congrArg (S p r) (r186ReflectionExpr_eval p a x)))

theorem ff_run_add (p : N) (cuts : List OmegaHaarAnchorIndex) (x y : H p) :
    p3exRunCuts p cuts (A p x y) = A p (p3exRunCuts p cuts x) (p3exRunCuts p cuts y) := by
    unfold p3exRunCuts p3psWord
    induction cuts generalizing x y with
    | nil => rfl
    | cons h cuts ih => simp only [List.foldl_cons,ff_reflection_add,ih]

theorem ff_run_scale (p : N) (cuts : List OmegaHaarAnchorIndex) (r : TreeR QStar) (x : H p) :
    p3exRunCuts p cuts (S p r x) = S p r (p3exRunCuts p cuts x) := by
    unfold p3exRunCuts p3psWord
    induction cuts generalizing x with
    | nil => rfl
    | cons h cuts ih => simp only [List.foldl_cons,ff_reflection_scale,ih]

theorem ff_run_zero (p : N) (cuts : List OmegaHaarAnchorIndex) :
    p3exRunCuts p cuts (Z p)=Z p := p3ps_word_zero p cuts

def ffCombination {ι : Type} (p : N) (rows : List (ι × TreeR QStar)) (v : ι → H p) : H p :=
    match rows with
    | [] => Z p
    | t::ts => A p (S p t.2 (v t.1)) (ffCombination p ts v)

theorem ff_run_combination {ι : Type} (p : N) (cuts : List OmegaHaarAnchorIndex)
    (rows : List (ι × TreeR QStar)) (v f : ι → H p)
    (h : ∀ i, p3exRunCuts p cuts (v i)=f i) :
    p3exRunCuts p cuts (ffCombination p rows v)=ffCombination p rows f := by
    induction rows with
    | nil => exact ff_run_zero p cuts
    | cons r rs ih =>
        simp only [ffCombination,ff_run_add,ff_run_scale,h,ih]

theorem ff_packet_route_signed {ι : Type} [DecidableEq ι] (p o : N) (pos : ι → W)
    (ms : List (ι × FFHop)) (rows : List (ι × TreeR QStar))
    (safe : FFRouteSafe pos ms) :
    ∃ signs : ι → Bool, p3exRunCuts p (ffRouteCuts o ms)
        (ffCombination p rows (fun i => ffModeAt p o (pos i))) =
      ffCombination p rows (fun i => ffSigned p (signs i) (ffModeAt p o (ffRouteFinal pos ms i))) := by
    have hc : ∀ rs : List (ι × TreeR QStar), ∃ signs : ι → Bool,
        ∀ t, t ∈ rs → p3exRunCuts p (ffRouteCuts o ms) (ffModeAt p o (pos t.1)) =
          ffSigned p (signs t.1) (ffModeAt p o (ffRouteFinal pos ms t.1)) := by
      intro rs
      induction rs with
      | nil => exact ⟨fun _ => false, fun _ h => (List.not_mem_nil h).elim⟩
      | cons t ts ih =>
          obtain ⟨s,hs⟩ := ih
          obtain ⟨a,ha⟩ := ff_route_endpoint p o pos ms safe t.1
          refine ⟨fun i => if i=t.1 then a else s i,?_⟩
          intro r hr
          by_cases he : r.1=t.1
          · simp only [he]
            exact ha
          · simp only [ite_eq_right he]
            have hrt : r≠t := fun h => he (congrArg Prod.fst h)
            exact hs r ((List.mem_cons.mp hr).resolve_left hrt)
    obtain ⟨sg,hsg⟩ := hc rows
    refine ⟨sg,?_⟩
    induction rows with
    | nil => exact ff_run_zero p _
    | cons t ts ih =>
        simp only [ffCombination,ff_run_add,ff_run_scale]
        rw [hsg t (List.mem_cons_self ..),ih (fun r hr => hsg r (List.mem_cons_of_mem _ hr))]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_packet_route_signed
#print axioms LocalStar.Rootless.ff_reflection_add
#print axioms LocalStar.Rootless.ff_reflection_scale
#print axioms LocalStar.Rootless.ff_run_add
#print axioms LocalStar.Rootless.ff_run_combination
#print axioms LocalStar.Rootless.ff_run_scale
#print axioms LocalStar.Rootless.ff_run_zero
