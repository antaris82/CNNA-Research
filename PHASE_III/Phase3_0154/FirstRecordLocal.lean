import Phase3_0154.ExteriorPackets

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless
open Energy FTree Ground

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "P" => omegaHaarCompletion_reminimize
local notation "A" => omegaHaarCompletion_add
local notation "S" => omegaHaarCompletion_scale
local notation "Z" => omegaHaarCompletion_zero
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne

def ffFirstReadQ (s : P3exQ) : QStar :=
    s.2.2.1 + s.2.2.2.2 * r248CEnergy TreeN.zero TreeN.two

def ffFirstState (gs : List CNNAExterior.Letter) : P3exQ :=
    gs.foldl p3exStepQ (𝟘,𝟙,𝟘,𝟘,𝟘)

abbrev ffFirst18 : QStar :=
    (((𝟙+𝟙)+𝟙)*((𝟙+𝟙)+𝟙))*(𝟙+𝟙)

def ffFirstCut (o : N) : OmegaHaarAnchorIndex :=
    p3exCut o CNNAExterior.Letter.childR

theorem ff_first_project_eval (o : N) (s : P3exQ) :
    P o (ffFirstCut o) (p3exEvalQ o s) =
      S o (TreeR.ofQ (ffFirstReadQ s)) (e o [c₁]) := by
    obtain ⟨a,b,c,u,v⟩ := s
    obtain ⟨_,_,hL,hR⟩ := p3ex_subcut_profiles o
    have hn : c₁ ≠ c₀ := by intro h; cases congrArg Child.idx h
    change P o (r249Deep o TreeN.zero TreeN.zero [c₁]) (p3exEvalQ o (a,b,c,u,v)) = _
    simp only [p3exEvalQ,ffFirstReadQ,omegaHaarCompletion_reminimize_add,
        omegaHaarCompletion_reminimize_scale,p3ex_binary_subcut_root_zero,
        p3ex_binary_subcut_other_child o c₁ c₀ hn,p3ex_binary_subcut_child_fixed,hL,hR,
        omegaHaarCompletion_scale_zeroVector,omegaHaarCompletion_zero_add,
        omegaHaarCompletion_scale_mul,← TreeR.ofQ_mul]
    rw [← omegaHaarCompletion_scale_add_scalar,← TreeR.ofQ_add]

theorem ff_first_run_eval (o : N) (gs : List CNNAExterior.Letter) :
    p3exRunCuts o (gs.map (p3exCut o)) (e o [c₀]) = p3exEvalQ o (ffFirstState gs) := by
    have h := p3ex_actual_fold o gs (𝟘,𝟙,𝟘,𝟘,𝟘)
    simp only [p3exEvalQ,TreeR.ofQ_zero,TreeR.ofQ_one,omegaHaarCompletion_scale_zero,
        omegaHaarCompletion_scale_one,omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add] at h
    unfold p3exRunCuts p3psWord
    rw [List.foldl_map]
    exact h

theorem ff_first_local_projection (o : N) (gs : List CNNAExterior.Letter) :
    P o (ffFirstCut o) (p3exRunCuts o (gs.map (p3exCut o)) (e o [c₀])) =
      S o (TreeR.ofQ (ffFirstReadQ (ffFirstState gs))) (e o [c₁]) := by
    rw [ff_first_run_eval,ff_first_project_eval]

theorem ff_first_read_full :
    ffFirstReadQ (ffFirstState CNNAExterior.word) = -𝟙 := by
    unfold ffFirstState
    rw [ff_closed_sibling]
    change -𝟙 + 𝟘 * r248CEnergy TreeN.zero TreeN.two = _
    rw [zero_mul,add_zero]

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_first_project_eval
#print axioms LocalStar.Rootless.ff_first_run_eval
#print axioms LocalStar.Rootless.ff_first_local_projection
#print axioms LocalStar.Rootless.ff_first_read_full
