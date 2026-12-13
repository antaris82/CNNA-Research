import Phase3_0154.ExteriorEndToEnd
import Phase3_0154.ExteriorFixedRight

open CSR CRing TField TreeR
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_rebase
local notation "e" => p3daBinaryMode
local notation "c₀" => p3daBinaryChild
local notation "c₁" => cnnaBinaryOne
local notation "G" => omegaHaarCompletion_neg
local notation "R" => omegaHaarCompletion_reflection

theorem ff_actual_right (o : N) : p3exActualWord o CNNAExterior.descentRight (e o []) = G o (e o [c₁]) := by
    have h := p3ex_actual_fold o CNNAExterior.descentRight (𝟙,𝟘,𝟘,𝟘,𝟘)
    rw [ff_closed_right] at h
    simp only [p3exEvalQ,TreeR.ofQ_zero,TreeR.ofQ_one,TreeR.ofQ_neg,
        omegaHaarCompletion_scale_zero,omegaHaarCompletion_scale_one,
        omegaHaarCompletion_add_zero,omegaHaarCompletion_zero_add] at h
    have hn : omegaHaarCompletion_scale o (-𝟙 : TreeR QStar) (e o [c₁]) = G o (e o [c₁]) := by
        apply omegaHaarCompletion_pair_ext o
        intro w
        rw [omegaHaarCompletion_pair_scale_right,omegaHaarCompletion_pair_neg_right,neg_mul,one_mul]
    exact h.trans hn

def ffHopCuts (o : N) (b : Bool) : List OmegaHaarAnchorIndex :=
    (if b then CNNAExterior.descentRight else CNNAExterior.descent).map (p3exCut o)

def ffHopAnchor (o : N) (b : Bool) : N :=
    omegaSelectedWordNode TreeN.zero o [if b then c₁ else c₀]

def ffSigned (p : N) (s : Bool) (x : H p) : H p :=
    if s then G p x else x

theorem ff_hop_endpoint (o p : N) (b : Bool) :
    p3exRunCuts p (ffHopCuts o b) (B o p (e o [])) =
        ffSigned p b (B (ffHopAnchor o b) p (e (ffHopAnchor o b) [])) := by
    cases b
    · exact p3ex_link_descent o p [c₀] (ffDescentCuts o) (ff_descent_cuts o)
    · have h : p3exRunCuts o (ffHopCuts o true) (e o []) = G o (e o [c₁]) := by
          unfold p3exRunCuts ffHopCuts
          rw [← p3ex_actual_word_existing]
          exact ff_actual_right o
      rw [← p3ex_run_rebase,h,omegaHaarCompletion_rebase_neg,p3ex_mode_reanchor o p [c₁]]
      rfl

theorem ffRunNeg (p : N) (cuts : List OmegaHaarAnchorIndex) (x : H p) :
    p3exRunCuts p cuts (G p x) = G p (p3exRunCuts p cuts x) := by
    induction cuts generalizing x with
    | nil => rfl
    | cons h cuts ih =>
        have hg : R p h (G p x) = G p (R p h x) := by
            apply omegaHaarCompletion_pair_ext p
            intro w
            simp only [omegaHaarCompletion_pair_reflection_right,omegaHaarCompletion_reminimize_neg,
                omegaHaarCompletion_pair_neg_right,mul_neg,neg_add,neg_neg]
        change p3exRunCuts p cuts (R p h (G p x)) = G p (p3exRunCuts p cuts (R p h x))
        rw [hg,ih]

theorem ffRunSign (p : N) (cuts : List OmegaHaarAnchorIndex) (b : Bool) (x : H p) :
    p3exRunCuts p cuts (ffSigned p b x) = ffSigned p b (p3exRunCuts p cuts x) := by
    cases b
    · rfl
    · exact ffRunNeg p cuts x

theorem ffSignCompose (p : N) (a b : Bool) (x : H p) :
    ffSigned p a (ffSigned p b x) = ffSigned p (Bool.xor a b) x := by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · exact r247_neg_neg p x

def ffPathCuts (o : N) : List Bool → List OmegaHaarAnchorIndex
    | [] => []
    | b::bs => ffHopCuts o b ++ ffPathCuts (ffHopAnchor o b) bs

def ffPathAnchor (o : N) : List Bool → N
    | [] => o
    | b::bs => ffPathAnchor (ffHopAnchor o b) bs

def ffPathSign : List Bool → Bool
    | [] => false
    | b::bs => Bool.xor b (ffPathSign bs)

theorem ff_path_endpoint (p o : N) (bs : List Bool) :
    p3exRunCuts p (ffPathCuts o bs) (B o p (e o [])) =
      ffSigned p (ffPathSign bs) (B (ffPathAnchor o bs) p (e (ffPathAnchor o bs) [])) := by
    induction bs generalizing o with
    | nil => rfl
    | cons b bs ih =>
        rw [ffPathCuts,ffPathAnchor,ffPathSign,p3ex_run_append,ff_hop_endpoint,
            ffRunSign,ih,ffSignCompose]

theorem ff_path_count (o : N) (bs : List Bool) :
    LocalStar.countL (ffPathCuts o bs) = LocalStar.countL bs * LocalStar.countL CNNAExterior.descent := by
    induction bs generalizing o with
    | nil => rfl
    | cons b bs ih =>
        have hh : LocalStar.countL (ffHopCuts o b) = LocalStar.countL CNNAExterior.descent := by cases b <;> rfl
        rw [ffPathCuts,p3ps_count_append,hh,ih]
        rfl

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ffRunNeg
#print axioms LocalStar.Rootless.ffRunSign
#print axioms LocalStar.Rootless.ffSignCompose
#print axioms LocalStar.Rootless.ff_actual_right
#print axioms LocalStar.Rootless.ff_hop_endpoint
#print axioms LocalStar.Rootless.ff_path_count
#print axioms LocalStar.Rootless.ff_path_endpoint
