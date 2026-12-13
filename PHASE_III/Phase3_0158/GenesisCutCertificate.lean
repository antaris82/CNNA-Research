import RESEARCH_R249_GENERAL_BLOCKS.R249_BlockDensity
import RESEARCH_R249_GENERAL_BLOCKS.R249C_PathProjectors
import Rootless_Global.G568HaarResponseCovariance

open CSR CRing TField TreeR ListOps
namespace LocalStar.Rootless

local notation "N" => OmegaNode TreeN.zero
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "B" => omegaHaarCompletion_pair
local notation "P" => omegaHaarCompletion_reminimize
local notation "D" => omegaHaarCompletion_difference
local notation "Z" => omegaHaarCompletion_zero
local notation "T" => omegaHaarCompletion_rebase
local notation "S" => omegaHaarCompletion_scale
local notation "R" => omegaHaarCompletion_reflection

set_option maxHeartbeats 600000
set_option maxRecDepth 8000

theorem ff_projection_base_word_tests (o : N) (b : TreeN) (x y : H o)
    (hy : P o (r249Base o b) y = y)
    (ht : ∀ (w : R248Word b) (A : TreeN → QStar),
        FinSum.sumC (r248Arity b) (fun c => A c.idx) = 𝟘 →
        B o x (r249Block o b w A) = B o y (r249Block o b w A)) :
    P o (r249Base o b) x = y := by
    apply (omegaHaarCompletion_difference_zero_iff o _ _).mp
    apply r249_zero_of_block_orth o b
    · rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_idem,hy]
    · intro w A hA
      change B o (D o (P o (r249Base o b) x) y) (r249Block o b w A) = 𝟘
      rw [omegaHaarCompletion_pair_difference_left,omegaHaarCompletion_reminimize_selfAdjoint,
        r249C_block_fixed o b w A,ht w A hA,add_neg_cancel]

theorem ff_projection_rebased_word_tests (o : N) (a : OmegaHaarAnchorIndex) (x y : H o)
    (hy : P o a y = y)
    (ht : ∀ (w : R248Word a.b) (A : TreeN → QStar),
        FinSum.sumC (r248Arity a.b) (fun c => A c.idx) = 𝟘 →
        B a.root (T o a.root x) (r249Block a.root a.b w A) =
          B a.root (T o a.root y) (r249Block a.root a.b w A)) :
    P o a x = y := by
    have ha : r249Base a.root a.b = a := by cases a; rfl
    have hy' : P a.root (r249Base a.root a.b) (T o a.root y) = T o a.root y := by
        rw [ha,← omegaHaarCompletion_reminimize_rebase,hy]
    have h := ff_projection_base_word_tests a.root a.b (T o a.root x) (T o a.root y) hy' ht
    rw [ha,← omegaHaarCompletion_reminimize_rebase] at h
    have he := congrArg (T a.root o) h
    rwa [omegaHaarCompletion_rebase_comp,omegaHaarCompletion_rebase_comp,
        omegaHaarCompletion_rebase_id,omegaHaarCompletion_rebase_id] at he

theorem ff_reflection_rebased_word_tests (o : N) (a : OmegaHaarAnchorIndex) (x y : H o)
    (hy : P o a y = y)
    (ht : ∀ (w : R248Word a.b) (A : TreeN → QStar),
        FinSum.sumC (r248Arity a.b) (fun c => A c.idx) = 𝟘 →
        B a.root (T o a.root x) (r249Block a.root a.b w A) =
          B a.root (T o a.root y) (r249Block a.root a.b w A)) :
    R o a x = D o (S o omegaRealTwo y) x := by
    unfold omegaHaarCompletion_reflection
    rw [ff_projection_rebased_word_tests o a x y hy ht]

theorem ff_reflection_in_enclosing_cut (o : N) (a d : OmegaHaarAnchorIndex) (x : H o)
    (ha : OmegaHaarAnchorLE a d) (hx : P o d x = x) :
    P o d (R o a x) = R o a x := by
    unfold omegaHaarCompletion_reflection
    rw [omegaHaarCompletion_reminimize_difference,omegaHaarCompletion_reminimize_scale,
        omegaHaarCompletion_reminimize_nested_up o a d ha,hx]

theorem ff_word_in_enclosing_cut (o : N) (d : OmegaHaarAnchorIndex)
    (w : List OmegaHaarAnchorIndex) (x : H o)
    (hw : ∀ a ∈ w, OmegaHaarAnchorLE a d) (hx : P o d x = x) :
    let y := w.foldl (fun u a => R o a u) x
    P o d y = y := by
    induction w generalizing x with
    | nil => exact hx
    | cons h w ih =>
        exact ih (R o h x) (fun a ha => hw a (List.mem_cons_of_mem _ ha))
          (ff_reflection_in_enclosing_cut o h d x (hw h List.mem_cons_self) hx)

structure FFWordCutCertificate (o : N) (a : OmegaHaarAnchorIndex) (x : H o) where
    projected : H o
    fixed : P o a projected = projected
    tests : ∀ (w : R248Word a.b) (A : TreeN → QStar),
        FinSum.sumC (r248Arity a.b) (fun c => A c.idx) = 𝟘 →
        B a.root (T o a.root x) (r249Block a.root a.b w A) =
          B a.root (T o a.root projected) (r249Block a.root a.b w A)

def ffWordCutNext (o : N) (a : OmegaHaarAnchorIndex) (x : H o)
    (c : FFWordCutCertificate o a x) : H o := D o (S o omegaRealTwo c.projected) x

inductive FFResponseWordCertificate (o : N) : H o → List OmegaHaarAnchorIndex → H o → Type where
    | nil (x : H o) : FFResponseWordCertificate o x [] x
    | cons (x y : H o) (a : OmegaHaarAnchorIndex) (w : List OmegaHaarAnchorIndex)
        (c : FFWordCutCertificate o a x)
        (tail : FFResponseWordCertificate o (ffWordCutNext o a x c) w y) :
        FFResponseWordCertificate o x (a :: w) y

theorem ff_response_word_certificate_sound (o : N) {x y : H o} {w : List OmegaHaarAnchorIndex}
    (c : FFResponseWordCertificate o x w y) :
    w.foldl (fun u a => R o a u) x = y := by
    induction c with
    | nil x => rfl
    | cons x y a w c tail ih =>
        change w.foldl (fun u d => R o d u) (R o a x) = y
        rw [ff_reflection_rebased_word_tests o a x c.projected c.fixed c.tests]
        exact ih

end LocalStar.Rootless

#print axioms LocalStar.Rootless.ff_projection_base_word_tests
#print axioms LocalStar.Rootless.ff_projection_rebased_word_tests
#print axioms LocalStar.Rootless.ff_reflection_rebased_word_tests
#print axioms LocalStar.Rootless.ff_reflection_in_enclosing_cut

#print axioms LocalStar.Rootless.ff_word_in_enclosing_cut

#print axioms LocalStar.Rootless.ff_response_word_certificate_sound
