import SuccessorMixApprox

open CSR CRing TField TOField TreeR
open LocalStar LocalStar.Rootless CNNA.MarkCoupling
namespace LocalStar.Rootless.SuccessorMixBudget
open SuccessorSpareFrame SuccessorMixApprox

local notation "o" => TreeN.zero
local notation "s" => TreeN.succ
local notation "N" => OmegaNode o
local notation "F" => TreeR QStar
local notation "H" => OmegaHaarNamedEnergyCompletion
local notation "Chart" => ffFoilAdjacentChart
local notation "dist" => r86C_haarDist

def afterChart (p : N) (b : TreeN) (c : Child (r248Arity b)) (x y : F) : TreeN → H p
  | [] => Chart p b c x y
  | _::n => afterChart p (s b) (liftChild b c) x y n

theorem word_dist (p : N) (g : H p → H p) (h : CNNA.MirrorWord.Word p g) (x y : H p) :
    dist p (g x) (g y) = dist p x y := by
  exact congrArg r84C_sqrtR (distance p g (CNNA.MirrorWord.pair p h) x y)

theorem split (k : TreeN) : tol (s k)+tol (s k)=tol k := by
  unfold tol
  rw [← TreeR.ofQ_add,TOField.eps_succ_add]

theorem finite_window (p : N) (b : TreeN) (c : Child (r248Arity b)) (n k : TreeN) :
    ∃ g, CNNA.MirrorWord.Word p g ∧ CNNA.NormBarrier.Common p g ∧
      ∀ x y : F, x*x+y*y ≤ 𝟙 → dist p (g (Chart p b c x y)) (afterChart p b c x y n) ≤ tol k := by
  induction n generalizing b c k with
  | nil =>
    refine ⟨id,.identity,CNNA.NormBarrier.identity p,fun x y _ => ?_⟩
    change dist p (Chart p b c x y) (Chart p b c x y) ≤ tol k
    rw [(r86C_haarDist_zero_iff p _ _).2 rfl]
    exact tol_nonneg _
  | cons u n ih =>
    cases u
    obtain ⟨f,hf,_,ef⟩ := finite_common_chart p b c (s k)
    obtain ⟨g,hg,_,eg⟩ := ih (s b) (liftChild b c) (s k)
    have hword : CNNA.MirrorWord.Word p (fun x => g (f x)) := .compose hf hg
    refine ⟨_,hword,CNNA.MirrorWord.common p hword,fun x y hu => ?_⟩
    change dist p (g (f (Chart p b c x y))) (afterChart p (s b) (liftChild b c) x y n) ≤ tol k
    apply TreeR.le_trans (r87C_haarDist_triangle p _ (g (Chart p (s b) (liftChild b c) x y)) _)
    rw [word_dist p g hg,← split k]
    apply TreeR.add_le_add
    · have h := ef x y hu
      rw [ff_foil_adjacent_transport_chart] at h
      exact h
    · exact eg x y hu

end LocalStar.Rootless.SuccessorMixBudget
